//! Line ownership for `--rewrite`.
//!
//! A weave holds every line that one file ever had across the stack, in file
//! order. Each line records the revision that added it and the revision that
//! removed it, so any revision can be read back out, and editing an old
//! revision shows up in every later one without anything being rebased.

use crate::owned;

/// The base is 0. The n-th oldest commit of the stack (counting from 1) is
/// `2n - 1`, and that same commit after absorbing is `2n`.
pub type Rev = usize;
const BASE: Rev = 0;
const LIVE: Rev = usize::MAX;

struct Line<'a> {
    data: &'a [u8],
    born: Rev,
    died: Rev,
}

/// Replace lines `a1..a2` of the newest revision with `new`, as of `rev`.
pub struct Edit<'a> {
    pub rev: Rev,
    pub a1: usize,
    pub a2: usize,
    pub new: &'a [Vec<u8>],
}

pub struct Weave<'a> {
    lines: Vec<Line<'a>>,
}

/// The hunks of a diff of a file of `len` lines, as edits. Fails unless they
/// are in order, with an unchanged line between any two of them: everything
/// below relies on that.
fn edits(hunks: &[owned::Hunk], len: usize, rev: Rev) -> Option<Vec<Edit<'_>>> {
    let mut edits = Vec::with_capacity(hunks.len());
    let mut floor = 0;
    for hunk in hunks {
        let removed = hunk.removed.lines.len();
        // an empty block starts at the line that it follows
        let a1 = hunk.removed.start.checked_sub((removed > 0) as usize)?;
        let (a2, new) = (a1 + removed, &hunk.added.lines[..]);
        (floor <= a1 && a2 <= len).then_some(())?;
        floor = a2 + 1;
        edits.push(Edit { rev, a1, a2, new });
    }
    Some(edits)
}

impl<'a> Weave<'a> {
    pub fn new(base: &'a [u8]) -> Self {
        let (born, died) = (BASE, LIVE);
        let lines = base.split_inclusive(|&b| b == b'\n');
        let lines = lines.map(|data| Line { data, born, died }).collect();
        Weave { lines }
    }

    /// The lines of `rev`, with their positions in the weave.
    fn at(&self, rev: Rev) -> impl Iterator<Item = (usize, &Line<'a>)> {
        let lines = self.lines.iter().enumerate();
        lines.filter(move |(_, line)| line.born <= rev && rev < line.died)
    }

    /// The content of `rev`, unless it is not a well formed text file: only
    /// the last line of a file may lack its newline.
    pub fn text(&self, rev: Rev) -> Option<Vec<u8>> {
        let lines: Vec<_> = self.at(rev).map(|(_, line)| line.data).collect();
        let complete = lines.iter().rev().skip(1).all(|line| line.ends_with(b"\n"));
        complete.then(|| lines.concat())
    }

    /// Apply `edits`, which are sorted and address the lines of `rev`. New
    /// lines go right before the line they displace.
    pub fn apply(&mut self, rev: Rev, edits: &[Edit<'a>]) {
        let slots: Vec<_> = self.at(rev).map(|(slot, _)| slot).collect();
        // cut the weave where each edit adds its lines, the last edit first
        // so that the slots of the others stay valid, then join the pieces
        let mut pieces = Vec::new();
        for edit in edits.iter().rev() {
            for &slot in &slots[edit.a1..edit.a2] {
                self.lines[slot].died = edit.rev;
            }
            let at = slots.get(edit.a1).copied().unwrap_or(self.lines.len());
            pieces.push(self.lines.split_off(at));
            let (born, died) = (edit.rev, LIVE);
            let new = edit.new.iter().map(|data| Line { data, born, died });
            pieces.push(new.collect());
        }
        self.lines.extend(pieces.into_iter().rev().flatten());
    }

    /// Record the hunks of the next commit, `rev`. Fails if they do not fit.
    pub fn commit(&mut self, rev: Rev, hunks: &'a [owned::Hunk]) -> Option<()> {
        let edits = edits(hunks, self.at(rev).count(), rev)?;
        self.apply(rev, &edits);
        Some(())
    }

    /// Decide which commit each staged hunk belongs to. `head` is the newest
    /// commit, which the hunks are relative to. Returns the edits to `apply`,
    /// then how many hunks belong to no commit of the stack, then how many
    /// do not clearly belong to one.
    ///
    /// A change is only absorbed when it means the same thing in every commit
    /// that it will be written into:
    ///
    /// - replaced lines must all come from one commit of the stack, and must
    ///   have been next to each other ever since
    /// - added lines go with their neighbours, if those come from one commit
    ///   of the stack and have been next to each other ever since
    /// - deleted lines each leave the commit that they came from
    pub fn attribute(
        &self,
        head: Rev,
        hunks: &'a [owned::Hunk],
    ) -> Option<(Vec<Edit<'a>>, usize, usize)> {
        let slots: Vec<_> = self.at(head).map(|(slot, _)| slot).collect();
        let owner = |line: usize| self.lines[slots[line]].born;
        // whatever sits between these lines was already gone by `rev`, so it
        // is in none of the commits that are about to change
        let together = |from: usize, to: usize, rev: Rev| {
            let between = &self.lines[from..to];
            between.iter().all(|l| l.died == LIVE || l.died <= rev)
        };

        let (mut absorbed, mut without_target, mut ambiguous) = (Vec::new(), 0, 0);
        for Edit { a1, a2, new, .. } in edits(hunks, slots.len(), head)? {
            let (mut owners, from, to): (Vec<Rev>, _, _) = if a1 < a2 {
                let owners = (a1..a2).map(owner).collect();
                (owners, slots[a1], slots[a2 - 1] + 1)
            } else {
                let before = a1.checked_sub(1);
                let after = Some(a1).filter(|&line| line < slots.len());
                let near = [before, after].into_iter().flatten();
                let owners = near.map(owner).filter(|&rev| rev != BASE).collect();
                let from = before.map_or(0, |line| slots[line] + 1);
                let to = after.map_or(self.lines.len(), |line| slots[line]);
                (owners, from, to)
            };
            owners.dedup();

            match owners[..] {
                [rev] if rev != BASE && together(from, to, rev) => {
                    let rev = rev + 1;
                    absorbed.push(Edit { rev, a1, a2, new });
                }
                _ if a1 < a2 && new.is_empty() => {
                    for line in (a1..a2).filter(|&line| owner(line) != BASE) {
                        let (rev, a1, a2) = (owner(line) + 1, line, line + 1);
                        absorbed.push(Edit { rev, a1, a2, new });
                    }
                    without_target += owners.contains(&BASE) as usize;
                }
                [] | [BASE] => without_target += 1,
                _ => ambiguous += 1,
            }
        }
        Some((absorbed, without_target, ambiguous))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Rc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    type Text = Vec<Vec<u8>>;
    /// Replace lines `a1..a2` with a number of new lines.
    type Hunk = (usize, usize, usize);

    fn text(weave: &Weave, rev: Rev) -> Text {
        let text = weave.text(rev).unwrap();
        let lines = text.split_inclusive(|&b| b == b'\n');
        lines.map(Vec::from).collect()
    }

    /// `count` lines that are unlike any other line.
    fn fresh(count: usize) -> Text {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let line = |_| format!("{}\n", NEXT.fetch_add(1, Ordering::Relaxed)).into();
        (0..count).map(line).collect()
    }

    fn hunks(diff: &[Hunk]) -> Vec<owned::Hunk> {
        let block = |start, lines| owned::Block { start, lines };
        let hunk = |&(a1, a2, added): &Hunk| owned::Hunk {
            added: block(0, Rc::new(fresh(added))),
            removed: block(a1 + (a1 < a2) as usize, Rc::new(vec![Vec::new(); a2 - a1])),
        };
        diff.iter().map(hunk).collect()
    }

    /// What `edit` means for the text of one commit, worked out from that
    /// text alone: it replaces lines from where the first of them is, and
    /// adds lines right after the line that they were put after.
    fn replay(mut text: Text, head: &Text, edit: &Edit) -> Text {
        let find = |line: usize| text.iter().position(|l| *l == head[line]).unwrap();
        let at = match edit.a1.checked_sub(1) {
            _ if edit.a1 < edit.a2 => find(edit.a1),
            before => before.map_or(0, |line| find(line) + 1),
        };
        text.splice(at..at + (edit.a2 - edit.a1), edit.new.iter().cloned());
        text
    }

    /// Build a stack with one commit per entry of `commits` on a base of
    /// `base` lines, absorb `staged`, and check that every commit ends up as
    /// the rules of `attribute` promise. Returns how much was absorbed.
    fn check(base: usize, commits: &[Vec<Hunk>], staged: &[Hunk]) -> usize {
        let base = fresh(base);
        let content = base.concat();
        let commits: Vec<_> = commits.iter().map(|diff| hunks(diff)).collect();
        let staged = hunks(staged);

        let mut weave = Weave::new(&content);
        let mut old = Vec::new();
        for (n, hunks) in commits.iter().enumerate() {
            weave.commit(2 * n + 1, hunks).unwrap();
            old.push(text(&weave, 2 * n + 1));
        }
        let (head, rev) = (old.last().unwrap().clone(), 2 * old.len() - 1);
        let (absorbed, without_target, ambiguous) = weave.attribute(rev, &staged).unwrap();
        weave.apply(rev, &absorbed);

        // an edit only goes into the commit that added the lines it touches
        let born = |line: &Vec<u8>| match old.iter().position(|text| text.contains(line)) {
            _ if base.contains(line) => BASE,
            first => 2 * first.unwrap() + 1,
        };
        for edit in &absorbed {
            // the lines replaced, or else the two lines added between
            let added = (edit.a1 == edit.a2) as usize;
            let near = edit.a1.saturating_sub(added)..head.len().min(edit.a2 + added);
            let mut owners: Vec<_> = head[near].iter().map(born).collect();
            owners.retain(|&rev| added == 0 || rev != BASE);
            assert!(!owners.is_empty() && !owners.contains(&BASE));
            assert!(owners.iter().all(|&rev| rev + 1 == edit.rev));
        }
        // every commit is its old text with exactly the edits that were
        // attributed to it or to an older commit
        for (n, old) in old.iter().enumerate() {
            let mine = absorbed.iter().filter(|edit| edit.rev <= 2 * n + 2);
            let expected = mine.fold(old.clone(), |text, edit| replay(text, &head, edit));
            assert_eq!(text(&weave, 2 * n + 2), expected);
        }
        // if everything was absorbed, the new head is what was staged
        if without_target + ambiguous == 0 {
            let mut index = head;
            for edit in edits(&staged, index.len(), rev).unwrap().iter().rev() {
                index.splice(edit.a1..edit.a2, edit.new.iter().cloned());
            }
            assert_eq!(text(&weave, rev + 1), index);
        }
        absorbed.len()
    }

    /// Every way for a diff to change a file of `len` lines with at most two
    /// hunks that add at most two lines each.
    fn diffs(len: usize) -> Vec<Vec<Hunk>> {
        let mut diffs = vec![Vec::new()];
        for first in 0..2 {
            for diff in diffs.clone().iter().filter(|diff| diff.len() == first) {
                let floor = diff.last().map_or(0, |&(_, a2, _)| a2 + 1);
                for a1 in floor..=len {
                    for a2 in a1..=len {
                        for added in ((a1 == a2) as usize)..=2 {
                            diffs.push([&diff[..], &[(a1, a2, added)]].concat());
                        }
                    }
                }
            }
        }
        diffs
    }

    /// Check every stack on a base of `base` lines with files of up to `limit`
    /// lines, and every staged edit. The longer the files, the fewer commits,
    /// to keep it quick.
    fn check_stacks(base: usize, commits: &mut Vec<Vec<Hunk>>, len: usize, limit: usize) {
        for staged in diffs(len).iter().filter(|_| !commits.is_empty()) {
            check(base, commits, staged);
        }
        for diff in diffs(len) {
            let resize = |len, &(a1, a2, added): &Hunk| len + a1 + added - a2;
            let len = diff.iter().fold(len, resize);
            if commits.len() + limit < 5 && len <= limit {
                commits.push(diff);
                check_stacks(base, commits, len, limit);
                commits.pop();
            }
        }
    }

    #[test]
    fn absorbed_edits_replay_in_every_small_stack() {
        for limit in [2, 3] {
            (0..=2).for_each(|base| check_stacks(base, &mut Vec::new(), base, limit));
        }
        // a line that the owner of its neighbour removed is not in the way
        assert_eq!(check(1, &[vec![(0, 1, 1)]], &[(1, 1, 1)]), 1);
        // and a line of the base is a neighbour that never changes
        assert_eq!(check(2, &[vec![(1, 1, 1)]], &[(1, 1, 1)]), 1);
        // hunks that touch are not what a diff gives
        assert!(edits(&hunks(&[(0, 1, 1), (1, 2, 1)]), 2, 1).is_none());
    }
}
