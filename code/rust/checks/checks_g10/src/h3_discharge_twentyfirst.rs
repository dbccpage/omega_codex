//! Refusing closure on a finite carrier.
//! Identification writes `legal = false` and is skipped. Add and remove match
//! `twentyfirst_add` and `twentyfirst_remove`: add increments `n`, remove clears
//! `asserted`. The image matches `twentyfirst_identify`.

use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct St {
    pub n: u8,
    pub asserted: bool,
    pub legal: bool,
}

pub fn given() -> St {
    St { n: 2, asserted: true, legal: true }
}

pub fn add_term(s: St) -> St {
    St { n: s.n + 1, ..s }
}

pub fn remove_arb(s: St) -> St {
    St { asserted: false, ..s }
}

pub fn identify_image(s: St) -> St {
    St { n: s.n.saturating_sub(1), asserted: false, legal: false }
}

pub fn refuse_identify(s: St) -> St {
    s
}

fn successors(s: St, bound: u8) -> Vec<St> {
    let mut out = Vec::new();
    if !s.legal || s.n > bound {
        return out;
    }
    let added = add_term(s);
    if added.legal && added.n <= bound {
        out.push(added);
    }
    if s.asserted {
        let removed = remove_arb(s);
        if removed.legal && removed.n <= bound {
            out.push(removed);
        }
    }
    let image = identify_image(s);
    if image.legal && image.n <= bound {
        out.push(image);
    }
    out
}

pub struct RefusalReport {
    pub reached: usize,
    pub refused_absent: bool,
    pub add_changes: bool,
    pub remove_changes: bool,
    pub refusal_unchanged: bool,
}

pub fn explore_skipping_refusals(bound: u8) -> RefusalReport {
    let start = given();
    let target = identify_image(start);
    let mut seen = BTreeSet::new();
    let mut queue = VecDeque::new();
    if start.legal && start.n <= bound {
        seen.insert(start);
        queue.push_back(start);
    }
    while let Some(s) = queue.pop_front() {
        for t in successors(s, bound) {
            if seen.insert(t) {
                queue.push_back(t);
            }
        }
    }
    RefusalReport {
        reached: seen.len(),
        refused_absent: !seen.contains(&target),
        add_changes: add_term(start) != start,
        remove_changes: remove_arb(start) != start && !remove_arb(start).asserted,
        refusal_unchanged: refuse_identify(start) == start,
    }
}

/// Historical-shaped carrier. `mark` is a loop when true.
/// Add increases `n` and keeps `mark`. Removal runs only while `mark` is false and keeps `n`.
/// The checked refusal on `St` stays `explore_skipping_refusals`. This walk is the other closure.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Hist {
    pub n: u8,
    pub mark: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum HistMove {
    AddTerm,
    Remove,
}

pub fn hist_given() -> Hist {
    Hist { n: 2, mark: false }
}

pub fn hist_image() -> Hist {
    Hist { n: 1, mark: true }
}

fn hist_apply(s: Hist, mv: HistMove) -> Option<Hist> {
    match mv {
        HistMove::AddTerm => {
            if s.n == u8::MAX {
                None
            } else {
                Some(Hist {
                    n: s.n + 1,
                    mark: s.mark,
                })
            }
        }
        HistMove::Remove => {
            if s.mark {
                None
            } else {
                Some(Hist {
                    n: s.n,
                    mark: s.mark,
                })
            }
        }
    }
}

pub struct HistReport {
    pub reached: usize,
    pub image_absent: bool,
    pub marks_false: bool,
}

pub fn walk_hist(bound: u8) -> HistReport {
    let start = hist_given();
    let target = hist_image();
    let mut seen = BTreeSet::new();
    let mut queue = VecDeque::new();
    if start.n <= bound {
        seen.insert(start);
        queue.push_back(start);
    }
    while let Some(s) = queue.pop_front() {
        for mv in [HistMove::AddTerm, HistMove::Remove] {
            if let Some(t) = hist_apply(s, mv) {
                if t.n <= bound && seen.insert(t) {
                    queue.push_back(t);
                }
            }
        }
    }
    HistReport {
        reached: seen.len(),
        image_absent: !seen.contains(&target),
        marks_false: seen.iter().all(|s| !s.mark),
    }
}

pub fn carriers_differ() -> bool {
    let image = identify_image(given());
    image
        == St {
            n: 1,
            asserted: false,
            legal: false,
        }
        && hist_image() == Hist { n: 1, mark: true }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_exploration_skips_the_refused_image() {
        let report = explore_skipping_refusals(2);
        assert_eq!(report.reached, 2);
        assert!(report.refused_absent);
        assert!(report.add_changes);
        assert!(report.remove_changes);
        assert!(report.refusal_unchanged);
        let image = identify_image(
            given(),
        );
        assert_eq!(image.n, 1);
        assert!(!image.asserted);
        assert!(!image.legal);
    }

    #[test]
    fn hist_walk_refuses_the_image() {
        let report = walk_hist(2);
        assert_eq!(report.reached, 1);
        assert!(report.image_absent);
        assert!(report.marks_false);
        assert!(carriers_differ());
        let image = identify_image(given());
        assert_eq!((image.n, image.asserted, image.legal), (1, false, false));
        assert_eq!((hist_image().n, hist_image().mark), (1, true));
    }
}
