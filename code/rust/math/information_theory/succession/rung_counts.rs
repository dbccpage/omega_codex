//! DER-134 (L57-RUNG-ROUND-COUNTS-GROWTH-REST-SPLIT) and DER-139
//! (L57-RUNG-SUCCESSION-COUNT-EXACT-CHANGING).
//!
//! Lean modules mirrored on finite instances:
//! * `fm/lean/WitnessedDifference/RungRoundCounts.lean`: `tally_cons`, `tally_cons_none`,
//!   `step_parts`, `step_kinds`, `growths_counted`, `rest_counted`,
//!   `changes_eq_growths_add_rest`, `elems_eq_base_add_changes`, `tally_append`,
//!   `still_of_no_changes`, `growths_rest_from_regimes`, `changingCount_eq_changes`,
//!   `naming_step`, `after_le_rest`, `naming_bounded`, `tail_forced`,
//!   `pinned_by_requirement`, `split_fixture`, `pinned_fixture`,
//!   `tail_needs_empty_base_naming`, `naming_bound_attained`, `no_return_needs_change`,
//!   `recurrence_applies`, `counts_of_class_instance`, `counts_of_class_applies`,
//!   `Ext.step`, `Ext.replay` (the count clauses).
//! * `fm/lean/WitnessedDifference/RungSuccessionCount.lean`: `changingCount_eq_size_diff`,
//!   `changes_eq_size_sub`, `changes_path_free`, `changes_from_genesis`, `changeW_supply`,
//!   `changeW_le_admitting`, `changes_le_admitting`, `changes_le_admitting_le_every`,
//!   `every_not_given_base`, `admitting_not_given_base`, `changing_not_of_regime`,
//!   `no_return`, `law_fixture`, `order_fixture`, `no_return_instance`, `stutter_returns`.
//!   `RungRegime`, `RungEvent`, `stepRung`, `replayRung`, `rungElems` are those of
//!   `fm/lean/WitnessedDifference/WdpBatch9.lean`; `everyCount`, `admittingCount` those of
//!   `WdpBatch11.lean`.
//!
//! Not mirrored: the statements about regimes related by a `RungIso.Iso`
//! (`no_return_class`, `recurrence_is_stutter`, `counts_of_class`, `elems_iso_of_reach`, and
//! the `noclean` versions). This kernel has no isomorphism search; only their instances
//! with literally equal counts are checked.
//!
//! Legacy source: new, no legacy Rust source. The Lean modules are core-only reconstructions
//! of 19L57G1@217130a `research/second_duration`, `research/second_class`,
//! `research/second_succession`, `research/second_symmetry`; the local 19L57G1 checkout
//! (45bb098) was not read.
//!
//! Layer: formal distinction (three ways of counting rounds of one replayed history). The
//! universal statements are checked on every history of length at most 5 over a listed
//! 9-event alphabet from three bases. A mirror, not a proof.

/// `RungRegime` of `WdpBatch9.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RungRegime {
    pub data: u32,
    pub forms: Vec<u32>,
    pub insts: Vec<(u32, Vec<u32>)>,
    pub rules: Vec<u32>,
    pub reqs: Vec<(u32, u32)>,
}

/// `RungEvent`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RungEvent {
    Supply(u32),
    AdmitDatum,
    AdmitForm(u32),
    AdmitInst(u32, Vec<u32>),
    AdmitRuleAll(u32),
    Impose(u32, u32),
}

fn insert_new<T: PartialEq>(l: &mut Vec<T>, a: T) {
    if !l.contains(&a) {
        l.push(a);
    }
}

impl RungRegime {
    /// A regime from its five components.
    pub fn new(data: u32, forms: &[u32], insts: &[(u32, Vec<u32>)], rules: &[u32], reqs: &[(u32, u32)]) -> Self {
        RungRegime { data, forms: forms.to_vec(), insts: insts.to_vec(), rules: rules.to_vec(), reqs: reqs.to_vec() }
    }

    /// `genesisRegime`.
    pub fn genesis() -> Self {
        Self::new(0, &[], &[], &[], &[])
    }

    /// `baseR2L`.
    pub fn base_r2l() -> Self {
        Self::new(2, &[], &[], &[], &[(0, 1)])
    }

    /// `rungElems`.
    pub fn elems(&self) -> usize {
        self.data as usize + self.forms.len() + self.insts.len() + self.rules.len() + self.reqs.len()
    }

    /// `stepRung`: `None` is refusal.
    pub fn step(&self, e: &RungEvent) -> Option<RungRegime> {
        let mut r = self.clone();
        match e {
            RungEvent::Supply(_) => {}
            RungEvent::AdmitDatum => r.data += 1,
            RungEvent::AdmitForm(a) => {
                if *a < 1 {
                    return None;
                }
                r.forms.push(*a);
            }
            RungEvent::AdmitInst(f, args) => {
                let fi = *f as usize;
                let arity = self.forms.get(fi).copied().unwrap_or(0);
                if !(fi < self.forms.len() && args.len() as u32 == arity && args.iter().all(|x| *x < self.data)) {
                    return None;
                }
                insert_new(&mut r.insts, (*f, args.clone()));
            }
            RungEvent::AdmitRuleAll(f) => {
                if (*f as usize) >= self.forms.len() {
                    return None;
                }
                insert_new(&mut r.rules, *f);
            }
            RungEvent::Impose(i, j) => {
                if !(i < j && *j < self.data) {
                    return None;
                }
                insert_new(&mut r.reqs, (*i, *j));
            }
        }
        Some(r)
    }

    /// `replayRung h base`.
    pub fn replay(&self, h: &[RungEvent]) -> Option<RungRegime> {
        h.iter().try_fold(self.clone(), |r, e| r.step(e))
    }

    /// `naming t r`: instances and requirements naming a datum at or above `t`.
    pub fn naming(&self, t: u32) -> usize {
        self.insts.iter().filter(|p| p.1.iter().any(|&x| t <= x)).count()
            + self.reqs.iter().filter(|q| t <= q.1).count()
    }
}

/// The four round weights.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Weight {
    /// `growthW`: the datum count changes.
    Growth,
    /// `restW`: the regime changes and the datum count does not.
    Rest,
    /// `changeW`: the regime changes.
    Change,
    /// `afterW t`: a rest round taken while the regime has more than `t` data.
    After(u32),
}

impl Weight {
    /// The weight of one step `r → r'`.
    pub fn of(self, r: &RungRegime, r2: &RungRegime) -> usize {
        usize::from(match self {
            Weight::Growth => r2.data != r.data,
            Weight::Rest => r2 != r && r2.data == r.data,
            Weight::Change => r2 != r,
            Weight::After(t) => r2 != r && r2.data == r.data && t < r.data,
        })
    }
}

/// `tally w b h`: the weight summed along the replay; a refused event ends the sum at zero
/// for the remainder, as in the Lean definition.
pub fn tally(w: Weight, b: &RungRegime, h: &[RungEvent]) -> usize {
    match h.split_first() {
        None => 0,
        Some((e, rest)) => match b.step(e) {
            None => 0,
            Some(r) => w.of(b, &r) + tally(w, &r, rest),
        },
    }
}

/// `everyCount`.
pub fn every_count(h: &[RungEvent]) -> usize {
    h.len()
}

/// `admittingCount`: the events that are not supplies.
pub fn admitting_count(h: &[RungEvent]) -> usize {
    h.iter().filter(|e| !matches!(e, RungEvent::Supply(_))).count()
}

/// `changingCount base h`: `None` when the history is refused.
pub fn changing_count(base: &RungRegime, h: &[RungEvent]) -> Option<usize> {
    base.replay(h).map(|_| tally(Weight::Change, base, h))
}

#[cfg(test)]
mod tests {
    use super::*;
    use RungEvent::*;

    fn alphabet() -> Vec<RungEvent> {
        vec![
            Supply(0),
            AdmitDatum,
            AdmitForm(1),
            AdmitForm(0),
            AdmitInst(0, vec![0]),
            AdmitInst(0, vec![1]),
            AdmitRuleAll(0),
            Impose(0, 1),
            Impose(1, 0),
        ]
    }

    fn histories(len: usize) -> Vec<Vec<RungEvent>> {
        let a = alphabet();
        let mut out = vec![vec![]];
        let mut frontier: Vec<Vec<RungEvent>> = vec![vec![]];
        for _ in 0..len {
            let mut next = Vec::new();
            for h in &frontier {
                for e in &a {
                    let mut g = h.clone();
                    g.push(e.clone());
                    next.push(g);
                }
            }
            out.extend(next.iter().cloned());
            frontier = next;
        }
        out
    }

    fn bases() -> Vec<RungRegime> {
        vec![RungRegime::genesis(), RungRegime::base_r2l(), RungRegime::new(1, &[1], &[], &[], &[])]
    }

    #[test]
    fn decided_fixtures_of_round_counts() {
        let g = RungRegime::genesis();
        // split_fixture
        let split = [AdmitDatum, AdmitForm(1), AdmitDatum];
        let end = RungRegime::new(2, &[1], &[], &[], &[]);
        assert_eq!(g.replay(&split), Some(end.clone()));
        assert_eq!(
            (tally(Weight::Growth, &g, &split), tally(Weight::Rest, &g, &split), tally(Weight::Change, &g, &split)),
            (2, 1, 3)
        );
        assert_eq!(changing_count(&g, &split), Some(3));
        assert_ne!(end.elems(), g.elems() + 2);
        // pinned_fixture
        let a = [AdmitDatum, AdmitDatum, Impose(0, 1)];
        let b = [Supply(4), AdmitDatum, AdmitDatum, Supply(7), Impose(0, 1), Impose(0, 1)];
        assert_eq!(g.replay(&a), Some(RungRegime::base_r2l()));
        assert_eq!(g.replay(&b), Some(RungRegime::base_r2l()));
        for h in [&a[..], &b[..]] {
            assert_eq!((tally(Weight::Rest, &g, h), tally(Weight::After(1), &g, h)), (1, 1));
        }
        assert_eq!((tally(Weight::Growth, &g, &b), tally(Weight::Change, &g, &b)), (2, 3));
        // naming_bound_attained
        assert_eq!(RungRegime::base_r2l().naming(1), g.naming(1) + tally(Weight::After(1), &g, &a));
        assert_eq!(g.naming(1), 0);
        // tail_needs_empty_base_naming
        let late = RungRegime::new(1, &[], &[], &[], &[(0, 1)]);
        let late_end = RungRegime::new(1, &[1], &[], &[], &[(0, 1)]);
        assert_eq!(late.replay(&[AdmitForm(1)]), Some(late_end.clone()));
        assert_eq!(late.naming(1), 1);
        assert_eq!(late_end.naming(1), tally(Weight::Rest, &late, &[AdmitForm(1)]));
        assert_ne!(tally(Weight::After(1), &late, &[AdmitForm(1)]), tally(Weight::Rest, &late, &[AdmitForm(1)]));
        // recurrence_applies / no_return_needs_change / stutter_returns
        let r2l = RungRegime::base_r2l();
        assert_eq!(tally(Weight::Change, &r2l, &[Impose(0, 1), Supply(2)]), 0);
        assert_eq!(r2l.step(&Supply(0)), Some(r2l.clone()));
        // counts_of_class_instance: two different histories to regimes that differ by
        // exchanging data 0 and 2; the three counts agree.
        let ha = [AdmitDatum, AdmitDatum, AdmitDatum, AdmitForm(1), AdmitInst(0, vec![0])];
        let hb = [AdmitForm(1), AdmitDatum, AdmitDatum, AdmitDatum, AdmitInst(0, vec![2])];
        assert_eq!(g.replay(&ha), Some(RungRegime::new(3, &[1], &[(0, vec![0])], &[], &[])));
        assert_eq!(g.replay(&hb), Some(RungRegime::new(3, &[1], &[(0, vec![2])], &[], &[])));
        for w in [Weight::Growth, Weight::Rest, Weight::Change] {
            assert_eq!(tally(w, &g, &ha), tally(w, &g, &hb));
        }
        assert_eq!((tally(Weight::Growth, &g, &ha), tally(Weight::Rest, &g, &ha), tally(Weight::Change, &g, &ha)), (3, 2, 5));
    }

    #[test]
    fn decided_fixtures_of_succession_count() {
        let g = RungRegime::genesis();
        // law_fixture
        let h = [AdmitDatum, AdmitForm(1), Supply(0)];
        let end = RungRegime::new(1, &[1], &[], &[], &[]);
        assert_eq!(g.replay(&h), Some(end.clone()));
        assert_eq!(tally(Weight::Change, &g, &h), 2);
        assert_eq!(end.elems(), 2);
        assert_ne!(end.elems(), g.elems() + h.len());
        // order_fixture
        let h2 = [AdmitDatum, AdmitDatum, Impose(0, 1), Impose(0, 1)];
        assert!(tally(Weight::Change, &g, &h2) < admitting_count(&h2));
        assert!(admitting_count(&[AdmitDatum, Supply(0)]) < every_count(&[AdmitDatum, Supply(0)]));
        // every_not_given_base: two histories genesis -> genesis with different EVERY counts
        assert_eq!(g.replay(&[]), g.replay(&[Supply(0)]));
        assert_ne!(every_count(&[]), every_count(&[Supply(0)]));
        // admitting_not_given_base: two histories genesis -> baseR2L, different ADMITTING
        assert_eq!(g.replay(&h2[..3]), g.replay(&h2));
        assert_ne!(admitting_count(&h2[..3]), admitting_count(&h2));
        // changing_not_of_regime: the same end regime from two bases, different CHANGING
        let r2l = RungRegime::base_r2l();
        assert_eq!(g.replay(&h2[..3]), r2l.replay(&[]));
        assert_ne!(tally(Weight::Change, &g, &h2[..3]), tally(Weight::Change, &r2l, &[]));
        // no_return_instance
        let one = RungRegime::new(1, &[], &[], &[], &[]);
        assert_eq!(g.step(&AdmitDatum), Some(one.clone()));
        assert_eq!(one.replay(&[AdmitForm(1)]), Some(end.clone()));
        assert!(g.elems() < end.elems() && end != g);
    }

    #[test]
    fn count_laws_on_all_short_histories() {
        let hs = histories(5);
        let mut accepted = 0;
        for b in bases() {
            for h in &hs {
                let (gr, rs, ch) = (tally(Weight::Growth, &b, h), tally(Weight::Rest, &b, h), tally(Weight::Change, &b, h));
                // changes_eq_growths_add_rest, with no acceptance hypothesis
                assert_eq!(ch, gr + rs);
                // changes_le_admitting_le_every
                assert!(ch <= admitting_count(h) && admitting_count(h) <= every_count(h));
                let Some(r) = b.replay(h) else {
                    assert_eq!(changing_count(&b, h), None);
                    continue;
                };
                accepted += 1;
                // growths_counted, rest_counted, elems_eq_base_add_changes
                assert_eq!(r.data as usize, b.data as usize + gr);
                assert_eq!(r.elems(), b.elems() + gr + rs);
                // changingCount_eq_size_diff, growths_rest_from_regimes
                assert_eq!(changing_count(&b, h), Some(r.elems() - b.elems()));
                assert_eq!(rs, (r.elems() - b.elems()) - (r.data - b.data) as usize);
                // still_of_no_changes
                if ch == 0 {
                    assert_eq!(r, b);
                }
                // no_return: a history that changes anything never ends at its base
                assert_eq!(r == b, ch == 0);
                for t in 0..3 {
                    // after_le_rest, naming_bounded, tail_forced
                    let af = tally(Weight::After(t), &b, h);
                    assert!(af <= rs);
                    assert!(r.naming(t) <= b.naming(t) + af);
                    if b.naming(t) == 0 && r.naming(t) == rs {
                        assert_eq!(af, rs);
                    }
                }
                // tally_append at every cut
                for cut in 0..=h.len() {
                    let m = b.replay(&h[..cut]).unwrap();
                    assert_eq!(ch, tally(Weight::Change, &b, &h[..cut]) + tally(Weight::Change, &m, &h[cut..]));
                }
            }
        }
        assert!(accepted > 1000);
    }

    #[test]
    fn single_step_kinds() {
        for b in bases() {
            for h in histories(3) {
                let Some(r) = b.replay(&h) else { continue };
                for e in alphabet() {
                    let Some(r2) = r.step(&e) else { continue };
                    let (g, s, c) = (Weight::Growth.of(&r, &r2), Weight::Rest.of(&r, &r2), Weight::Change.of(&r, &r2));
                    // step_kinds: exactly one of still / growth / rest
                    if r2 == r {
                        assert_eq!((g, s, c), (0, 0, 0));
                    } else if r2.data == r.data + 1 {
                        assert_eq!((g, s, c, r2.elems()), (1, 0, 1, r.elems() + 1));
                    } else {
                        assert_eq!((g, s, c, r2.elems()), (0, 1, 1, r.elems() + 1));
                        assert_eq!(r2.data, r.data);
                    }
                    // changeW_supply, changeW_le_admitting
                    assert!(c <= usize::from(!matches!(e, Supply(_))));
                    // naming_step
                    for t in 0..3 {
                        assert!(r2.naming(t) <= r.naming(t) + Weight::After(t).of(&r, &r2));
                    }
                }
            }
        }
    }

    #[test]
    fn pinned_by_requirement_on_all_short_histories_to_base_r2l() {
        // Every history of length <= 5 from genesis that reaches baseR2L has exactly one
        // rest round, taken after the second datum.
        let g = RungRegime::genesis();
        let mut found = 0;
        for h in histories(5) {
            if g.replay(&h) == Some(RungRegime::base_r2l()) {
                found += 1;
                assert_eq!((tally(Weight::Rest, &g, &h), tally(Weight::After(1), &g, &h)), (1, 1));
            }
        }
        assert!(found > 1);
    }
}
