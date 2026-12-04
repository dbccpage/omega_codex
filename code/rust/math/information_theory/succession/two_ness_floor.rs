//! DER-137 (L57-TWO-NESS-FLOOR-AND-STEP-KEEP).
//!
//! Lean module mirrored on finite instances: `fm/lean/WitnessedDifference/TwoNessFloor.lean`
//! (`holdsTwo_parts`, `step_counts_le`, `replay_parts_le`, `replay_formInst_le`,
//! `twoness_needs_four`, `twoness_floor_from_base`, `twoness_needs_two_from_R2L`,
//! `twoness_needs_two_from_R2F`, `twoPoint_holdsTwo`, `twoness_floor_attained`,
//! `twoness_from_R2L_attained`, `twoness_from_R2F_attained`,
//! `base_history_rejected_from_genesis`, `holdsTwo_step_keep`,
//! `not_holdsTwo_of_rule_covers`, `twoness_lost_by_inst`,
//! `twoness_lost_by_rule_single_form`, `twoness_lost_by_rule`,
//! `rule_loss_needs_single_form`, `holdsTwo_of_reps`, `reps_of_no_insts`,
//! `no_twoness_without_insts`, `reps_twoPoint`, `reps_length_one_no_twoness`), with
//! `wfCtx`, `separable`, `collapsed`, `HoldsTwo`, `twoPoint`, `binaryForm`, `unaryOnBinary`
//! of `fm/lean/WitnessedDifference/RungIso.lean`. The regime carrier is `rung_counts`.
//!
//! Not mirrored: `reps_iso` (needs an isomorphism), and the statements about the Boolean
//! unary reading `holdsTwoBool` (`holdsTwoBool_to_holdsTwo`, `bool_floor`,
//! `readings_differ_*`); only the `separable` halves of the two `readings_differ` fixtures
//! are checked.
//!
//! Legacy source: new, no legacy Rust source. The Lean module is a core-only reconstruction
//! of 19L57G1@217130a `research/second_profile/lean/SecondProfile/{Stage,Keep,Classes}.lean`;
//! the local 19L57G1 checkout (45bb098) was not read.
//!
//! Layer: structural obstruction. The floor is a minimum: task = reach a regime in which two
//! admitted data are separable by a well-formed context; comparison class = accepted
//! histories of `stepRung` from `genesisRegime` (every event kind, any length); cost measure
//! = number of events. The least number is 4. Here the lower bound is checked by replaying
//! every history of length at most 3 over a listed alphabet; the Lean theorem covers all
//! events. `separable` is decided by enumerating every well-formed context. A mirror, not a
//! proof.

use super::rung_counts::{RungEvent, RungRegime};

/// `RungCtx`: a form with slots, `None` being a hole.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RungCtx {
    pub form: u32,
    pub slots: Vec<Option<u32>>,
}

/// `derivableRung r i`: the instance is admitted, or its form has a uniform rule.
pub fn derivable(r: &RungRegime, i: &(u32, Vec<u32>)) -> bool {
    r.insts.contains(i) || r.rules.contains(&i.0)
}

/// `plugCtx c d`.
pub fn plug(c: &RungCtx, d: u32) -> (u32, Vec<u32>) {
    (c.form, c.slots.iter().map(|s| s.unwrap_or(d)).collect())
}

/// Every `wfCtx r` context: an admitted form, slots of its arity, at least one hole, filled
/// slots naming admitted data.
pub fn wf_contexts(r: &RungRegime) -> Vec<RungCtx> {
    let mut out = Vec::new();
    for (f, &arity) in r.forms.iter().enumerate() {
        let options = r.data as usize + 1;
        for code in 0..options.pow(arity) {
            let slots: Vec<Option<u32>> = (0..arity)
                .map(|k| (code / options.pow(k) % options).checked_sub(1).map(|x| x as u32))
                .collect();
            if slots.contains(&None) {
                out.push(RungCtx { form: f as u32, slots });
            }
        }
    }
    out
}

/// `separable r d d'`.
pub fn separable(r: &RungRegime, d: u32, d2: u32) -> bool {
    wf_contexts(r).iter().any(|c| derivable(r, &plug(c, d)) != derivable(r, &plug(c, d2)))
}

/// `HoldsTwo r`: two admitted data are separable.
pub fn holds_two(r: &RungRegime) -> bool {
    (0..r.data).any(|d| (0..r.data).any(|d2| separable(r, d, d2)))
}

/// `Reps r l`: admitted entries, pairwise separable, every admitted datum collapsed with one.
pub fn reps(r: &RungRegime, l: &[u32]) -> bool {
    l.iter().all(|&x| x < r.data)
        && (0..l.len()).all(|i| (i + 1..l.len()).all(|j| separable(r, l[i], l[j])))
        && (0..r.data).all(|d| l.iter().any(|&x| !separable(r, d, x)))
}

/// `parts r`.
pub fn parts(r: &RungRegime) -> usize {
    r.data as usize + r.forms.len() + r.insts.len()
}

/// `formInst r`.
pub fn form_inst(r: &RungRegime) -> usize {
    r.forms.len() + r.insts.len()
}

/// `twoPoint`.
pub fn two_point() -> RungRegime {
    RungRegime::new(2, &[1], &[(0, vec![0])], &[], &[])
}

/// `twoNessFromEmpty4`.
pub fn two_ness_from_empty4() -> Vec<RungEvent> {
    vec![RungEvent::AdmitDatum, RungEvent::AdmitDatum, RungEvent::AdmitForm(1), RungEvent::AdmitInst(0, vec![0])]
}

/// `twoNessFromR2L2`.
pub fn two_ness_from_r2l2() -> Vec<RungEvent> {
    vec![RungEvent::AdmitForm(1), RungEvent::AdmitInst(0, vec![0])]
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
            AdmitForm(2),
            AdmitInst(0, vec![0]),
            AdmitInst(0, vec![1]),
            AdmitInst(0, vec![0, 1]),
            AdmitInst(1, vec![0]),
            AdmitRuleAll(0),
            Impose(0, 1),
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

    #[test]
    fn floor_of_four_events_is_attained_and_not_undercut() {
        let g = RungRegime::genesis();
        // twoness_floor_attained
        let h4 = two_ness_from_empty4();
        assert_eq!(h4.len(), 4);
        assert_eq!(g.replay(&h4), Some(two_point()));
        assert!(holds_two(&two_point()));
        // twoness_needs_four, over every history of length <= 3 on the alphabet
        let mut accepted = 0;
        for h in histories(3) {
            if let Some(t) = g.replay(&h) {
                accepted += 1;
                assert!(!holds_two(&t));
                // replay_parts_le, replay_formInst_le
                assert!(parts(&t) <= h.len() && form_inst(&t) <= h.len());
            }
        }
        assert!(accepted > 50);
        // Some history of length 4 holds two, and every one that does has the three parts.
        let mut holders = 0;
        for h in histories(4).into_iter().filter(|h| h.len() == 4) {
            if let Some(t) = g.replay(&h) {
                if holds_two(&t) {
                    holders += 1;
                    // holdsTwo_parts
                    assert!(t.data >= 2 && !t.forms.is_empty() && !t.insts.is_empty());
                }
            }
        }
        assert!(holders >= 1);
    }

    #[test]
    fn floor_of_two_events_from_the_two_given_bases() {
        let r2l = RungRegime::base_r2l();
        let r2f = RungRegime::new(3, &[], &[], &[], &[(1, 2)]);
        let h2 = two_ness_from_r2l2();
        // twoness_from_R2L_attained, twoness_from_R2F_attained
        let end_l = RungRegime::new(2, &[1], &[(0, vec![0])], &[], &[(0, 1)]);
        let end_f = RungRegime::new(3, &[1], &[(0, vec![0])], &[], &[(1, 2)]);
        assert_eq!(r2l.replay(&h2), Some(end_l.clone()));
        assert_eq!(r2f.replay(&h2), Some(end_f.clone()));
        assert!(holds_two(&end_l) && holds_two(&end_f));
        // base_history_rejected_from_genesis
        assert_eq!(RungRegime::genesis().replay(&h2), None);
        // twoness_needs_two_from_R2L / R2F / twoness_floor_from_base
        for base in [r2l, r2f] {
            for h in histories(3) {
                if let Some(t) = base.replay(&h) {
                    if holds_two(&t) {
                        assert!(h.len() >= 2);
                        assert!(form_inst(&base) + h.len() >= 2);
                    }
                }
            }
        }
    }

    #[test]
    fn keeping_and_losing_two_ness_along_a_step() {
        let tp = two_point();
        // twoness_lost_by_inst
        let r = tp.step(&AdmitInst(0, vec![1])).unwrap();
        assert!(holds_two(&tp) && !holds_two(&r));
        // twoness_lost_by_rule
        let r = tp.step(&AdmitRuleAll(0)).unwrap();
        assert!(!holds_two(&r));
        // rule_loss_needs_single_form: with two forms the rule on form 0 does not end it
        let two_forms = RungRegime::new(2, &[1, 1], &[(1, vec![0])], &[], &[]);
        let after = two_forms.step(&AdmitRuleAll(0)).unwrap();
        assert!(holds_two(&two_forms) && holds_two(&after));
        // holdsTwo_step_keep and step_counts_le, on every reachable state of length <= 4
        let g = RungRegime::genesis();
        for h in histories(4) {
            let Some(t) = g.replay(&h) else { continue };
            for e in alphabet() {
                let Some(t2) = t.step(&e) else { continue };
                assert!(parts(&t2) <= parts(&t) + 1 && form_inst(&t2) <= form_inst(&t) + 1);
                if holds_two(&t) && !matches!(e, AdmitInst(..) | AdmitRuleAll(_)) {
                    assert!(holds_two(&t2));
                }
            }
            // not_holdsTwo_of_rule_covers, no_twoness_without_insts
            if (0..t.forms.len() as u32).all(|f| t.rules.contains(&f)) || t.insts.is_empty() {
                assert!(!holds_two(&t));
            }
            // twoness_lost_by_rule_single_form
            if t.forms.len() == 1 {
                assert!(!holds_two(&t.step(&AdmitRuleAll(0)).unwrap()));
            }
        }
    }

    #[test]
    fn representative_lists() {
        // reps_twoPoint, holdsTwo_of_reps
        assert!(reps(&two_point(), &[0, 1]));
        // reps_length_one_no_twoness
        let one = RungRegime::new(1, &[], &[], &[], &[]);
        assert!(reps(&one, &[0]) && !holds_two(&one));
        // reps_of_no_insts on reachable states
        let g = RungRegime::genesis();
        for h in histories(3) {
            let Some(t) = g.replay(&h) else { continue };
            if t.insts.is_empty() && t.data > 0 {
                assert!(reps(&t, &[0]));
            }
            // holdsTwo_of_reps: a representative list of length >= 2 gives two-ness
            for a in 0..t.data {
                for b in a + 1..t.data {
                    if reps(&t, &[a, b]) {
                        assert!(holds_two(&t));
                    }
                }
            }
        }
    }

    #[test]
    fn separable_halves_of_the_reading_fixtures() {
        // binaryForm: separable by the context (0, [none, none]).
        let binary = RungRegime::new(2, &[2], &[(0, vec![0, 0])], &[], &[]);
        assert!(holds_two(&binary));
        let c = RungCtx { form: 0, slots: vec![None, None] };
        assert!(derivable(&binary, &plug(&c, 0)) && !derivable(&binary, &plug(&c, 1)));
        // unaryOnBinary: a one-argument instance on a binary form; data are not separable.
        let unary_on_binary = RungRegime::new(2, &[2], &[(0, vec![0])], &[], &[]);
        assert!(!separable(&unary_on_binary, 0, 1));
    }
}
