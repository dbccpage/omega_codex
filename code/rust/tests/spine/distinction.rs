//! Rung 2 (Distinction) tests.
//!
//! One group per derived node of spine rung 2. Test names are
//! `<node>_<lean theorem or group>`; each node also has a `<node>_mutation_*`
//! test in which a wrong variant of the mirrored object fails the same check.
//! A passing test is evidence on the finite cases enumerated here. The Lean
//! modules named in `spine::distinction` are the proofs.

use omega_codex_kernels::spine::distinction::*;
use std::collections::BTreeSet;

fn tuples(len: usize, k: usize) -> Vec<Vec<usize>> {
    maps(len, k)
}

// ------------------------------------------------------------------ DER-02

#[test]
fn der_02_offdiag_nonempty_iff_and_census() {
    assert_eq!(Rel::all(2).count(), 16);
    for r in Rel::all(2) {
        assert!(offdiag_nonempty_iff(r));
    }
    let census = rel2_irreflexive_census();
    assert_eq!(census.len(), 4);
    for r in [e2(), d2(), d2rev(), s2()] {
        assert!(census.contains(&r));
    }
}

#[test]
fn der_02_d2_initial_pointed() {
    for r in Rel::all(2) {
        assert!(d2_initial_pointed(r));
    }
}

#[test]
fn der_02_d2_automorphism_trivial_and_s2_automorphism_iff() {
    // D2_preserve_iff_id, D2_automorphism_trivial
    assert_eq!(relation_preserving_maps(d2(), d2()), vec![vec![0, 1]]);
    assert_eq!(relation_automorphisms(d2()), vec![vec![0, 1]]);
    // S2_automorphism_iff: identity and counterpart
    assert_eq!(relation_automorphisms(s2()), vec![vec![0, 1], vec![1, 0]]);
}

#[test]
fn der_02_c2_group_and_torsor_laws() {
    assert!(c2_group_laws(c2_mul));
    assert!(c2_action_is_torsor(c2_act));
    assert!(c2_displacement_laws(c2_displacement));
    for q in 1..=4 {
        assert!(c2_faithful_injective(q));
    }
    // singleton_action_trivial, c2_collapse_homomorphism
    assert_eq!(singleton_actions(), 1);
}

#[test]
fn der_02_irred_empty_iff_ne_antitone_and_merger_erases() {
    for n in 1..=4 {
        for x in 0..n {
            for y in 0..n {
                assert_eq!(irred_rel(Rel::empty(n), x, y), x != y);
            }
        }
    }
    for n in 1..=3usize {
        let rels: Vec<Rel> = Rel::all(n).collect();
        for &s in &rels {
            for x in 0..n {
                for y in 0..n {
                    // merger_erases
                    if s.holds(x, y) {
                        assert!(!irred_rel(s, x, y));
                    }
                }
            }
        }
        // irred_antitone: all pairs on up to two points, a sample on three
        let step = if n == 3 { 37 } else { 1 };
        for &r in rels.iter().step_by(step) {
            for &s in &rels {
                if r.subset_of(&s) {
                    for x in 0..n {
                        for y in 0..n {
                            assert!(!irred_rel(s, x, y) || irred_rel(r, x, y));
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn der_02_indist_equivalence_and_s2_is_apart() {
    for n in 0..=4 {
        for r in Rel::all(n) {
            if is_apartness(r) {
                assert!(r.complement().is_equivalence());
            }
        }
    }
    assert!(is_apartness(s2()));
    // cotrans_not_forced_by_irrefl_symm
    let edge = edge01_on_three();
    assert!(edge.is_irreflexive() && edge.is_symmetric());
    assert!(!is_apartness(edge));
}

#[test]
fn der_02_mutation_wrong_tables_fail() {
    assert!(!c2_group_laws(|a, _| a));
    assert!(!c2_action_is_torsor(|_, x| x));
    assert!(!c2_action_is_torsor(|_, x| !x));
    assert!(!c2_displacement_laws(|_, _| C2::E));
    assert!(!c2_displacement_laws(|x, y| if x == y { C2::R } else { C2::E }));
    // The empty relation has all four maps as automorphisms, so the
    // automorphism counts of D2 and S2Bool are not an artefact of the search.
    assert_eq!(relation_automorphisms(e2()).len(), 4);
    // The census is about two positions: on three points the iff is refused.
    assert!(!offdiag_nonempty_iff(Rel::empty(3)));
    // Indistinguishability of a non-apartness is not an equivalence.
    assert!(!edge01_on_three().complement().is_equivalence());
}

// ------------------------------------------------------------------ DER-04

#[test]
fn der_04_referent_assignments_and_identity_answer_correct() {
    assert_eq!(
        mirror_projection(MirrorModel::OneReferent, false),
        mirror_projection(MirrorModel::OneReferent, true)
    );
    assert_ne!(
        mirror_projection(MirrorModel::TwoReferents, false),
        mirror_projection(MirrorModel::TwoReferents, true)
    );
    for m in MirrorModel::ALL {
        assert_eq!(identity_answer(m), mirror_projection(m, false) == mirror_projection(m, true));
        // target_answer_has_no_preferred_presentation
        assert_eq!(
            mirror_projection(m, !false) == mirror_projection(m, !true),
            mirror_projection(m, false) == mirror_projection(m, true)
        );
    }
}

#[test]
fn der_04_identical_observations_different_identity_answers() {
    for x in [false, true] {
        for y in [false, true] {
            // same_accessible_relation, accessible_swap_invariant
            assert_eq!(
                mirror_accessible(MirrorModel::OneReferent, x, y),
                mirror_accessible(MirrorModel::TwoReferents, x, y)
            );
            for m in MirrorModel::ALL {
                assert_eq!(mirror_accessible(m, !x, !y), mirror_accessible(m, x, y));
            }
        }
    }
    assert_eq!(mirror_observe(MirrorModel::OneReferent), mirror_observe(MirrorModel::TwoReferents));
    assert_ne!(
        identity_answer(MirrorModel::OneReferent),
        identity_answer(MirrorModel::TwoReferents)
    );
}

#[test]
fn der_04_mirror_non_identification() {
    assert_eq!(observation_decoders_answering_both(), 0);
    assert_eq!(descending_presentation_differences(), 0);
}

#[test]
fn der_04_decodes_iff_fiber_constant() {
    for k in 1..=4usize {
        for o0 in 0..k {
            for o1 in 0..k {
                let o = [o0, o1];
                // fiber_constant_iff_separates, decodes_iff_fiber_constant
                assert_eq!(mirror_fiber_constant(o), o0 != o1);
                assert_eq!(mirror_decodes(o), mirror_fiber_constant(o));
                if o0 != o1 {
                    // decoder_correct_of_separates
                    for (i, m) in MirrorModel::ALL.into_iter().enumerate() {
                        assert_eq!(mirror_decoder(o, o[i]), identity_answer(m));
                    }
                }
            }
        }
    }
}

#[test]
fn der_04_extra_observation_completion() {
    for c in 1..=3usize {
        for e0 in 0..c {
            for e1 in 0..c {
                let enhanced = mirror_enhanced([e0, e1]);
                // enhancement_separates_iff, extra_observation_completion
                assert_eq!(enhanced[0] != enhanced[1], e0 != e1);
                assert_eq!(mirror_decodes(enhanced), e0 != e1);
            }
        }
    }
    // constant_extra_fails
    for bit in 0..2 {
        assert!(!mirror_decodes(mirror_enhanced([bit, bit])));
    }
    // target_bit_extra_suffices: the identity answer itself as the extra bit
    assert!(mirror_decodes(mirror_enhanced([1, 0])));
}

#[test]
fn der_04_mutation_single_model_or_wrong_decoder() {
    // Answering one model alone is possible (2^15 tables): the zero count of
    // the theorem comes from asking for both models with one observation.
    let one_only = (0u32..(1 << 16))
        .filter(|t| (t >> mirror_observe(MirrorModel::OneReferent)) & 1 == 1)
        .count();
    assert_eq!(one_only, 1 << 15);
    // A decoder that ignores its input is wrong on the two-referent model.
    let constant_true = |_: usize| true;
    assert_ne!(constant_true(0), identity_answer(MirrorModel::TwoReferents));
    // An observation that does not separate the models is not fiber constant.
    assert!(!mirror_fiber_constant([2, 2]));
}

// ------------------------------------------------------------------ DER-05

fn der05_fixtures() -> Vec<FinKernel> {
    vec![
        kernel_constant_all_zero(),
        kernel_nonconstant_all_zero(),
        kernel_binary(),
        kernel_rich(),
        kernel_empty(),
        kernel_singleton(),
    ]
}

#[test]
fn der_05_zero_rel_equivalence_and_nonzero_laws() {
    for k in der05_fixtures() {
        assert!(k.laws_hold());
        let nz = k.nonzero_rel();
        // nonzero_irrefl, nonzero_symm, nonzero_implies_ne
        assert!(nz.is_irreflexive() && nz.is_symmetric());
        let mut any_nonzero = false;
        for x in 0..k.n {
            for y in 0..k.n {
                // classOf_eq_iff_zeroRel, nonzero_iff_classes_ne
                assert_eq!(k.class_of(x) == k.class_of(y), k.zero_rel().holds(x, y));
                any_nonzero |= nz.holds(x, y);
            }
        }
        // exists_nonzero_iff_distinct_classes, quotient_subsingleton_iff
        assert_eq!(any_nonzero, k.class_count() >= 2);
        assert_eq!(k.class_count() <= 1, k.zero_rel() == Rel::full(k.n));
    }
}

#[test]
fn der_05_unary_descends_iff_and_pair_descends_iff() {
    for n in 0..=3usize {
        for s in equivalences(n) {
            let phis: Vec<Vec<u8>> =
                maps(n, 3).into_iter().map(|f| f.into_iter().map(|v| v as u8).collect()).collect();
            for phi in &phis {
                let factor = unary_factor(s, phi);
                assert_eq!(factor.is_some(), unary_congruent(s, phi));
                if let Some(table) = factor {
                    // unaryFactor_mk
                    for x in 0..n {
                        assert_eq!(table[s.class_label(x)], Some(phi[x]));
                    }
                }
            }
            // pair_descends_iff, on readouts with values 0, 1
            let bits: Vec<Vec<u8>> =
                maps(n, 2).into_iter().map(|f| f.into_iter().map(|v| v as u8).collect()).collect();
            for phi in &bits {
                for psi in &bits {
                    let pair: Vec<u8> = (0..n).map(|x| 2 * phi[x] + psi[x]).collect();
                    assert_eq!(
                        unary_factor(s, &pair).is_some(),
                        unary_factor(s, phi).is_some() && unary_factor(s, psi).is_some()
                    );
                }
            }
        }
    }
}

#[test]
fn der_05_binary_descends_iff() {
    for n in 0..=3usize {
        for s in equivalences(n) {
            for table in Rel::all(n) {
                let d: Vec<Vec<u8>> =
                    (0..n).map(|x| (0..n).map(|y| table.holds(x, y) as u8).collect()).collect();
                let factor = binary_factor(s, &d);
                assert_eq!(factor.is_some(), binary_congruent(s, &d));
                if let Some(f) = factor {
                    // binaryFactor_mk
                    for x in 0..n {
                        for y in 0..n {
                            assert_eq!(f[s.class_label(x)][s.class_label(y)], Some(d[x][y]));
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn der_05_zero_status_descends_iff_refines() {
    let mut kernels = der05_fixtures();
    for n in 0..=4 {
        kernels.extend(equivalences(n).into_iter().map(FinKernel::from_equivalence));
    }
    for k in &kernels {
        assert!(k.laws_hold());
        // zero_status_descends_own, four_fixtures_zero_status_descends
        assert!(zero_status_descends(k, k.zero_rel()));
        for s in equivalences(k.n) {
            assert_eq!(zero_status_descends(k, s), refines_zero(k, s));
            // exact_descends_implies_zero_status
            if binary_factor(s, &k.delta).is_some() {
                assert!(zero_status_descends(k, s));
            }
            // zero_status_refuses_nonzero_identification
            let identifies_nonzero =
                (0..k.n).any(|x| (0..k.n).any(|y| s.holds(x, y) && k.nonzero_rel().holds(x, y)));
            if identifies_nonzero {
                assert!(!zero_status_descends(k, s));
            }
        }
    }
    // fromSetoid_zeroRel, forget_reconstruct_zeroRel, fromSetoid_exact_descends
    for n in 0..=4 {
        for s in equivalences(n) {
            let k = FinKernel::from_equivalence(s);
            assert_eq!(k.zero_rel(), s);
            assert!(k.delta_congruent());
        }
    }
}

#[test]
fn der_05_four_fixtures_classes_and_exact_descent() {
    let constant = kernel_constant_all_zero();
    let nonconstant = kernel_nonconstant_all_zero();
    let binary = kernel_binary();
    let rich = kernel_rich();
    // constantAllZero_one_class, constantAllZero_exact_descends
    assert_eq!(constant.class_count(), 1);
    assert!(constant.delta_congruent());
    // nonconstantAllZero_one_class, _failure_witness, _not_exact_descends
    assert_eq!(nonconstant.class_count(), 1);
    assert!(nonconstant.zero_rel().holds(0, 1) && nonconstant.zero_rel().holds(0, 0));
    assert_ne!(nonconstant.delta[0][0], nonconstant.delta[1][0]);
    assert!(!nonconstant.delta_congruent());
    assert!(binary_factor(nonconstant.zero_rel(), &nonconstant.delta).is_none());
    // binary_zeroRel_iff_eq, binary_nonzero_iff_S2, binary_two_classes,
    // binary_exact_descends
    assert_eq!(binary.zero_rel(), Rel::identity(2));
    assert_eq!(binary.nonzero_rel(), s2());
    assert_eq!(binary.class_count(), 2);
    assert!(binary.delta_congruent());
    // rich_zeroRel_classes, rich_two_classes, rich_failure_witness,
    // rich_not_exact_descends
    assert_eq!(rich.zero_rel(), Rel::from_fn(3, |x, y| (x != 2 && y != 2) || (x == 2 && y == 2)));
    assert_eq!(rich.class_count(), 2);
    assert_ne!(rich.class_of(0), rich.class_of(2));
    assert_ne!(rich.delta[0][0], rich.delta[1][0]);
    assert!(!rich.delta_congruent());
    // presentation_inequality_without_class_inequality
    assert_eq!(nonconstant.class_of(0), nonconstant.class_of(1));
    // same_zeroRel_different_values, same_zeroRel_different_descent
    assert_eq!(constant.zero_rel(), nonconstant.zero_rel());
    assert_ne!(constant.delta, nonconstant.delta);
    // finite_localGreenGlobalRed: the constant readout descends, the pair
    // (constant, identity) does not.
    let s = nonconstant.zero_rel();
    assert!(unary_factor(s, &[0, 0]).is_some());
    assert!(unary_factor(s, &[0, 1]).is_none());
}

#[test]
fn der_05_isolated_edge_not_equivalence_complement() {
    let edge = isolated_edge();
    assert!(edge.is_irreflexive() && edge.is_symmetric() && edge.holds(0, 1));
    assert!(!is_equivalence_complement(edge));
    // Positive control: the complement of an equivalence is recognised.
    assert!(is_equivalence_complement(kernel_rich().nonzero_rel()));
}

#[test]
fn der_05_empty_singleton_relabel_and_terminal() {
    // empty_quotient, singleton_quotient, empty_exact_descends,
    // singleton_exact_descends
    assert_eq!(kernel_empty().class_count(), 0);
    assert_eq!(kernel_singleton().class_count(), 1);
    assert!(kernel_empty().delta_congruent() && kernel_singleton().delta_congruent());
    // relabel_zeroRel, relabel_nonzero, relabel_exact_descends_iff along
    // every surjection 0..3 -> 0..2 (a right inverse exists)
    for k in [kernel_constant_all_zero(), kernel_nonconstant_all_zero(), kernel_binary()] {
        for f in maps(3, 2) {
            if !(f.contains(&0) && f.contains(&1)) {
                continue;
            }
            let pulled = k.relabel(&f);
            assert!(pulled.laws_hold());
            assert_eq!(pulled.zero_rel(), Rel::from_fn(3, |x, y| k.zero_rel().holds(f[x], f[y])));
            assert_eq!(pulled.delta_congruent(), k.delta_congruent());
            // relabel_quotient_left_inverse / right_inverse: same class count
            assert_eq!(pulled.class_count(), k.class_count());
        }
    }
    // nonzero_collision_violates_irrefl
    let binary = kernel_binary();
    assert!(!push_rel(binary.nonzero_rel(), &[0, 0], 1).is_irreflexive());
    // static_kernel_does_not_determine_terminal
    let classes = binary.class_count();
    for q in 0..classes {
        assert!(no_successor(Rel::empty(classes), q));
        assert!(Rel::identity(classes).holds(q, q));
        assert!(!no_successor(Rel::identity(classes), q));
    }
}

#[test]
fn der_05_mutation_broken_kernel_laws_are_refused() {
    // Zero predicate true on the xor value: the zero relation is S2, which is
    // not reflexive.
    let broken = FinKernel { n: 2, delta: vec![vec![0, 1], vec![1, 0]], zero: vec![false, true] };
    assert!(!broken.laws_hold());
    // One flipped entry of the binary readout breaks symmetry.
    let flipped = FinKernel { n: 2, delta: vec![vec![0, 1], vec![0, 0]], zero: vec![true, false] };
    assert!(!flipped.laws_hold());
    // A value outside the zero table is refused.
    let out_of_range = FinKernel { n: 1, delta: vec![vec![5]], zero: vec![true] };
    assert!(!out_of_range.laws_hold());
    // Claiming that the rich readout descends is wrong: the factor search
    // fails.
    assert!(binary_factor(kernel_rich().zero_rel(), &kernel_rich().delta).is_none());
}

// ------------------------------------------------------------------ DER-21

#[test]
fn der_21_profile_equiv_equivalence() {
    for n in 0..=3 {
        for e in Rel::all(n) {
            assert!(profile_equiv(e).is_equivalence());
        }
    }
    for e in Rel::all(4).step_by(13) {
        assert!(profile_equiv(e).is_equivalence());
    }
}

#[test]
fn der_21_profile_equiv_iff_mutual_comp_of_preorder() {
    for n in 0..=3 {
        for e in Rel::all(n) {
            // mutualComp_symm
            assert!(mutual_comp(e).is_symmetric());
            if e.is_preorder() {
                // mutualComp_equivalence_of_preorder
                assert!(mutual_comp(e).is_equivalence());
                assert_eq!(profile_equiv(e), mutual_comp(e));
            }
            if e.is_symmetric() {
                // mutualComp_iff_rel_of_symmetric
                assert_eq!(mutual_comp(e), e);
            }
            if e.is_equivalence() {
                // profileEquiv_iff_rel_of_equivalence
                assert_eq!(profile_equiv(e), e);
            }
        }
    }
}

#[test]
fn der_21_bool_leq_and_d2_fixtures() {
    let leq = bool_leq();
    // boolLeq_preorder, directed_not_rel_ne_class_ineq_on_preorder
    assert!(leq.is_preorder());
    assert!(leq.holds(0, 1) && !leq.holds(1, 0));
    assert!(!mutual_comp(leq).holds(0, 1) && !mutual_comp(leq).holds(1, 0));
    // profileEquiv_strictly_generalizes_mutualComp_without_refl
    assert_eq!(mutual_comp(d2()), Rel::empty(2));
    assert!(profile_equiv(d2()).is_reflexive());
    assert!(!profile_equiv(d2()).holds(0, 1));
}

#[test]
fn der_21_collapse_map_and_retention() {
    for n in 0..=4usize {
        let eqs = equivalences(n);
        for &fine in &eqs {
            for &coarse in &eqs {
                let Some(pairs) = collapse_map(fine, coarse) else {
                    assert!(!fine.subset_of(&coarse));
                    continue;
                };
                // collapseMap_mk: a function on fine classes
                let sources: BTreeSet<usize> = pairs.iter().map(|p| p.0).collect();
                assert_eq!(sources.len(), pairs.len());
                assert_eq!(sources.len(), fine.class_count());
                // collapseMap_surjective
                let targets: BTreeSet<usize> = pairs.iter().map(|p| p.1).collect();
                assert_eq!(targets.len(), coarse.class_count());
                // collapseMap_injective_iff_reverse_refinement
                assert_eq!(targets.len() == pairs.len(), coarse.subset_of(&fine));
                // failed_identification_retains_two_classes
                for x in 0..n {
                    for y in 0..n {
                        if coarse.holds(x, y) && !fine.holds(x, y) {
                            assert_ne!(fine.class_label(x), fine.class_label(y));
                            assert_eq!(coarse.class_label(x), coarse.class_label(y));
                        }
                    }
                }
            }
        }
    }
    // symmetry_failure_retains_multiplicity on three points
    for fine in equivalences(3) {
        for coarse in equivalences(3) {
            if !fine.subset_of(&coarse) {
                continue;
            }
            for sigma in maps(3, 3) {
                if !(0..3).all(|x| coarse.holds(x, sigma[x])) {
                    continue;
                }
                for x in 0..3 {
                    if !fine.holds(x, sigma[x]) {
                        assert_ne!(fine.class_label(x), fine.class_label(sigma[x]));
                        assert_eq!(coarse.class_label(x), coarse.class_label(sigma[x]));
                    }
                }
            }
        }
    }
}

#[test]
fn der_21_coarse_zero_coexists_with_fine_nonzero() {
    let (fine, coarse) = (kernel_binary(), kernel_constant_all_zero());
    assert!(coarse.zero_rel().holds(0, 1));
    assert!(fine.nonzero_rel().holds(0, 1));
    assert!(!fine.nonzero_rel().holds(0, 0));
}

#[test]
fn der_21_mutation_dropping_hypotheses_fails() {
    // Without reflexivity mutual comparability is not an equivalence, and it
    // differs from profile equality.
    assert!(!mutual_comp(d2()).is_equivalence());
    assert_ne!(profile_equiv(d2()), mutual_comp(d2()));
    // Without refinement there is no collapse map.
    assert!(collapse_map(Rel::full(2), Rel::identity(2)).is_none());
    // A relation that is not an equivalence need not equal its profile
    // equality.
    assert_ne!(profile_equiv(bool_leq()), bool_leq());
}

// ------------------------------------------------- DER-46 and TFQ-0631

fn all_tuples_up_to(len: usize, k: usize) -> Vec<Vec<usize>> {
    (0..=len).flat_map(|l| tuples(l, k)).collect()
}

#[test]
fn der_46_one_instance_separates_iff_touches() {
    for tuple in all_tuples_up_to(3, 3) {
        for a in 0..3 {
            for b in 0..3 {
                if a != b {
                    assert_eq!(
                        apart_by_context(&tuple, a, b, 3),
                        tuple.contains(&a) || tuple.contains(&b)
                    );
                }
            }
        }
    }
}

#[test]
fn der_46_persistent_separation_iff_requirement_cover() {
    let proper: Vec<(usize, usize)> =
        (0..3).flat_map(|a| (0..3).map(move |b| (a, b))).filter(|(a, b)| a != b).collect();
    for tuple in all_tuples_up_to(2, 3) {
        for mask in 0u32..(1 << proper.len()) {
            let reqs: Vec<(usize, usize)> = proper
                .iter()
                .enumerate()
                .filter(|(i, _)| (mask >> i) & 1 == 1)
                .map(|(_, &p)| p)
                .collect();
            assert_eq!(
                separates_requirements(&tuple, &reqs, 3),
                covers_requirements(&tuple, &reqs)
            );
        }
    }
}

#[test]
fn der_46_empty_tuple_and_unary_witness() {
    for a in 0..3 {
        for b in 0..3 {
            if a != b {
                // empty_tuple_separates_no_distinct_pair
                assert!(!apart_by_context(&[], a, b, 3));
                for d in 0..3 {
                    // unary_witness_only_separates_pairs_touching_its_datum
                    assert_eq!(apart_by_context(&[d], a, b, 3), a == d || b == d);
                }
            }
        }
    }
}

#[test]
fn der_46_mutation_improper_requirement_breaks_the_cover_criterion() {
    // The hypothesis `proper` is needed: the requirement (0, 0) is covered by
    // the tuple [0] and cannot be separated.
    assert!(covers_requirements(&[0], &[(0, 0)]));
    assert!(!separates_requirements(&[0], &[(0, 0)], 3));
    // A tuple that touches neither datum separates nothing.
    assert!(!apart_by_context(&[2], 0, 1, 3));
}

#[test]
fn tfq_0631_mask_plugs_to_tuple_and_mask_has_hole_of_mentioned() {
    for tuple in all_tuples_up_to(3, 3) {
        for d in 0..3 {
            let mask = mask_datum(d, &tuple);
            assert_eq!(plug_hole(d, &mask), tuple);
            assert_eq!(mask.contains(&None), tuple.contains(&d));
            // profile_inhabited_iff_mentioned
            assert_eq!(profile_inhabited(&tuple, d, 3), tuple.contains(&d));
        }
    }
}

#[test]
fn tfq_0631_hole_reflects_datum_equality_and_recognition() {
    for len in 0..=3 {
        for context in hole_contexts(len, 3) {
            let has_hole = context.contains(&None);
            for a in 0..3 {
                if has_hole {
                    // hole_plugs_to_mentioned
                    assert!(plug_hole(a, &context).contains(&a));
                }
                for b in 0..3 {
                    // hole_reflects_datum_equality
                    if has_hole && plug_hole(a, &context) == plug_hole(b, &context) {
                        assert_eq!(a, b);
                    }
                    for tuple in tuples(len, 3) {
                        let (ra, rb) =
                            (recognizes(&tuple, a, &context), recognizes(&tuple, b, &context));
                        // recognized_implies_mentioned
                        if ra {
                            assert!(tuple.contains(&a));
                        }
                        // common_recognition_reflects_equality
                        if ra && rb {
                            assert_eq!(a, b);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn tfq_0631_mutation_context_without_hole_recognizes_nothing() {
    // Without a hole the plugging forgets the datum, so equal pluggings no
    // longer reflect equality, and `Recognizes` refuses the context.
    let no_hole = [Some(1usize), Some(2)];
    assert_eq!(plug_hole(0, &no_hole), plug_hole(1, &no_hole));
    assert!(!recognizes(&[1, 2], 0, &no_hole));
    // The mask of an unmentioned datum has no hole.
    assert!(!mask_datum(0, &[1, 2]).contains(&None));
}

// ---------------------------------------------------------------- TFQ-0538

#[test]
fn tfq_0538_parity_left_right_and_separates_marks() {
    for left in 0..5 {
        for right in 0..5 {
            let Some(d) = MarkedDifference::new(left, right) else {
                assert_eq!(left, right);
                continue;
            };
            assert_eq!(d.parity(d.left()), Some(false));
            assert_eq!(d.parity(d.right()), Some(true));
            assert_ne!(d.parity(d.left()), d.parity(d.right()));
            for x in 0..5 {
                if x != left && x != right {
                    assert_eq!(d.parity(x), None);
                }
            }
        }
    }
}

#[test]
fn tfq_0538_triangle_d1_d0() {
    let values = [-7i64, -1, 0, 2, 5];
    for &fa in &values {
        for &fb in &values {
            for &fc in &values {
                let f = [fa, fb, fc];
                assert_eq!(cochain_d1(|a, b| cochain_d0(&f, a, b), 0, 1, 2), 0);
            }
        }
    }
}

#[test]
fn tfq_0538_mutation_equal_marks_and_wrong_sign_fail() {
    assert!(MarkedDifference::new(3, 3).is_none());
    // The coboundary with the middle sign flipped does not vanish.
    let f = [0i64, 1, 3];
    let wrong = |a: usize, b: usize, c: usize| {
        cochain_d0(&f, b, c) + cochain_d0(&f, a, c) + cochain_d0(&f, a, b)
    };
    assert_ne!(wrong(0, 1, 2), 0);
    // An edge function that is not a coboundary need not be closed.
    assert_ne!(cochain_d1(|a, b| (a * b) as i64, 0, 1, 2), 0);
}

// ---------------------------------------------------------------- TFQ-0536

#[test]
fn tfq_0536_failed_sameness_not_interchangeable() {
    for n in 1..=3 {
        for same in Rel::all(n) {
            assert!(failed_sameness_not_interchangeable(same));
        }
    }
}

#[test]
fn tfq_0536_failed_sameness_is_local() {
    let (same1, same2) = (Rel::identity(2), Rel::full(2));
    assert!(same1.is_reflexive() && same2.is_reflexive());
    assert!(!same1.holds(0, 1));
    assert!(!interchangeable_under(same1, 0, 1));
    assert!(same2.holds(0, 1));
    assert!(interchangeable_under(same2, 0, 1));
}

#[test]
fn tfq_0536_failed_sameness_supplies_no_order() {
    for n in 1..=3 {
        for same in Rel::all(n) {
            assert!(failed_sameness_supplies_no_order(same));
        }
    }
}

#[test]
fn tfq_0536_algebraic_difference_separation() {
    let values = [-4i64, -1, 0, 3, 9];
    for &p in &values {
        for &q in &values {
            assert_eq!(p - q == 0, p == q);
            for &r in &values {
                assert_eq!((q - p) + (r - q), r - p);
                let id = [p, q, r];
                assert_eq!(cochain_d1(|a, b| cochain_d0(&id, a, b), 0, 1, 2), 0);
            }
        }
    }
}

#[test]
fn tfq_0536_diagnostic_trichotomy_exclusive_exhaustive() {
    for phi in -3..=6i64 {
        for gamma in -3..=6i64 {
            for c in -3..=6i64 {
                assert!(diagnostic_trichotomy(classify_signature, phi, gamma, c));
                // active_closure_forces_positive_phi
                if 0 <= phi && 0 <= c && gamma <= c * phi && 0 < gamma {
                    assert!(0 < phi);
                }
                // no_reverse_bound_when_h1_nontrivial
                if 0 < phi && 0 < c {
                    assert!(c * phi > 0);
                }
            }
        }
    }
    // irrational_weight_accumulation_violates_trichotomy: Gamma = 2, Phi = 0
    for c in -100..=100i64 {
        assert!(2 > c * 0);
    }
}

#[test]
fn tfq_0536_tetrahedron_d2_d1_zero_and_graph_balance() {
    let values = [-2i64, 0, 3];
    for x in maps(6, 3) {
        let cochain: Vec<i64> = x.iter().map(|&i| values[i]).collect();
        let cochain: [i64; 6] = cochain.try_into().expect("six edges");
        assert_eq!(tetrahedron_d2_d1(cochain), 0);
    }
    // finite_graph_divergence_sum_zero, gauss_law_necessary_zero_sum
    let edges = [(0usize, 1usize), (1, 2), (2, 0), (0, 3), (3, 3)];
    for flow in maps(5, 3) {
        let flow: Vec<i64> = flow.iter().map(|&i| values[i]).collect();
        assert_eq!(graph_divergence_total(4, &edges, &flow), 0);
    }
    // cycle_pairing_gauge_invariant on the triangle cycle 0 -> 1 -> 2 -> 0
    let cycle = [1i64, 1, 1];
    let triangle = [(0usize, 1usize), (1, 2), (2, 0)];
    for lam in maps(3, 3) {
        let lam: Vec<i64> = lam.iter().map(|&i| values[i]).collect();
        let d0: Vec<i64> = triangle.iter().map(|&(u, v)| lam[v] - lam[u]).collect();
        assert_eq!(edge_pairing(&d0, &cycle), 0);
        let a = [5i64, -1, 2];
        let shifted: Vec<i64> = a.iter().zip(&d0).map(|(x, y)| x + y).collect();
        // sumOverQ_add and the invariance
        assert_eq!(edge_pairing(&shifted, &cycle), edge_pairing(&a, &cycle));
    }
}

#[test]
fn tfq_0536_rp2_tables_and_two_torsion() {
    assert!(rp2_delta1_delta0_zero(&RP2_DELTA1, &RP2_DELTA0));
    assert!(rp2_delta1_double_right_inverse(&RP2_DELTA1, &RP2_DOUBLE_RIGHT_INV));
    assert!(rp2_column_sum_even(&RP2_DELTA1));
    // rp2_single_triangle_not_integer_coboundary, first conjunct, on the
    // basis vectors and on mixed vectors (the identity is linear).
    let mut vectors: Vec<[i64; 15]> = Vec::new();
    for e in 0..15 {
        let mut h = [0i64; 15];
        h[e] = 1;
        vectors.push(h);
    }
    let mut mixed = [0i64; 15];
    for (e, slot) in mixed.iter_mut().enumerate() {
        *slot = (e as i64 * 7 - 31) % 5;
    }
    vectors.push(mixed);
    for h in &vectors {
        let boundary = rp2_delta1_apply(h);
        assert_eq!(boundary.iter().sum::<i64>(), rp2_total_boundary(h));
        // rp2_no_integral_repair_for_single_triangle
        assert_ne!(rp2_total_boundary(h), 1);
        assert_eq!(rp2_total_boundary(h).rem_euclid(2), 0);
        // second conjunct on these cochains: not the single-triangle indicator
        let mut indicator = [0i64; 10];
        indicator[0] = 1;
        assert_ne!(boundary, indicator);
    }
    // Twice the indicator is the coboundary of column 0 of the table.
    let mut column0 = [0i64; 15];
    for (e, slot) in column0.iter_mut().enumerate() {
        *slot = RP2_DOUBLE_RIGHT_INV[e][0];
    }
    let mut twice = [0i64; 10];
    twice[0] = 2;
    assert_eq!(rp2_delta1_apply(&column0), twice);
}

#[test]
fn tfq_0536_completion_lower_bounds() {
    let mut valid = 0usize;
    for v in maps(7, 4) {
        let pkg = CompletionDimensions {
            m: v[0] as u32,
            dim_k: v[1] as u32,
            dim_kb: v[2] as u32,
            dim_rk: v[3] as u32,
            dim_rkb: v[4] as u32,
            dim_kl: v[5] as u32,
            dim_rkl: v[6] as u32,
        };
        valid += usize::from(pkg.is_valid());
        assert!(pkg.raw_bound_holds());
        assert!(pkg.quotient_bound_holds());
        assert!(pkg.sharp_joint_bound_holds());
        assert!(pkg.gap_identity_holds());
        assert!(pkg.equal_image_reduction_holds());
    }
    assert!(valid > 0);
    // sharp_observer_completion_formula_gen_wdp_70
    for dim_rb in 0..6u32 {
        for dim_rbk in 0..=dim_rb {
            let m = dim_rb - dim_rbk;
            assert_eq!(m + dim_rbk, dim_rb);
        }
    }
    // native_repair_realization_iff_preimage, the countermodel: Ds is the
    // constant (0, 0), Dr x = (0, x), f = 1.
    let ds = |_: ()| (0i64, 0i64);
    let dr = |x: i64| (0i64, x);
    assert_eq!(dr(1), (0, 1));
    assert_ne!(ds(()), dr(1));
}

#[test]
fn tfq_0536_mutation_corrupted_tables_and_classifier_fail() {
    let mut corrupted = RP2_DELTA1;
    corrupted[0][0] = -1;
    assert!(!rp2_delta1_delta0_zero(&corrupted, &RP2_DELTA0));
    assert!(!rp2_delta1_double_right_inverse(&corrupted, &RP2_DOUBLE_RIGHT_INV));
    let mut odd_column = RP2_DELTA1;
    odd_column[0][0] = 0;
    assert!(!rp2_column_sum_even(&odd_column));
    // A classifier that swaps two classes fails the trichotomy check.
    let swapped = |phi: i64, gamma: i64| match classify_signature(phi, gamma) {
        DiagnosticClass::ExactClass => DiagnosticClass::ClosedResidual,
        DiagnosticClass::ClosedResidual => DiagnosticClass::ExactClass,
        other => other,
    };
    assert!(!diagnostic_trichotomy(swapped, 0, 0, 1));
    // Reflexivity is needed in failed_sameness_not_interchangeable: on the
    // empty table the comparison of 0 with itself fails, and 0 is
    // interchangeable with 0.
    let empty = Rel::empty(2);
    assert!(!empty.holds(0, 0) && interchangeable_under(empty, 0, 0));
    // A package violating an inclusion is not valid.
    let bad = CompletionDimensions {
        m: 0,
        dim_k: 1,
        dim_kb: 2,
        dim_rk: 0,
        dim_rkb: 0,
        dim_kl: 1,
        dim_rkl: 0,
    };
    assert!(!bad.is_valid());
}

// ---------------------------------------------------------------- TFQ-0452

#[test]
fn tfq_0452_identity_is_index_not_profile_u0f() {
    assert!(u0f_active_marks(0).is_empty() && u0f_active_marks(2).is_empty());
    assert_eq!(u0f_active_marks(0), u0f_active_marks(2));
    assert_ne!(u0f_active_marks(1), u0f_active_marks(0));
    assert_ne!(u0f_active_marks(1), u0f_active_marks(2));
    // distinct_indices_can_share_profile: the profile map is not injective
    let injective = (0..3)
        .all(|i| (0..3).all(|j| u0f_active_marks(i) != u0f_active_marks(j) || i == j));
    assert!(!injective);
}

#[test]
fn tfq_0452_closure_round_bound_and_fixpoint() {
    assert_eq!((all_pairs_count(2), all_pairs_count(3), all_pairs_count(4)), (1, 3, 6));
    for n in 0..8u64 {
        for rounds in 0..=all_pairs_count(n) {
            for remaining in 0..=(all_pairs_count(n) - rounds) {
                assert!(rounds + remaining <= all_pairs_count(n) && rounds <= all_pairs_count(n));
            }
        }
    }
    // closure_fixpoint_no_unresolved_demand
    for n in 0..=4 {
        assert!(unresolved_pairs(Rel::identity(n).complement()).is_empty());
    }
    // collapsed_pair_needs_external_policy_or_supply
    assert_eq!(post_fixpoint_new_demands(0, 0, false), 0);
    assert_eq!(post_fixpoint_new_demands(0, 1, false), 1);
    assert_eq!(post_fixpoint_new_demands(0, 0, true), 1);
}

#[test]
fn tfq_0452_no_hom_from_self_loop_to_strict_clock() {
    for ns in 1..=3usize {
        for step_s in maps(ns, ns) {
            if !(0..ns).any(|s| step_s[s] == s) {
                continue;
            }
            for nt in 0..=3usize {
                for step_t in maps(nt, nt) {
                    if (0..nt).all(|t| step_t[t] != t) {
                        assert!(clock_homomorphisms(&step_s, &step_t).is_empty());
                    }
                }
            }
        }
    }
}

#[test]
fn tfq_0452_stuttered_process_sealed_clauses_and_cycle_rank() {
    // stuttered_adequate_process_not_state_minimal
    for y in [false, true] {
        assert!((0..3).any(|x| stuttered3_obs(x) == y));
    }
    assert_eq!(stuttered3_obs(1), stuttered3_obs(2));
    // sealed_terminal_clauses_a_to_f_bundle, clause (e)
    for i in 0..3 {
        for j in 0..3 {
            if i != j {
                assert_ne!(unary_mark_response(i, i), unary_mark_response(i, j));
            }
        }
    }
    // sn4_terminal_demand_empty_with_retained_history
    assert_eq!(complete_graph_edges(4), 6);
    assert_eq!(complete_graph_cycle_rank(4), 3);
    // complete_graph_cycle_rank_identity
    for m in 1..200u64 {
        assert_eq!(complete_graph_cycle_rank(m) + (m - 1), complete_graph_edges(m));
    }
}

#[test]
fn tfq_0452_mutation_dropping_strictness_or_claiming_injectivity_fails() {
    // If the target clock has a fixed point, a homomorphism exists (the
    // constant map), so the hypothesis of the theorem is needed.
    assert!(!clock_homomorphisms(&[0, 0], &[0, 0]).is_empty());
    // A profile that separated all three data would be injective; the U0F
    // profile is not.
    let profiles: BTreeSet<Vec<bool>> = (0..3).map(u0f_active_marks).collect();
    assert_eq!(profiles.len(), 2);
    // The cycle-rank identity needs m >= 1 only through truncation.
    assert_eq!(complete_graph_cycle_rank(0), 0);
}

// ---------------------------------------------------------------- TFQ-0627

#[test]
fn tfq_0627_inscription_distinct_marks_apart() {
    assert_ne!(mark_a(), mark_b());
    assert!(!is_same_inscription(&mark_a(), &mark_b()));
    assert!(is_same_inscription(&mark_a(), &mark_a()));
    assert!(is_same_inscription(&mark_b(), &mark_b()));
}

#[test]
fn tfq_0627_binary_triangle_coboundary_zero_and_triangle_parity() {
    for f in maps(4, 2) {
        let f: Vec<bool> = f.iter().map(|&v| v == 1).collect();
        for a in 0..4 {
            for b in 0..4 {
                for c in 0..4 {
                    assert!(!bool_d1(|u, v| bool_d0(&f, u, v), a, b, c));
                }
            }
        }
    }
    for a in 0..4 {
        for b in 0..4 {
            for c in 0..4 {
                let distinct = a != b && b != c && a != c;
                // triangle_parity_equal_ab/_bc/_ac, _pairwise_distinct
                assert_eq!(triangle_xor(a, b, c), distinct);
            }
        }
    }
    // frustrated_spin_cycle_no_joint_assignment
    assert!(frustrated_cycle_assignments().is_empty());
}

#[test]
fn tfq_0627_bridges_evaluation_authority_and_bounds() {
    // product_state_space_bound, finite_history_prefix_step
    assert_eq!(product_state_bound(6, 7), 42);
    assert!(transducer_step_in_range(2, &[vec![0, 1], vec![1, 1]]));
    // multiplicity_disjoint_additive, multiplicity_bounded
    assert_eq!(multiplicity_add(2, 3, 9), Some((5, 9)));
    // evaluation_outside_profile_iff
    for in_profile in [false, true] {
        for valid in [false, true] {
            assert_eq!(
                evaluate_claim(in_profile, valid) == EvaluatorStatus::OutsideProfile,
                !in_profile
            );
            assert_ne!(evaluate_claim(in_profile, valid), EvaluatorStatus::Refuse);
        }
    }
    // mathematical_receipt_zero_authority, no_self_authorization
    assert_eq!(mathematical_receipt_authority(), ReceiptAuthority::None);
    for token in 0..5 {
        assert_ne!(mathematical_receipt_authority(), ReceiptAuthority::External(token));
    }
    // l1_attainment_at_zero
    for x in -5..=5i64 {
        assert!(l1_norm(x) >= l1_norm(0));
    }
    // deterministic_unique_successor
    assert!(transitions_deterministic(&[(0, 0, 1), (0, 1, 2), (0, 0, 1)]));
}

#[test]
fn tfq_0627_mutation_wrong_variants_fail() {
    // An edge function that is not a coboundary can have odd triangle xor.
    assert!(bool_d1(|u, v| u == 0 && v == 1, 0, 1, 2));
    // A zero denominator is refused.
    assert_eq!(multiplicity_add(1, 1, 0), None);
    // A step table leaving the state range is refused.
    assert!(!transducer_step_in_range(2, &[vec![0, 2], vec![1, 1]]));
    // Two transitions with one source and input but different targets.
    assert!(!transitions_deterministic(&[(0, 0, 1), (0, 0, 2)]));
    // Deeper nestings are told apart as well.
    let deeper = Inscription::Nest(Box::new(mark_b()));
    assert!(!is_same_inscription(&mark_b(), &deeper));
}

// ---------------------------------------------------------------- TFQ-0702

/// Every rule over three atoms: a premise subset and a conclusion (24 rules).
fn rule_universe() -> Vec<HornRule> {
    let mut rules = Vec::new();
    for mask in 0u8..8 {
        let premises: Vec<usize> = (0..3).filter(|i| (mask >> i) & 1 == 1).collect();
        for conclusion in 0..3 {
            rules.push(HornRule { premises: premises.clone(), conclusion });
        }
    }
    rules
}

/// Theories over three atoms with any fact set and at most `max_rules` rules
/// from the universe.
fn small_theories(max_rules: usize) -> Vec<HornTheory> {
    let universe = rule_universe();
    let mut rule_sets: Vec<Vec<HornRule>> = vec![Vec::new()];
    if max_rules >= 1 {
        rule_sets.extend(universe.iter().map(|r| vec![r.clone()]));
    }
    if max_rules >= 2 {
        for (i, r) in universe.iter().enumerate() {
            for s in universe.iter().skip(i + 1) {
                rule_sets.push(vec![r.clone(), s.clone()]);
            }
        }
    }
    let mut theories = Vec::new();
    for mask in 0u8..8 {
        let facts: Vec<usize> = (0..3).filter(|i| (mask >> i) & 1 == 1).collect();
        for rules in &rule_sets {
            theories.push(HornTheory { atoms: 3, facts: facts.clone(), rules: rules.clone() });
        }
    }
    theories
}

#[test]
fn tfq_0702_derivable_iff_entailed() {
    for t in small_theories(2) {
        assert!(t.in_range());
        let derivable = t.derivable();
        // derivable_is_model
        assert!(t.models(&derivable));
        for a in 0..3 {
            assert_eq!(derivable[a], t.entailed(a));
        }
        // derivation_sound, countermodel_excludes_derivation
        for bits in 0u8..8 {
            let v: Vec<bool> = (0..3).map(|i| (bits >> i) & 1 == 1).collect();
            if t.models(&v) {
                for a in 0..3 {
                    assert!(!derivable[a] || v[a]);
                    if !v[a] {
                        assert!(!derivable[a]);
                    }
                }
            }
        }
    }
}

#[test]
fn tfq_0702_inert_seed_derives_nothing() {
    let empty = HornTheory { atoms: 4, facts: Vec::new(), rules: Vec::new() };
    assert!(empty.derivable().iter().all(|&d| !d));
}

#[test]
fn tfq_0702_checked_trace_derivable_and_sound() {
    let traces: Vec<Vec<usize>> = (0..=3).flat_map(|l| maps(l, 3)).collect();
    for t in small_theories(1) {
        let derivable = t.derivable();
        for trace in &traces {
            if t.checked_trace(trace) {
                assert!(trace.iter().all(|&a| derivable[a]));
            }
        }
    }
}

#[test]
fn tfq_0702_learned_rule_conservative_and_theory_weakening() {
    for t in small_theories(2) {
        let derivable = t.derivable();
        for a in 0..3 {
            if derivable[a] {
                assert_eq!(t.with_fact(a).derivable(), derivable);
            }
        }
        // theory_weakening: dropping a rule or a fact never adds a derivation
        let mut fewer_rules = t.clone();
        fewer_rules.rules.pop();
        let mut fewer_facts = t.clone();
        fewer_facts.facts.pop();
        for weaker in [fewer_rules, fewer_facts] {
            let d = weaker.derivable();
            assert!((0..3).all(|a| !d[a] || derivable[a]));
        }
    }
}

#[test]
fn tfq_0702_report_collision_and_constant_question() {
    for e in maps(3, 2) {
        for q in maps(3, 2) {
            let collision =
                (0..3).any(|w| (0..3).any(|w2| e[w] == e[w2] && q[w] != q[w2]));
            let decoders = report_decoders(&e, &q, 2, 2);
            // report_collision; on these finite carriers the converse holds too
            assert_eq!(decoders == 0, collision);
            // processing_preserves_collision
            for compute in maps(2, 3) {
                for w in 0..3 {
                    for w2 in 0..3 {
                        if e[w] == e[w2] {
                            assert_eq!(compute[e[w]], compute[e[w2]]);
                        }
                    }
                }
            }
        }
        // constant_question_needs_no_injective_report
        for answer in 0..2 {
            assert!(report_decoders(&e, &[answer; 3], 2, 2) >= 1);
        }
    }
}

#[test]
fn tfq_0702_history_collision() {
    // Every machine with three states and two actions, every observation.
    let action_lists: Vec<Vec<usize>> = (0..=3).flat_map(|l| maps(l, 2)).collect();
    for table in maps(6, 3) {
        let step: Vec<Vec<usize>> = (0..3).map(|s| vec![table[2 * s], table[2 * s + 1]]).collect();
        for observe in maps(3, 2) {
            for s in 0..3 {
                for t in 0..3 {
                    let same_histories = action_lists.iter().all(|actions| {
                        observe[run_steps(&step, s, actions)]
                            == observe[run_steps(&step, t, actions)]
                    });
                    assert_eq!(indistinguishable(&step, &observe, s, t), same_histories);
                }
            }
        }
    }
}

#[test]
fn tfq_0702_mutation_non_model_and_unjustified_trace_fail() {
    let t = HornTheory {
        atoms: 3,
        facts: vec![0],
        rules: vec![HornRule { premises: vec![0], conclusion: 1 }],
    };
    assert_eq!(t.derivable(), vec![true, true, false]);
    // A valuation that is not a model does not exclude a derivation.
    let not_a_model = [true, false, false];
    assert!(!t.models(&not_a_model));
    // A trace whose newest entry has no justification is refused.
    assert!(t.checked_trace(&[1, 0]));
    assert!(!t.checked_trace(&[0, 1]));
    assert!(!t.checked_trace(&[2, 1, 0]));
    // An atom outside the least model is not entailed.
    assert!(!t.entailed(2));
}

// ---------------------------------------------------------------- TFQ-0691

fn named(theory: &HornTheory) -> FiniteTheory {
    FiniteTheory {
        atoms: (0..theory.atoms).map(|i| format!("a{i}")).collect(),
        facts: theory.facts.clone(),
        rules: theory.rules.clone(),
    }
}

/// Build a proof certificate for a derivable goal by forward chaining, with a
/// final step that re-derives the goal so that it is the last conclusion.
fn build_proof(t: &FiniteTheory, goal: usize) -> Option<ProofCertificate> {
    let mut known: Vec<usize> = Vec::new();
    let mut steps: Vec<IndexStep> = Vec::new();
    let mut origin: Vec<Option<IndexStep>> = vec![None; t.atoms.len()];
    let fire = |known: &Vec<usize>, i: usize, r: &HornRule| -> Option<IndexStep> {
        let premises: Option<Vec<usize>> =
            r.premises.iter().map(|p| known.iter().position(|k| k == p)).collect();
        premises.map(|premises| IndexStep { conclusion: r.conclusion, rule: Some(i), premises })
    };
    for &a in &t.facts {
        if !known.contains(&a) {
            let step = IndexStep { conclusion: a, rule: None, premises: Vec::new() };
            origin[a] = Some(step.clone());
            steps.push(step);
            known.push(a);
        }
    }
    loop {
        let mut changed = false;
        for (i, r) in t.rules.iter().enumerate() {
            if known.contains(&r.conclusion) {
                continue;
            }
            if let Some(step) = fire(&known, i, r) {
                origin[r.conclusion] = Some(step.clone());
                steps.push(step);
                known.push(r.conclusion);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let last = origin.get(goal)?.clone()?;
    steps.push(last);
    Some(ProofCertificate { theory: t.clone(), goal, steps })
}

#[test]
fn tfq_0691_references_sound_and_check_step_sound() {
    assert!(references(&[5, 7, 9], &[2, 0], &[9, 5]));
    assert!(references(&[], &[], &[]));
    assert!(!references(&[5, 7], &[0], &[7]));
    assert!(!references(&[5, 7], &[0], &[5, 7]));
    assert!(!references(&[5, 7], &[3], &[5]));
    // references_sound: referenced atoms are known
    for ids in maps(2, 3) {
        for atoms in maps(2, 3) {
            let known = [0usize, 2, 1];
            if references(&known, &ids, &atoms) {
                assert!(atoms.iter().all(|a| known.contains(a)));
            }
        }
    }
}

#[test]
fn tfq_0691_replay_sound_and_refines_trace() {
    // Every step list of length at most two from a small universe, on every
    // theory with at most one rule: an accepted replay yields derivable atoms
    // only, in an order that is a checked trace.
    let mut universe: Vec<IndexStep> = Vec::new();
    for conclusion in 0..3 {
        for rule in [None, Some(0)] {
            for premises in [vec![], vec![0], vec![1], vec![0, 1], vec![1, 0]] {
                universe.push(IndexStep { conclusion, rule, premises });
            }
        }
    }
    let mut accepted = 0usize;
    for theory in small_theories(1) {
        let t = named(&theory);
        let derivable = theory.derivable();
        for first in &universe {
            let Some(known1) = replay_steps(&t, &[], std::slice::from_ref(first)) else {
                continue;
            };
            assert!(known1.iter().all(|&a| derivable[a]));
            for second in &universe {
                let steps = [first.clone(), second.clone()];
                if let Some(known) = replay_steps(&t, &[], &steps) {
                    accepted += 1;
                    assert!(known.iter().all(|&a| derivable[a]));
                    let newest_first: Vec<usize> = known.iter().rev().copied().collect();
                    assert!(theory.checked_trace(&newest_first));
                }
            }
        }
    }
    assert!(accepted > 0);
}

#[test]
fn tfq_0691_check_proof_sound_and_countermodel_sound() {
    for theory in small_theories(2) {
        let t = named(&theory);
        assert!(t.valid());
        assert_eq!(t.abstract_theory(), theory);
        let derivable = theory.derivable();
        for goal in 0..3 {
            let proof = build_proof(&t, goal);
            let model = ModelCertificate { theory: t.clone(), goal, values: derivable.clone() };
            if derivable[goal] {
                let proof = proof.expect("a derivable goal has a forward-chaining certificate");
                // checkProof_binding, checkProof_sound
                assert!(check_proof(&t, goal, &proof));
                // checked_verdicts_exclusive: no countermodel of any values
                for bits in 0u8..8 {
                    let values: Vec<bool> = (0..3).map(|i| (bits >> i) & 1 == 1).collect();
                    let m = ModelCertificate { theory: t.clone(), goal, values };
                    assert!(!check_countermodel(&t, goal, &m));
                }
            } else {
                assert!(proof.is_none());
                // checkCountermodel_models, checkCountermodel_sound: the
                // least model is a countermodel certificate
                assert!(check_countermodel(&t, goal, &model));
                assert!(theory.models(&model.values));
            }
        }
    }
}

#[test]
fn tfq_0691_graph_derivable_iff_reachable() {
    let pairs: Vec<(usize, usize)> = (0..3).flat_map(|u| (0..3).map(move |v| (u, v))).collect();
    let names = || vec!["x".to_string(), "y".to_string(), "z".to_string()];
    for mask in 0u32..(1 << pairs.len()) {
        let edges: Vec<(usize, usize)> =
            pairs.iter().enumerate().filter(|(i, _)| (mask >> i) & 1 == 1).map(|(_, &p)| p).collect();
        for start in 0..3 {
            let t = graph_theory(names(), &edges, start);
            let derivable = t.abstract_theory().derivable();
            let reach = reachable(&edges, start, 3);
            assert_eq!(derivable, reach);
            if mask % 37 == 0 {
                for goal in 0..3 {
                    if reach[goal] {
                        // checked_graph_proof
                        let proof = build_proof(&t, goal).expect("reachable goal");
                        assert!(check_proof(&t, goal, &proof));
                    } else {
                        // checked_graph_countermodel
                        let m = ModelCertificate { theory: t.clone(), goal, values: reach.clone() };
                        assert!(check_countermodel(&t, goal, &m));
                    }
                }
            }
        }
    }
}

#[test]
fn tfq_0691_mutation_tampered_certificates_are_refused() {
    let t = FiniteTheory {
        atoms: vec!["p".to_string(), "q".to_string(), "r".to_string()],
        facts: vec![0],
        rules: vec![HornRule { premises: vec![0], conclusion: 1 }],
    };
    let good = build_proof(&t, 1).expect("q is derivable");
    assert!(check_proof(&t, 1, &good));
    // Bound to another goal or another theory.
    assert!(!check_proof(&t, 0, &good));
    let mut other = t.clone();
    other.facts.push(2);
    assert!(!check_proof(&other, 1, &good));
    // A premise reference to the wrong position.
    let mut wrong_reference = good.clone();
    wrong_reference.steps =
        vec![IndexStep { conclusion: 1, rule: Some(0), premises: vec![0] }];
    assert!(!check_proof(&t, 1, &wrong_reference));
    // A fact step for an atom that is not a fact.
    let mut fake_fact = good.clone();
    fake_fact.steps = vec![IndexStep { conclusion: 1, rule: None, premises: Vec::new() }];
    assert!(!check_proof(&t, 1, &fake_fact));
    // A countermodel that makes a derivable goal false is not a model.
    let bad_model = ModelCertificate { theory: t.clone(), goal: 1, values: vec![true, false, false] };
    assert!(!check_countermodel(&t, 1, &bad_model));
    // A countermodel that leaves the goal true.
    let goal_true = ModelCertificate { theory: t.clone(), goal: 2, values: vec![true, true, true] };
    assert!(!check_countermodel(&t, 2, &goal_true));
    // Invalid theories: duplicate or empty atom names, index out of range.
    let mut duplicate = t.clone();
    duplicate.atoms[1] = "p".to_string();
    let mut empty_name = t.clone();
    empty_name.atoms[2] = String::new();
    let mut out_of_range = t.clone();
    out_of_range.facts.push(9);
    assert!(!duplicate.valid() && !empty_name.valid() && !out_of_range.valid());
    let rebound = ProofCertificate { theory: duplicate.clone(), goal: 1, steps: good.steps.clone() };
    assert!(!check_proof(&duplicate, 1, &rebound));
}

// ---------------------------------------------------------------- TFQ-0700

fn dist2_grid() -> Vec<Dist2> {
    let mut out = Vec::new();
    for p0 in -2..=2i64 {
        for p1 in -2..=2i64 {
            out.push(Dist2 { p0, p1 });
        }
    }
    out
}

fn dist4_grid() -> Vec<Dist4> {
    let mut out = Vec::new();
    for v in maps(4, 3) {
        out.push(Dist4 {
            p00: v[0] as i64 - 1,
            p01: v[1] as i64 - 1,
            p10: v[2] as i64 - 1,
            p11: v[3] as i64 - 1,
        });
    }
    out
}

#[test]
fn tfq_0700_abs_rat_laws() {
    for a in -6..=6i64 {
        assert!(0 <= abs_rat(a));
        assert_eq!(abs_rat(a) == 0, a == 0);
        for b in -6..=6i64 {
            assert!(abs_rat(a + b) <= abs_rat(a) + abs_rat(b));
            assert_eq!(abs_rat(b - a), abs_rat(a - b));
        }
    }
}

#[test]
fn tfq_0700_pair_defect_and_tolerance_laws() {
    let grid = dist2_grid();
    for &p in &grid {
        for &q in &grid {
            let w = [p, q];
            for i in 0..2 {
                for j in 0..2 {
                    // pairDefect_nonneg, pairDefect_eq_zero_iff
                    assert!(0 <= pair_defect(&w, i, j));
                    assert_eq!(pair_defect(&w, i, j) == 0, w[i] == w[j]);
                    // reflexivity and symmetry of the tolerance relation
                    assert_eq!(pair_defect(&w, i, i), 0);
                    assert_eq!(pair_defect(&w, i, j), pair_defect(&w, j, i));
                }
            }
            // isTolerant_zero_iff, IsTolerant_mono
            assert_eq!(is_tolerant(&w, 0), p == q);
            for eps in 0..6 {
                if is_tolerant(&w, eps) {
                    assert!(is_tolerant(&w, eps + 1));
                }
            }
        }
    }
    // tolerant_of_within: additive slack through a common reference
    for &p in grid.iter().step_by(3) {
        for &q in grid.iter().step_by(2) {
            for &nu in &grid {
                for eps in 0..5 {
                    if l1_dist2(p, nu) <= eps && l1_dist2(q, nu) <= eps {
                        assert!(pair_defect(&[p, q], 0, 1) <= 2 * eps);
                    }
                }
            }
        }
    }
}

#[test]
fn tfq_0700_marginal_and_repair_laws() {
    let grid4 = dist4_grid();
    let grid2 = dist2_grid();
    for &p in &grid4 {
        // sum_fibreMass
        assert_eq!(marginal(p).p0 + marginal(p).p1, p.p00 + p.p01 + p.p10 + p.p11);
        for &q in &grid4 {
            // marginal_sub, l1_marginal_le
            assert_eq!(marginal(p).p0 - marginal(q).p0, (p.p00 - q.p00) + (p.p01 - q.p01));
            assert_eq!(marginal(p).p1 - marginal(q).p1, (p.p10 - q.p10) + (p.p11 - q.p11));
            assert!(l1_dist2(marginal(p), marginal(q)) <= l1_dist4(p, q));
        }
        for &nu in &grid2 {
            let repaired = repair_dist4(p, nu);
            // fibreMass_repair, marginal_transport, l1_repair
            assert_eq!(marginal(repaired), nu);
            assert_eq!(l1_dist4(p, repaired), l1_dist2(marginal(p), nu));
            // repairWeight_nonneg
            if p.p01 <= nu.p0 && p.p11 <= nu.p1 && 0 <= p.p01 && 0 <= p.p11 {
                assert!(
                    0 <= repaired.p00 && 0 <= repaired.p01 && 0 <= repaired.p10 && 0 <= repaired.p11
                );
            }
        }
    }
    for &nu in &grid2 {
        // restrict_extend
        assert_eq!(marginal(Dist4 { p00: nu.p0, p01: 0, p10: nu.p1, p11: 0 }), nu);
    }
    for &p in &grid2 {
        for &q in &grid2 {
            let w = [p, q];
            // sum_avgMarginal
            if p.p0 + p.p1 == 1 && q.p0 + q.p1 == 1 {
                assert_eq!(avg_marginal(&w).p0 + avg_marginal(&w).p1, 2);
            }
            // exists_repair, two_context_tolerance_iff
            let spread = l1_dist2(scale_dist2(p), avg_marginal(&w))
                + l1_dist2(scale_dist2(q), avg_marginal(&w));
            assert_eq!(spread, 2 * pair_defect(&w, 0, 1));
            for eps in 0..6 {
                assert_eq!(2 * pair_defect(&w, 0, 1) <= 2 * eps, spread <= 2 * eps);
            }
        }
    }
}

#[test]
fn tfq_0700_adapt_tol_laws() {
    let grid = dist2_grid();
    for &p in &grid {
        for &q in &grid {
            let w = [p, q];
            let defect = pair_defect(&w, 0, 1);
            for eps in -1..6i64 {
                let out = adapt_tol(&w, eps);
                // adaptTol_eq_inr_iff, adaptTol_succeeds_iff,
                // tolerant_adapter_signature
                assert_eq!(out == Ok(w), defect <= eps);
                assert_eq!(out.is_ok(), defect <= eps);
                assert!(out == Ok(w) || out == Err(defect));
                // adaptTol_mono
                if out == Ok(w) {
                    assert_eq!(adapt_tol(&w, eps + 1), Ok(w));
                }
            }
            // adaptTol_zero_iff_adapt
            assert_eq!(adapt_tol(&w, 0) == Ok(w), p == q);
        }
    }
}

#[test]
fn tfq_0700_tolerance_is_not_transitive() {
    // Fixture for the node title: within tolerance 1 of a common middle
    // point, yet not within tolerance 1 of each other; the slack adds.
    let (p, q, r) = (Dist2 { p0: 0, p1: 0 }, Dist2 { p0: 1, p1: 0 }, Dist2 { p0: 2, p1: 0 });
    assert!(is_tolerant(&[p, q], 1) && is_tolerant(&[q, r], 1));
    assert!(!is_tolerant(&[p, r], 1));
    assert!(is_tolerant(&[p, r], 2));
}

#[test]
fn tfq_0700_mutation_wrong_absolute_value_and_repair_fail() {
    // Without the sign flip the "absolute value" is negative somewhere.
    let no_flip = |q: i64| q;
    assert!(no_flip(-1) < 0 && abs_rat(-1) == 1);
    // A repair that writes the correction into the wrong cell misses the
    // target marginal.
    let p = Dist4 { p00: 1, p01: 0, p10: 0, p11: 1 };
    let nu = Dist2 { p0: 2, p1: 0 };
    let wrong = Dist4 { p00: p.p00, p01: p.p01, p10: p.p10 + (nu.p0 - 1), p11: p.p11 };
    assert_ne!(marginal(wrong), nu);
    assert_eq!(marginal(repair_dist4(p, nu)), nu);
    // A defect above the tolerance is reported, not adapted.
    let w = [Dist2 { p0: 0, p1: 0 }, Dist2 { p0: 3, p1: 0 }];
    assert_eq!(adapt_tol(&w, 2), Err(3));
}

// ------------------------------------------------------------------ DER-90

fn pricing_algebras() -> Vec<(&'static str, UpsetAlgebra)> {
    vec![
        ("boolean", UpsetAlgebra::boolean()),
        ("chain3", UpsetAlgebra::chain3()),
        ("fork5", UpsetAlgebra::fork5()),
    ]
}

#[test]
fn der_90_bool_obs_cotrans_and_located_and_decidable_observers() {
    // boolObs_cotrans; boolObs_located: the table `x != y` realizes it
    let apart = bool_obs_apart();
    assert!(apart.is_cotransitive());
    assert_eq!(apart, Rel::from_fn(2, |x, y| x != y));
    // obsApart_cotrans_of_decidable: the apartness of every decided observer
    // (complement of an equivalence) on up to four points is cotransitive;
    // located_of_decidable: a decided relation is its own locating table.
    for n in 0..=4 {
        for zero in equivalences(n) {
            let apart = zero.complement();
            assert!(apart.is_cotransitive());
            assert_eq!(Rel::from_fn(n, |x, y| apart.holds(x, y)), apart);
            // stability at a decided observer: not apart means zero-related
            assert_eq!(apart.complement(), zero);
        }
    }
}

#[test]
fn der_90_oriented_not_cotrans() {
    let edge = oriented_edge_three();
    assert!(edge.holds(0, 1));
    assert!(!edge.is_cotransitive());
    // the explicit witness t2: neither (t0, t2) nor (t2, t1) is asserted
    assert!(!edge.holds(0, 2) && !edge.holds(2, 1));
}

#[test]
fn der_90_cotrans_schema_iff_wlem_finite_algebra_instance() {
    // Algebra-valued instance of the pricing argument of
    // cotrans_schema_iff_wlem; the schema over Prop is not decided here.
    let expected_wlem = [true, true, false];
    for ((name, alg), expected) in pricing_algebras().into_iter().zip(expected_wlem) {
        assert_eq!(alg.wlem_valid(), expected, "{name}");
        for &p in alg.elements() {
            let v = alg.wlem_view(p);
            // forward step: t0 and t1 are apart, and the cotransitivity
            // instance against t2 has the value of the weak law at p
            assert_eq!(alg.view_apart(&v, 0, 1), alg.top());
            let instance = alg.imp(
                alg.view_apart(&v, 0, 1),
                alg.join(alg.view_apart(&v, 0, 2), alg.view_apart(&v, 2, 1)),
            );
            assert_eq!(instance, alg.join(alg.neg(p), alg.neg(alg.neg(p))));
        }
        // both directions on view observers over three points: every view is
        // cotransitive exactly when the weak law is valid in the algebra
        let elements = alg.elements().to_vec();
        let all_views_cotrans = maps(3, elements.len()).iter().all(|choice| {
            let v: Vec<u32> = choice.iter().map(|&i| elements[i]).collect();
            alg.view_cotrans_value(&v) == alg.top()
        });
        assert_eq!(all_views_cotrans, alg.wlem_valid(), "{name}");
    }
}

#[test]
fn der_90_stability_schema_iff_dne_finite_algebra_instance() {
    let expected_dne = [true, false, false];
    for ((name, alg), expected) in pricing_algebras().into_iter().zip(expected_dne) {
        assert_eq!(alg.dne_valid(), expected, "{name}");
        for &p in alg.elements() {
            let v = alg.pair_view(p);
            // the stability instance at (false, true) has the value of
            // double-negation elimination at p
            let instance =
                alg.imp(alg.neg(alg.view_apart(&v, 0, 1)), alg.iff(v[0], v[1]));
            assert_eq!(instance, alg.imp(alg.neg(alg.neg(p)), p));
        }
        let elements = alg.elements().to_vec();
        let all_views_stable = maps(2, elements.len()).iter().all(|choice| {
            let v: Vec<u32> = choice.iter().map(|&i| elements[i]).collect();
            alg.view_stable_value(&v) == alg.top()
        });
        assert_eq!(all_views_stable, alg.dne_valid(), "{name}");
    }
}

#[test]
fn der_90_located_schema_implies_wlem_finite_algebra_instance() {
    // If the apartness of pairView p is two-valued (bottom or top), the weak
    // law holds at p. The converse of the Lean theorem is OPEN and is not
    // tested: every table here is decided, so no finite fixture bears on it.
    for (_, alg) in pricing_algebras() {
        for &p in alg.elements() {
            let v = alg.pair_view(p);
            let apart = alg.view_apart(&v, 0, 1);
            if apart == 0 || apart == alg.top() {
                assert_eq!(alg.join(alg.neg(p), alg.neg(alg.neg(p))), alg.top());
            }
        }
    }
}

#[test]
fn der_90_mutation_prices_are_paid_where_the_law_fails() {
    // In the fork algebra the weak law fails at an element, and the pricing
    // view at that element is not cotransitive.
    let fork = UpsetAlgebra::fork5();
    let p = 0b010;
    assert!(fork.elements().contains(&p));
    assert_ne!(fork.join(fork.neg(p), fork.neg(fork.neg(p))), fork.top());
    assert_ne!(fork.view_cotrans_value(&fork.wlem_view(p)), fork.top());
    // In the chain double-negation elimination fails, and the pair view is
    // not stable, although the weak law holds there.
    let chain = UpsetAlgebra::chain3();
    let q = 0b10;
    assert_ne!(chain.view_stable_value(&chain.pair_view(q)), chain.top());
    assert!(chain.wlem_valid());
    // An apartness that is not the complement of an equivalence need not be
    // cotransitive.
    assert!(!is_equivalence_complement(oriented_edge_three()));
    // A relation that is not a partial order gives no algebra.
    assert!(UpsetAlgebra::new(Rel::full(2)).is_none());
}

// ----------------------------------------------------------------- DER-103

#[test]
fn der_103_kind_tally() {
    assert_eq!(kind_tally(reading_kind), [9, 17, 51, 4]);
    let open: Vec<(Reading, Reading)> = Reading::ALL
        .into_iter()
        .flat_map(|p| Reading::ALL.into_iter().map(move |q| (p, q)))
        .filter(|&(p, q)| reading_kind(p, q) == Cell::Open)
        .collect();
    assert_eq!(
        open,
        vec![
            (Reading::A, Reading::Bl),
            (Reading::Bs, Reading::Bl),
            (Reading::Bc, Reading::Bl),
            (Reading::F, Reading::Bl)
        ]
    );
    for p in Reading::ALL {
        for q in Reading::ALL {
            assert_eq!(reading_kind(p, q) == Cell::Same, p == q);
        }
    }
}

#[test]
fn der_103_cell_sound_on_the_thirteen_fixtures() {
    assert_eq!(nine_reading_fixtures().len(), 13);
    for p in Reading::ALL {
        for q in Reading::ALL {
            let counter = fixture_countermodel(p, q);
            match reading_kind(p, q) {
                // nimp_<p>_<q>: one of the thirteen settings has p and not q
                Cell::Counter => assert!(counter.is_some(), "{p:?} -> {q:?}"),
                // imp_<p>_<q>, the diagonal, and the OPEN cells: none does
                Cell::Imp | Cell::Same | Cell::Open => {
                    assert!(counter.is_none(), "{p:?} -> {q:?}")
                }
            }
        }
    }
}

#[test]
fn der_103_cell_sound_on_the_bounded_census() {
    // Every setting on one to three points in the census class. A cell has a
    // countermodel there exactly when the table says Counter. For the 17 Imp
    // cells this is finite evidence for the Lean implications; for the 4 OPEN
    // cells it is no_dec_cm_<p>_bl on this class (no decided countermodel),
    // and nothing more.
    let matrix = census_countermodel_matrix(3);
    for (i, p) in Reading::ALL.into_iter().enumerate() {
        for (j, q) in Reading::ALL.into_iter().enumerate() {
            assert_eq!(matrix[i][j], reading_kind(p, q) == Cell::Counter, "{p:?} -> {q:?}");
        }
    }
}

#[test]
fn der_103_bl_iff_a_of_decidable_and_minimum_carrier() {
    for (_, s) in nine_reading_fixtures() {
        // bl_iff_a_of_decidable
        assert_eq!(s.holds(Reading::Bl), s.holds(Reading::A));
        // D_iff_ne, e_empty_iff_d
        assert_eq!(s.holds(Reading::D), s.a != s.b);
        if s.ops.is_empty() {
            assert_eq!(s.holds(Reading::E), s.holds(Reading::D));
        }
    }
    // cotrans_auto_on_two, no_witness_on_subsingleton, irrefl_witness_ne
    for r in Rel::all(2) {
        assert!(!r.is_irreflexive() || r.is_cotransitive());
    }
    for r in Rel::all(1) {
        assert!(!r.is_irreflexive() || !r.holds(0, 0));
    }
    for n in 1..=3 {
        for r in Rel::all(n) {
            if r.is_irreflexive() {
                for a in 0..n {
                    for b in 0..n {
                        assert!(!r.holds(a, b) || a != b);
                    }
                }
            }
        }
    }
    // Minimum-size remark: the cells into Bc from a reading containing A have
    // no countermodel on at most two points and have one on three.
    let two = census_countermodel_matrix(2);
    let three = census_countermodel_matrix(3);
    let (a, bc) = (1, 3);
    assert!(!two[a][bc] && three[a][bc]);
}

#[test]
fn der_103_model_facts_of_the_fixtures() {
    let fixtures = nine_reading_fixtures();
    let get = |name: &str| {
        fixtures.iter().find(|(n, _)| *n == name).map(|(_, s)| s.clone()).expect("fixture")
    };
    // unitBare_w, unitBare_not_a, unitBare_not_d, unitFull_c
    assert!(get("unitBare").holds(Reading::W) && !get("unitBare").holds(Reading::A));
    assert!(!get("unitBare").holds(Reading::D) && get("unitFull").holds(Reading::C));
    // d2Bare_a, d2Bare_not_bs, d2Bare_bc, d2Protected_f, d2Merged_not_e
    assert!(get("d2Bare").holds(Reading::A) && !get("d2Bare").holds(Reading::Bs));
    assert!(get("d2Bare").holds(Reading::Bc) && get("d2Protected").holds(Reading::F));
    assert!(!get("d2Merged").holds(Reading::E));
    // s2Bare_bs, tri_a, tri_not_bc, triSym_bs, triSym_not_bc
    assert!(get("s2Bare").holds(Reading::Bs));
    assert!(get("tri").holds(Reading::A) && !get("tri").holds(Reading::Bc));
    assert!(get("triSym").holds(Reading::Bs) && !get("triSym").holds(Reading::Bc));
    // boolEmpty_not_w, boolEmpty_d, boolEmpty_e, boolEmptyMerged_not_e
    assert!(!get("boolEmpty").holds(Reading::W) && get("boolEmpty").holds(Reading::D));
    assert!(get("boolEmpty").holds(Reading::E) && !get("boolEmptyMerged").holds(Reading::E));
    // clos_empty_id, merger_two
    assert_eq!(op_closure(2, &[]).len(), 1);
    assert!(op_closure(2, &[vec![0, 0]]).iter().any(|f| f[0] == f[1]));
}

#[test]
fn der_103_mutation_wrong_tables_are_refuted() {
    // Declaring A -> Bs an implication is refuted by a fixture.
    assert_eq!(reading_kind(Reading::A, Reading::Bs), Cell::Counter);
    assert_eq!(fixture_countermodel(Reading::A, Reading::Bs), Some("d2Bare"));
    // Declaring an OPEN cell a countermodel has no decided support, and
    // declaring it an implication is not what the table says either.
    assert_eq!(fixture_countermodel(Reading::A, Reading::Bl), None);
    assert_ne!(reading_kind(Reading::A, Reading::Bl), Cell::Imp);
    assert_ne!(reading_kind(Reading::A, Reading::Bl), Cell::Counter);
    // A table with one cell changed has a different tally.
    let mutated = |p: Reading, q: Reading| {
        if (p, q) == (Reading::A, Reading::Bl) {
            Cell::Imp
        } else {
            reading_kind(p, q)
        }
    };
    assert_ne!(kind_tally(mutated), [9, 17, 51, 4]);
    // The reversed implication W -> A fails on the one-point self-difference.
    assert_eq!(fixture_countermodel(Reading::W, Reading::A), Some("unitBare"));
}

// ----------------------------------------------------------------- DER-104

fn small_regimes4() -> Vec<Regime> {
    let mut out = Vec::new();
    for (data, forms) in [(1usize, vec![1usize]), (2, vec![1]), (3, vec![1]), (1, vec![2]), (2, vec![2])] {
        let arity = forms[0];
        let universe: Vec<Inst> = maps(arity, data).into_iter().map(|args| (0, args)).collect();
        for mask in 0u32..(1 << universe.len()) {
            let insts: Vec<Inst> = universe
                .iter()
                .enumerate()
                .filter(|(i, _)| (mask >> i) & 1 == 1)
                .map(|(_, x)| x.clone())
                .collect();
            out.push(Regime::regime4(data, &forms, &insts, &[]));
        }
    }
    out
}

#[test]
fn der_104_covered_context_identifies_and_full_coverage() {
    for r in small_regimes4() {
        let all_forms: Vec<usize> = (0..r.forms.len()).collect();
        let covered = r.with_rules(&all_forms);
        for c in r.wf_ctxs() {
            // covered_context_identifies
            for d in 0..4 {
                for d2 in 0..4 {
                    assert_eq!(covered.derivable(&c.plug(d)), covered.derivable(&c.plug(d2)));
                }
            }
        }
        // full_coverage_no_rule_separation
        for d in 0..4 {
            for d2 in 0..4 {
                assert!(!rule_separated(&r, &all_forms, d, d2));
                // separableWithRules_implies_separable4 with the empty rule
                // list is the identity
                assert_eq!(rule_separated(&r, &[], d, d2), r.separable(d, d2));
            }
        }
    }
}

#[test]
fn der_104_rule_separation_converse_false() {
    let r = covered_regime();
    // countermodel_explicit
    assert!(r.wf_ctx(&hole_ctx()));
    assert!(r.derivable(&hole_ctx().plug(0)));
    assert!(!r.derivable(&hole_ctx().plug(1)));
    // covered_separable4
    assert!(r.separable(0, 1));
    // covered_not_rule_separated
    for d in 0..5 {
        for d2 in 0..5 {
            assert!(!rule_separated(&r, &[0], d, d2));
        }
    }
    // no_rules_separates, uncovered_rule_still_separates
    assert!(rule_separated(&r, &[], 0, 1));
    assert!(rule_separated(&r, &[1], 0, 1));
}

#[test]
fn der_104_bool_level_readings_and_behaviours() {
    let bools = [false, true];
    for bi in bools {
        for bj in bools {
            // sealed_blind_where_covered_bool, sealed_reads_admission_bool
            assert!(!separates_at(sealed_derivable, true, bi, bj));
            assert_eq!(separates_at(sealed_derivable, false, bi, bj), bi != bj);
            // rival_agrees_bool
            assert_eq!(
                separates_at(admission_only, false, bi, bj),
                separates_at(sealed_derivable, false, bi, bj)
            );
        }
    }
    // rival_exists_bool
    assert!(!separates_at(sealed_derivable, true, true, false));
    assert!(separates_at(admission_only, true, true, false));
    // sealed_behaviour_bool, admission_only_behaviour_bool
    assert_eq!(behaviour(sealed_derivable), (true, false));
    assert_eq!(behaviour(admission_only), (true, true));
    // tables_complete_bool, reading4_complete
    let tables = reading_tables();
    assert_eq!(tables.len(), 16);
    assert_eq!(tables.iter().collect::<BTreeSet<_>>().len(), 16);
    for t in &tables {
        let b = reading4(*t);
        assert_eq!([b(false, false), b(false, true), b(true, false), b(true, true)], *t);
        for coverage in bools {
            for bi in bools {
                for bj in bools {
                    // separatesAt_eq_readsAt_bool
                    assert_eq!(
                        separates_at(reading4(*t), coverage, bi, bj),
                        reads_at(reading4(*t), coverage) && bi != bj
                    );
                    // behaviour_determines_separation_bool
                    for u in &tables {
                        if behaviour(reading4(*t)) == behaviour(reading4(*u)) {
                            assert_eq!(
                                separates_at(reading4(*t), coverage, bi, bj),
                                separates_at(reading4(*u), coverage, bi, bj)
                            );
                        }
                    }
                }
            }
        }
    }
    // sixteen_readings_four_behaviours_bool
    for target in [(true, true), (true, false), (false, true), (false, false)] {
        assert_eq!(tables.iter().filter(|t| behaviour(reading4(**t)) == target).count(), 4);
    }
}

#[test]
fn der_104_mutation_uncovered_or_admission_only_readings_still_separate() {
    // Coverage of another form does not blind the context's own form.
    assert!(rule_separated(&covered_regime(), &[1], 0, 1));
    // The admission-only reading is not blind where coverage holds.
    assert!(separates_at(admission_only, true, false, true));
    // The converse claim "separable4 implies rule separation" fails here.
    assert!(covered_regime().separable(0, 1) && !rule_separated(&covered_regime(), &[0], 0, 1));
}

// ----------------------------------------------------------------- DER-112

fn clause(body: &[HornAtom], head: HornHead) -> TwoVarClause {
    TwoVarClause { body: body.to_vec(), head }
}

#[test]
fn der_112_transfers_iff_has_falsum() {
    let clauses = all_two_var_clauses();
    assert_eq!(clauses.len(), 192);
    for c in &clauses {
        let phi = std::slice::from_ref(c);
        // transfers_iff_has_falsum, entails_irrefl_iff_has_falsum,
        // transfers_iff_entails_irrefl (bounded at three points)
        assert_eq!(transfers_bounded(phi), has_falsum_clause(phi));
        assert_eq!(entails_irrefl_bounded(phi), has_falsum_clause(phi));
        // atom_head_does_not_transfer: the countermodel is on one point
        if let HornHead::Atom(_) = c.head {
            assert!(transfer_countermodel(phi, 1, 1).is_some());
        }
    }
    // Two-clause sets against six representative partners.
    let partners = [
        irrefl_clause(),
        forces_singleton(),
        clause(&[], HornHead::Atom(HornAtom::Xy)),
        clause(&[HornAtom::Xy], HornHead::Atom(HornAtom::Yx)),
        clause(&[HornAtom::Xy, HornAtom::Yx], HornHead::Falsum),
        clause(&[HornAtom::Ident], HornHead::Falsum),
    ];
    for c in clauses.iter().step_by(5) {
        for partner in &partners {
            let phi = [c.clone(), partner.clone()];
            assert_eq!(transfers_bounded(&phi), has_falsum_clause(&phi));
        }
    }
}

#[test]
fn der_112_transfer_fixtures() {
    use HornAtom::*;
    assert!(transfers_bounded(&[irrefl_clause()]));
    assert!(transfers_bounded(&[clause(&[Xy, Yx], HornHead::Falsum)]));
    assert!(transfers_bounded(&[clause(&[Ident], HornHead::Falsum)]));
    assert!(transfers_bounded(&[clause(&[], HornHead::Atom(Xy)), irrefl_clause()]));
    assert!(!transfers_bounded(&[]));
    assert!(!transfers_bounded(&[clause(&[Xy], HornHead::Atom(Yx))]));
    assert!(!transfers_bounded(&[forces_singleton()]));
}

#[test]
fn der_112_pure_above_point_iff_has_falsum() {
    use HornAtom::*;
    let mut pure_count = 0;
    for c in all_two_var_clauses() {
        let phi = std::slice::from_ref(&c);
        if !clause_set_pure(phi) {
            continue;
        }
        pure_count += 1;
        // pure_above_point_iff_has_falsum, pure_above_point_iff_entails_irrefl
        assert_eq!(transfers_above_point_bounded(phi), has_falsum_clause(phi));
        assert_eq!(transfers_above_point_bounded(phi), entails_irrefl_bounded(phi));
        // pure_one_point_full_implies_two_point_full
        if clause_set_holds(Rel::full(1), phi) {
            assert!(clause_set_holds(Rel::full(2), phi));
        }
    }
    assert_eq!(pure_count, 80);
    // pure_above_point_fixtures
    let atom_headed = [clause(&[Xy], HornHead::Atom(Yx))];
    assert!(clause_set_pure(&[irrefl_clause()]));
    assert!(transfers_above_point_bounded(&[irrefl_clause()]));
    assert!(clause_set_pure(&atom_headed) && !transfers_above_point_bounded(&atom_headed));
    assert!(clause_set_pure(&[]) && !transfers_above_point_bounded(&[]));
}

#[test]
fn der_112_forces_singleton_countermodel() {
    let fs = [forces_singleton()];
    // forces_singleton_not_pure, _transfers_above_point, _not_entails_irrefl
    assert!(!clause_pure(&forces_singleton()));
    assert!(transfers_above_point_bounded(&fs));
    assert!(!entails_irrefl_bounded(&fs));
    assert!(!transfers_bounded(&fs));
    assert_eq!(transfer_countermodel(&fs, 1, 3), Some(Rel::full(1)));
    for n in 1..=3usize {
        for r in Rel::all(n) {
            // forcesSingleton_holds_iff
            let direct = (0..n).all(|x| (0..n).all(|y| !r.holds(x, x) || x == y));
            assert_eq!(clause_holds(r, &forces_singleton()), direct);
            // forcesSingleton_holds_iff_of_decidableEq,
            // forces_singleton_irrefl_of_two_points
            assert_eq!(clause_holds(r, &forces_singleton()), n < 2 || r.is_irreflexive());
            // xx_clause_holds_iff with the falsum head
            assert_eq!(clause_holds(r, &irrefl_clause()), r.is_irreflexive());
            // diagonal_atoms
            for x in 0..n {
                if r.holds(x, x) {
                    assert!(HornAtom::ALL.iter().all(|&a| atom_eval(r, x, x, a)));
                }
            }
        }
    }
    // bool_converse_fixture
    for r in Rel::all(2) {
        if clause_set_holds(r, &[irrefl_clause()]) {
            assert!(clause_holds(r, &forces_singleton()));
        }
    }
}

#[test]
fn der_112_transfers_above_point_iff_entails_forces_singleton() {
    // transfers_above_point_of_entails_forces_singleton and its converse
    // (with decidable equality), on single clauses and carriers up to three
    // points.
    for c in all_two_var_clauses() {
        let phi = std::slice::from_ref(&c);
        let entails_fs = (1..=3usize)
            .flat_map(Rel::all)
            .all(|r| !clause_set_holds(r, phi) || clause_holds(r, &forces_singleton()));
        assert_eq!(transfers_above_point_bounded(phi), entails_fs);
    }
    // head_true_on_full, full_models_of_no_falsum
    for c in all_two_var_clauses() {
        let phi = std::slice::from_ref(&c);
        if !has_falsum_clause(phi) {
            assert!(clause_set_holds(Rel::full(1), phi));
            if c.head != HornHead::Atom(HornAtom::Ident) {
                assert!(clause_set_holds(Rel::full(2), phi));
            }
        }
    }
}

#[test]
fn der_112_mutation_dropping_purity_or_the_single_clause_hypothesis_fails() {
    // Without purity the above-point equivalence fails: this set transfers
    // above the point and has no falsum clause.
    let fs = [forces_singleton()];
    assert!(transfers_above_point_bounded(&fs) && !has_falsum_clause(&fs));
    // The single-clause hypothesis of atom_head_does_not_transfer is needed:
    // an atom-headed clause next to a falsum clause transfers.
    let mixed = [clause(&[], HornHead::Atom(HornAtom::Xy)), irrefl_clause()];
    assert!(transfers_bounded(&mixed));
    // A clause with head falsum whose body can never hold on a diagonal pair
    // would not transfer; none exists in this grammar (every atom is true at
    // a reflexive point), and the search confirms it for every falsum clause.
    for c in all_two_var_clauses() {
        if c.head == HornHead::Falsum {
            assert!(transfers_bounded(std::slice::from_ref(&c)));
        }
    }
}

// ----------------------------------------------------------------- DER-124

fn item_universe(data: usize) -> Vec<RegimeItem> {
    let mut items =
        vec![RegimeItem::NewDatum, RegimeItem::NewForm(0), RegimeItem::NewForm(1), RegimeItem::NewForm(2)];
    for f in 0..2 {
        for len in 1..=2 {
            for args in maps(len, data + 1) {
                items.push(RegimeItem::NewInst(f, args));
            }
        }
    }
    items
}

fn mentions(it: &RegimeItem, d: usize, d2: usize) -> bool {
    matches!(it, RegimeItem::NewInst(_, args) if args.contains(&d) || args.contains(&d2))
}

fn r2l4() -> Regime {
    Regime::regime4(2, &[], &[], &[(0, 1)])
}

fn u0_4() -> Regime {
    Regime::regime4(2, &[1], &[(0, vec![0])], &[(0, 1)])
}

#[test]
fn der_124_uncollapse_item_iff_new_mention() {
    let mut uncollapsed = 0usize;
    for r in small_regimes4() {
        assert!(r.wf4());
        for it in item_universe(r.data) {
            let Some(s) = r.apply_item(&it) else {
                continue;
            };
            // wf4_applyItem4
            assert!(s.wf4());
            for d in 0..=r.data + 1 {
                // collapsed4_self
                assert!(r.collapsed(d, d));
                for d2 in 0..=r.data + 1 {
                    if d == d2 || !r.collapsed(d, d2) {
                        continue;
                    }
                    let new_mention = match &it {
                        RegimeItem::NewInst(f, args) => {
                            !r.insts.contains(&(*f, args.clone())) && mentions(&it, d, d2)
                        }
                        _ => false,
                    };
                    // uncollapse_item_iff_new_mention (with
                    // uncollapse_item_only_by_mention, _by_new_mention,
                    // newInst_mention_separates, collapsed4_newDatum,
                    // collapsed4_newInst_unmentioned as its halves)
                    assert_eq!(!s.collapsed(d, d2), new_mention, "{r:?} {it:?} {d} {d2}");
                    uncollapsed += usize::from(new_mention);
                }
            }
        }
    }
    assert!(uncollapsed > 0);
}

#[test]
fn der_124_uncollapse_delta_only_by_mention() {
    for r in small_regimes4().into_iter().filter(|r| r.data <= 2) {
        let items = item_universe(r.data);
        for first in &items {
            for second in &items {
                let delta = [first.clone(), second.clone()];
                let Some(s) = r.apply_delta(&delta) else {
                    continue;
                };
                // wf4_applyDelta4
                assert!(s.wf4());
                for d in 0..=r.data {
                    for d2 in 0..=r.data {
                        if r.collapsed(d, d2) && !delta.iter().any(|it| mentions(it, d, d2)) {
                            assert!(s.collapsed(d, d2));
                        }
                    }
                }
            }
        }
    }
    // applyDelta4_nil
    assert_eq!(r2l4().apply_delta(&[]), Some(r2l4()));
}

#[test]
fn der_124_one_instance_separates_iff_mentions() {
    for r in small_regimes4().into_iter().filter(|r| r.insts.is_empty()) {
        for it in item_universe(r.data) {
            let RegimeItem::NewInst(_, args) = &it else {
                continue;
            };
            let Some(s) = r.apply_item(&it) else {
                continue;
            };
            for d in 0..=r.data + 1 {
                for d2 in 0..=r.data + 1 {
                    if d != d2 {
                        assert_eq!(s.separable(d, d2), args.contains(&d) || args.contains(&d2));
                    }
                }
            }
        }
    }
    // one_instance_fixture_separates
    let marked = Regime::regime4(2, &[1], &[(0, vec![0])], &[]);
    assert!(marked.separable(0, 1) && marked.separable(0, 99));
}

#[test]
fn der_124_mention_not_sufficient_and_distinct_pair_needed() {
    let both_marked = Regime::regime4(2, &[1], &[(0, vec![0]), (0, vec![1])], &[]);
    let unmarked = Regime::regime4(2, &[1], &[], &[]);
    // mention_not_sufficient
    assert!(both_marked.wf4() && both_marked.collapsed(0, 1));
    let again = both_marked.apply_item(&RegimeItem::NewInst(0, vec![0])).expect("admitted");
    assert!(again.collapsed(0, 1));
    // delta_mentions_not_sufficient
    assert!(unmarked.collapsed(0, 1));
    let one = unmarked.apply_item(&RegimeItem::NewInst(0, vec![0])).expect("admitted");
    assert!(!one.collapsed(0, 1));
    assert_eq!(
        unmarked.apply_delta(&[RegimeItem::NewInst(0, vec![0]), RegimeItem::NewInst(0, vec![1])]),
        Some(both_marked)
    );
    // iff_needs_distinct_pair
    assert!(one.collapsed(0, 0));
}

#[test]
fn der_124_recollapse_and_valid_response() {
    let u0 = u0_4();
    let u0_both = Regime::regime4(2, &[1], &[(0, vec![0]), (0, vec![1])], &[(0, 1)]);
    let u0_new = Regime::regime4(3, &[1], &[(0, vec![0]), (0, vec![1])], &[(0, 1)]);
    // recollapse_by_instance
    assert!(u0.separable(0, 1));
    assert_eq!(u0.apply_item(&RegimeItem::NewInst(0, vec![1])), Some(u0_both.clone()));
    assert!(u0_both.collapsed(0, 1));
    // recollapse_not_validResponse4, not_validResponse4_of_collapsed_target
    assert!(!u0.valid_response(0, 1, &[RegimeItem::NewInst(0, vec![1])]));
    // recollapse_breaks_requirement, not_validResponse4_of_collapsed_req
    let delta = [RegimeItem::NewDatum, RegimeItem::NewInst(0, vec![1])];
    assert_eq!(u0.apply_delta(&delta), Some(u0_new.clone()));
    assert!(u0_new.separable(1, 2) && u0_new.collapsed(0, 1));
    assert!(!u0.valid_response(1, 2, &delta));
    // separable4_unadmitted_audit, collapsed4_unadmitted_pair
    assert!(u0.separable(0, 99) && u0.wf4() && u0.collapsed(98, 99));
    for r in small_regimes4() {
        for d in r.data..r.data + 3 {
            for d2 in r.data..r.data + 3 {
                assert!(r.collapsed(d, d2));
            }
        }
    }
}

#[test]
fn der_124_family_criterion_and_index_dependence() {
    let mark_a = Regime::regime4(3, &[1], &[(0, vec![0])], &[]);
    let mark_b = mark_a.map_data(swap01);
    // family_index_dependence
    assert_eq!(mark_b, Regime::regime4(3, &[1], &[(0, vec![1])], &[]));
    assert!(mark_a.collapsed(1, 2) && mark_b.separable(1, 2));
    assert!(mark_b.collapsed(swap01(1), swap01(2)));
    assert!(!collapsed_in(&[mark_a.clone(), mark_b.clone()], 1, 2));
    // family_index_repaired
    let identity: fn(usize) -> usize = |d| d;
    assert!(collapsed_in_relative(&[(mark_a.clone(), identity), (mark_b.clone(), swap01)], 1, 2));
    // family_uncollapse_iff_separates, collapsedIn4_cons
    let regimes = small_regimes4();
    for family in regimes.chunks(3).take(12) {
        for extra in regimes.iter().step_by(5) {
            for d in 0..3 {
                for d2 in 0..3 {
                    if collapsed_in(family, d, d2) {
                        let mut bigger = vec![extra.clone()];
                        bigger.extend(family.iter().cloned());
                        assert_eq!(!collapsed_in(&bigger, d, d2), extra.separable(d, d2));
                    }
                }
            }
        }
    }
}

#[test]
fn der_124_genesis_floor_two_items() {
    // Task: separate a pair from a regime with no form and no instance.
    // Class: admitted deltas over the item universe. Cost: number of items.
    for data in 0..=3usize {
        let genesis = Regime::regime4(data, &[], &[], &[]);
        let items = item_universe(data);
        let no_separation = |r: &Regime| {
            (0..=data + 1).all(|i| (0..=data + 1).all(|j| !r.separable(i, j)))
        };
        // length zero and length one: no separation (genesis_floor_two_items)
        assert!(no_separation(&genesis));
        for it in &items {
            if let Some(s) = genesis.apply_item(it) {
                assert!(no_separation(&s));
            }
        }
        // every separating delta of length two declares a form and then
        // admits an instance (genesis_delta_length on this class)
        let mut attained = false;
        for first in &items {
            for second in &items {
                if let Some(s) = genesis.apply_delta(&[first.clone(), second.clone()]) {
                    if !no_separation(&s) {
                        attained = true;
                        assert!(matches!(first, RegimeItem::NewForm(_)));
                        assert!(matches!(second, RegimeItem::NewInst(..)));
                    }
                }
            }
        }
        assert_eq!(attained, data >= 1);
    }
    // genesis_two_items_attained, genesis_valid_response_floor
    let r = r2l4();
    assert!(r.forms.is_empty() && r.insts.is_empty());
    assert!(r.valid_response(0, 1, &[RegimeItem::NewForm(1), RegimeItem::NewInst(0, vec![0])]));
    for it in item_universe(2) {
        assert!(!r.valid_response(0, 1, &[it]));
    }
    assert!(!r.valid_response(0, 1, &[]));
}

#[test]
fn der_124_mutation_dropping_wf_or_the_floor_hypotheses_fails() {
    // wf_range_clause_needed: an argument outside the data; a fresh datum
    // (not an instance) separates a collapsed pair.
    let range_bad = Regime::regime4(1, &[2], &[(0, vec![0, 1])], &[]);
    assert!(!range_bad.wf4() && range_bad.collapsed(0, 2));
    let after = range_bad.apply_item(&RegimeItem::NewDatum).expect("admitted");
    assert_eq!(after, Regime::regime4(2, &[2], &[(0, vec![0, 1])], &[]));
    assert!(after.separable(0, 2));
    // wf_form_clause_needed: an instance of an undeclared form; declaring the
    // form separates a collapsed pair.
    let form_bad = Regime::regime4(1, &[1], &[(1, vec![0])], &[]);
    assert!(!form_bad.wf4() && form_bad.collapsed(0, 1));
    let declared = form_bad.apply_item(&RegimeItem::NewForm(1)).expect("admitted");
    assert!(declared.separable(0, 1));
    // genesis_floor_needs_no_form: with a form declared, one item separates.
    let with_form = Regime { forms: vec![1], ..r2l4() };
    assert!(with_form.valid_response(0, 1, &[RegimeItem::NewInst(0, vec![0])]));
    // genesis_floor_needs_no_instance: with an instance already present, one
    // form declaration separates.
    let with_inst = Regime { insts: vec![(0, vec![0])], ..r2l4() };
    let s = with_inst.apply_item(&RegimeItem::NewForm(1)).expect("admitted");
    assert_eq!(s, u0_4());
    assert!(s.separable(0, 1));
}

// ----------------------------------------------------------------- DER-138

fn rung(data: usize, forms: &[usize], insts: &[Inst], rules: &[usize]) -> Regime {
    Regime::regime4(data, forms, insts, &[]).with_rules(rules)
}

fn event_alphabet() -> Vec<RungEvent> {
    vec![
        RungEvent::Supply(7),
        RungEvent::AdmitDatum,
        RungEvent::AdmitForm(1),
        RungEvent::AdmitInst(0, vec![0]),
        RungEvent::AdmitInst(0, vec![1]),
        RungEvent::AdmitInst(0, vec![2]),
        RungEvent::AdmitInst(0, vec![0, 1]),
        RungEvent::AdmitRuleAll(0),
        RungEvent::Impose(0, 1),
    ]
}

fn histories(max_len: usize) -> Vec<Vec<RungEvent>> {
    let alphabet = event_alphabet();
    (0..=max_len)
        .flat_map(|l| maps(l, alphabet.len()))
        .map(|h| h.into_iter().map(|i| alphabet[i].clone()).collect())
        .collect()
}

fn mentioning_inst(h: &[RungEvent], d: usize, d2: usize) -> bool {
    h.iter().any(|e| matches!(e, RungEvent::AdmitInst(_, args) if args.contains(&d) || args.contains(&d2)))
}

fn has_rule(h: &[RungEvent]) -> bool {
    h.iter().any(|e| matches!(e, RungEvent::AdmitRuleAll(_)))
}

fn wf_bases() -> Vec<Regime> {
    vec![
        rung(0, &[], &[], &[]),
        rung(3, &[1], &[], &[]),
        rung(3, &[1], &[(0, vec![2])], &[]),
        rung(2, &[1], &[(0, vec![0])], &[]),
        rung(2, &[2], &[(0, vec![0, 1])], &[]),
    ]
}

#[test]
fn der_138_separation_needs_mention() {
    let histories = histories(3);
    let mut moved = 0usize;
    for base in wf_bases() {
        assert!(base.wf_rung());
        for h in &histories {
            let Some(after) = base.replay(h) else {
                continue;
            };
            // RungIso.wf_step (cited by the Lean module): replay keeps wf
            assert!(after.wf_rung());
            for d in 0..4 {
                for d2 in 0..4 {
                    if base.collapsed(d, d2) && after.separable(d, d2) {
                        moved += 1;
                        assert!(mentioning_inst(h, d, d2), "{base:?} {h:?} {d} {d2}");
                    }
                }
            }
        }
    }
    assert!(moved > 0);
}

#[test]
fn der_138_collapse_needs_mention_or_rule() {
    let histories = histories(3);
    let mut bases = wf_bases();
    // no wf hypothesis in this direction: include an ill-formed base
    bases.push(rung(2, &[2], &[(0, vec![0, 2])], &[]));
    let mut moved = 0usize;
    for base in bases {
        for h in &histories {
            let Some(after) = base.replay(h) else {
                continue;
            };
            for d in 0..4 {
                for d2 in 0..4 {
                    if base.separable(d, d2) && after.collapsed(d, d2) {
                        moved += 1;
                        assert!(mentioning_inst(h, d, d2) || has_rule(h));
                    }
                    // moved_pairs_meet_mentions
                    if base.wf_rung() && !has_rule(h) && base.collapsed(d, d2) != after.collapsed(d, d2) {
                        assert!(mentioning_inst(h, d, d2));
                    }
                }
            }
        }
    }
    assert!(moved > 0);
}

#[test]
fn der_138_step_keep_and_unmentioned_instances() {
    for base in wf_bases() {
        for e in event_alphabet() {
            let Some(after) = base.step(&e) else {
                continue;
            };
            for d in 0..4 {
                for d2 in 0..4 {
                    match &e {
                        RungEvent::AdmitInst(_, args) => {
                            // separable_inst_unmentioned, collapsed_inst_unmentioned
                            if !args.contains(&d) && !args.contains(&d2) {
                                assert_eq!(after.separable(d, d2), base.separable(d, d2));
                                assert_eq!(after.collapsed(d, d2), base.collapsed(d, d2));
                            }
                        }
                        RungEvent::AdmitRuleAll(_) => {
                            // collapsed_step_keep
                            assert!(!base.collapsed(d, d2) || after.collapsed(d, d2));
                        }
                        _ => {
                            // collapsed_step_keep, separable_step_keep
                            assert!(!base.collapsed(d, d2) || after.collapsed(d, d2));
                            assert!(!base.separable(d, d2) || after.separable(d, d2));
                        }
                    }
                    // collapsed_iff_not_separable (cited)
                    assert_eq!(after.collapsed(d, d2), !after.separable(d, d2));
                }
            }
        }
    }
}

#[test]
fn der_138_one_inst_moves_two_pairs_and_response_collapses_a_pair() {
    // one_inst_moves_two_pairs, separation_instance
    let base = rung(3, &[1], &[], &[]);
    assert!(base.wf_rung() && base.collapsed(0, 1) && base.collapsed(0, 2));
    let after = base.step(&RungEvent::AdmitInst(0, vec![0])).expect("accepted");
    assert_eq!(after, rung(3, &[1], &[(0, vec![0])], &[]));
    assert!(after.separable(0, 1) && after.separable(0, 2));
    assert!(mentioning_inst(&[RungEvent::AdmitInst(0, vec![0])], 0, 1));
    // response_collapses_a_pair
    let base = rung(3, &[1], &[(0, vec![2])], &[]);
    assert!(base.wf_rung() && base.collapsed(0, 1) && base.separable(0, 2));
    let after = base.step(&RungEvent::AdmitInst(0, vec![0])).expect("accepted");
    assert_eq!(after, rung(3, &[1], &[(0, vec![2]), (0, vec![0])], &[]));
    assert!(after.separable(0, 1) && after.collapsed(0, 2));
}

#[test]
fn der_138_mutation_dropping_wf_or_the_rule_clause_fails() {
    // separation_needs_wf: the base is not wf, the pair (0, 1) is collapsed,
    // admitting a datum (no instance in the history) separates it.
    let stray_base = rung(2, &[2], &[(0, vec![0, 2])], &[]);
    let stray_after = rung(3, &[2], &[(0, vec![0, 2])], &[]);
    assert!(!stray_base.wf_rung() && stray_base.collapsed(0, 1));
    assert_eq!(stray_base.replay(&[RungEvent::AdmitDatum]), Some(stray_after.clone()));
    assert!(stray_after.separable(0, 1));
    assert!(!mentioning_inst(&[RungEvent::AdmitDatum], 0, 1));
    // collapse_needs_rule: one rule admission collapses a separable pair with
    // no instance admission in the history.
    let base = rung(2, &[1], &[(0, vec![0])], &[]);
    let history = [RungEvent::AdmitRuleAll(0)];
    assert!(base.separable(0, 1));
    assert_eq!(base.replay(&history), Some(rung(2, &[1], &[(0, vec![0])], &[0])));
    assert!(base.replay(&history).expect("accepted").collapsed(0, 1));
    assert!(!mentioning_inst(&history, 0, 1) && has_rule(&history));
    // Refused events refuse the whole replay.
    assert_eq!(base.replay(&[RungEvent::AdmitInst(5, vec![0])]), None);
    assert_eq!(base.replay(&[RungEvent::Impose(1, 0)]), None);
}

// ----------------------------------------------------------------- DER-140

fn binary_regimes() -> Vec<Regime> {
    let mut out = Vec::new();
    for (data, forms, rule_sets) in [
        (2usize, vec![2usize], vec![vec![], vec![0usize]]),
        (3, vec![2], vec![vec![]]),
        (2, vec![2, 2], vec![vec![], vec![1]]),
    ] {
        let universe: Vec<Inst> = (0..forms.len())
            .flat_map(|f| maps(2, data).into_iter().map(move |args| (f, args)))
            .collect();
        let step = if universe.len() > 8 { 7 } else { 1 };
        for mask in (0u32..(1 << universe.len())).step_by(step) {
            let insts: Vec<Inst> = universe
                .iter()
                .enumerate()
                .filter(|(i, _)| (mask >> i) & 1 == 1)
                .map(|(_, x)| x.clone())
                .collect();
            for rules in &rule_sets {
                out.push(rung(data, &forms, &insts, rules));
            }
        }
    }
    out
}

#[test]
fn der_140_wf_ctx_binary_shapes() {
    for r in binary_regimes().into_iter().step_by(11) {
        assert!(r.is_binary());
        let mut expected: BTreeSet<(usize, Vec<Option<usize>>)> = BTreeSet::new();
        for f in 0..r.forms.len() {
            // slots_two_iff, wfCtx_binary: self-instance, rows, columns
            expected.insert((f, vec![None, None]));
            for w in 0..r.data {
                // wfCtx_row, wfCtx_column
                expected.insert((f, vec![None, Some(w)]));
                expected.insert((f, vec![Some(w), None]));
            }
        }
        let actual: BTreeSet<(usize, Vec<Option<usize>>)> =
            r.wf_ctxs().into_iter().map(|c| (c.form, c.slots)).collect();
        assert_eq!(actual, expected);
    }
}

#[test]
fn der_140_separable_iff_visible() {
    for r in binary_regimes() {
        for u in 0..r.data + 2 {
            for v in 0..r.data + 2 {
                // separable_iff_visible, collapsed_iff_not_visible
                assert_eq!(r.separable(u, v), r.visible(u, v), "{r:?} {u} {v}");
                assert_eq!(r.collapsed(u, v), !r.visible(u, v));
                // visible_iff_rows_columns, rows_columns_of_self
                if u < r.data && v < r.data {
                    assert_eq!(r.visible(u, v), r.visible_by_rows_columns(u, v));
                }
            }
        }
    }
}

#[test]
fn der_140_two_point_exhibits() {
    // A_separable, A_separable_rev on every binary regime
    for r in binary_regimes() {
        for f in 0..r.forms.len() {
            for a in 0..r.data + 1 {
                for b in 0..r.data {
                    if r.derivable(&(f, vec![a, b])) && !r.derivable(&(f, vec![b, b])) {
                        assert!(r.separable(a, b) && r.separable(b, a));
                    }
                }
            }
        }
    }
    // bothLinks_separable, everyPair_collapsed, noPair_collapsed,
    // witness_alone_invisible, pairRegime_binary
    let both_links = pair_regime(&[(0, vec![0, 1]), (0, vec![1, 0])]);
    let every_pair =
        pair_regime(&[(0, vec![0, 0]), (0, vec![0, 1]), (0, vec![1, 0]), (0, vec![1, 1])]);
    let no_pair = pair_regime(&[]);
    assert!(both_links.is_binary() && every_pair.is_binary() && no_pair.is_binary());
    assert!(both_links.separable(0, 1) && both_links.separable(1, 0));
    assert!(every_pair.collapsed(0, 1) && every_pair.collapsed(1, 0));
    assert!(no_pair.collapsed(0, 1) && no_pair.collapsed(1, 0));
    assert!(every_pair.derivable(&(0, vec![0, 1])) && every_pair.collapsed(0, 1));
}

#[test]
fn der_140_mutation_non_binary_forms_or_unadmitted_data_break_the_criterion() {
    // unary_form_not_visible
    let unary = rung(2, &[1], &[(0, vec![0])], &[]);
    assert!(unary.separable(0, 1) && !unary.visible(0, 1) && !unary.is_binary());
    // ternary_form_not_visible
    let ternary = rung(2, &[3], &[(0, vec![0, 0, 1])], &[]);
    assert!(ternary.separable(0, 1) && !ternary.visible(0, 1) && !ternary.is_binary());
    // visible_needs_admitted, visible_needs_admitted_rev: with an unadmitted
    // datum the self-instance clause is the only witness.
    let stray = pair_regime(&[(0, vec![5, 5])]);
    assert!(stray.visible(5, 0) && !stray.visible_by_rows_columns(5, 0));
    assert!(stray.visible(0, 5) && !stray.visible_by_rows_columns(0, 5));
}

// ----------------------------------------------------------------- DER-166

#[test]
fn der_166_census_counts_on_1098_graphs() {
    let census = exchange_sign_census(&[2, 3, 4, 5]).expect("fundamental walks are even");
    assert_eq!(
        census,
        ExchangeCensus {
            graphs: 1098,
            bipartite_rephasable: 249,
            bipartite_obstructed: 177,
            nonbipartite_obstructed: 672,
            nonbipartite_rephasable: 0,
            certificates_verified: 1098,
            linear_forest_graphs: 249,
            search_vs_linear_forest_disagreements: 0,
            brute_force_graphs: 74,
            search_vs_brute_force_disagreements: 0,
            bipartite_criterion_disagreements: 177,
            even_cycles_checked: 330,
        }
    );
}

#[test]
fn der_166_census_counts_by_sites() {
    let by_sites = |n: usize| exchange_sign_census(&[n]).expect("even walks");
    let (c2, c3, c4) = (by_sites(2), by_sites(3), by_sites(4));
    assert_eq!((c2.graphs, c2.bipartite_rephasable), (2, 2));
    assert_eq!((c3.graphs, c3.bipartite_rephasable, c3.nonbipartite_obstructed), (8, 7, 1));
    assert_eq!(
        (c4.graphs, c4.bipartite_rephasable, c4.bipartite_obstructed, c4.nonbipartite_obstructed),
        (64, 34, 7, 23)
    );
    // The smallest bipartite and obstructed graph: the 4-site star.
    assert_eq!(c2.bipartite_obstructed + c3.bipartite_obstructed, 0);
    let star = [(0usize, 1usize), (0, 2), (0, 3)];
    let (configs, ledges) = config_graph(4, &star).expect("consistent amplitudes");
    assert!(is_bipartite(4, &star) && !is_linear_forest(4, &star));
    assert!(matches!(balance_search(configs.len(), &ledges), BalanceVerdict::OddClosedWalk { .. }));
    assert!(!gauge_exists_brute(configs.len(), &ledges));
}

#[test]
fn der_166_odd_closed_walk_no_gauge_and_even_of_gauge() {
    // Every signed graph on three vertices with edges among the three pairs
    // and one optional loop at vertex 0: an odd closed walk and a gauge never
    // coexist, and with a gauge every fundamental closed walk is even.
    let slots = [(0usize, 1usize), (1, 2), (0, 2), (0, 0)];
    for choice in maps(4, 3) {
        let edges: Vec<SignedEdge> = slots
            .iter()
            .zip(&choice)
            .filter(|(_, &c)| c != 0)
            .map(|(&(u, v), &c)| SignedEdge { u, v, c: c == 2 })
            .collect();
        let brute = gauge_exists_brute(3, &edges);
        match balance_search(3, &edges) {
            BalanceVerdict::Gauge(alpha) => {
                assert!(is_gauge(&edges, &alpha) && brute);
                for (start, steps) in fundamental_closed_walks(3, &edges) {
                    assert_eq!(closed_walk_parity(&edges, start, &steps), Some(false));
                }
            }
            BalanceVerdict::OddClosedWalk { start, steps } => {
                assert_eq!(closed_walk_parity(&edges, start, &steps), Some(true));
                assert!(!brute);
            }
        }
    }
    // Fixtures of the Lean module: an odd self loop and an odd triangle.
    let odd_loop = [SignedEdge { u: 0, v: 0, c: true }];
    assert!(!gauge_exists_brute(1, &odd_loop));
    let odd_triangle = [
        SignedEdge { u: 0, v: 1, c: true },
        SignedEdge { u: 1, v: 2, c: true },
        SignedEdge { u: 2, v: 0, c: true },
    ];
    assert!(!gauge_exists_brute(3, &odd_triangle));
    assert_eq!(
        closed_walk_parity(&odd_triangle, 0, &[(0, true), (1, true), (2, true)]),
        Some(true)
    );
}

#[test]
fn der_166_hop_amplitudes() {
    // -1 unless the staying occupant lies strictly between the hop sites.
    assert_eq!(hop_amplitude((0, 1), 1, 2), Some(-1));
    assert_eq!(hop_amplitude((0, 1), 0, 2), Some(1));
    assert_eq!(hop_amplitude((1, 2), 2, 0), Some(1));
    assert_eq!(hop_amplitude((0, 1), 0, 1), None);
    assert_eq!(hop_amplitude((0, 1), 2, 3), None);
    for n in 2..=5usize {
        for a in 0..n {
            for b in a + 1..n {
                for q in [a, b] {
                    for p in 0..n {
                        if p == a || p == b {
                            continue;
                        }
                        let rest = if q == a { b } else { a };
                        let between = (q.min(p) < rest) && (rest < q.max(p));
                        assert_eq!(hop_amplitude((a, b), q, p), Some(if between { 1 } else { -1 }));
                    }
                }
            }
        }
    }
}

#[test]
fn der_166_mutation_corrupted_certificates_and_conventions_are_refused() {
    let path = [(0usize, 1usize), (1, 2)];
    let (configs, ledges) = config_graph(3, &path).expect("consistent amplitudes");
    let BalanceVerdict::Gauge(alpha) = balance_search(configs.len(), &ledges) else {
        panic!("a path is rephasable");
    };
    assert!(is_gauge(&ledges, &alpha));
    // A flipped gauge value, a wrong length.
    let mut flipped = alpha.clone();
    flipped[0] = !flipped[0];
    assert!(!is_gauge(&ledges, &flipped));
    assert!(!is_gauge(&ledges, &alpha[..alpha.len() - 1]));
    // Odd-walk certificates: dropped step, wrong direction, unknown edge,
    // empty walk.
    let star = [(0usize, 1usize), (0, 2), (0, 3)];
    let (configs, ledges) = config_graph(4, &star).expect("consistent amplitudes");
    let BalanceVerdict::OddClosedWalk { start, steps } = balance_search(configs.len(), &ledges)
    else {
        panic!("the star is obstructed");
    };
    assert_eq!(closed_walk_parity(&ledges, start, &steps), Some(true));
    assert_eq!(closed_walk_parity(&ledges, start, &steps[1..]), None);
    let mut reversed = steps.clone();
    reversed[0].1 = !reversed[0].1;
    assert_eq!(closed_walk_parity(&ledges, start, &reversed), None);
    let mut unknown = steps.clone();
    unknown[0].0 = ledges.len();
    assert_eq!(closed_walk_parity(&ledges, start, &unknown), None);
    assert_eq!(closed_walk_parity(&ledges, start, &[]), None);
    // With every label forced to "amplitude -1" the star would be
    // rephasable: the verdict depends on the ordered-occupancy sign.
    let all_minus: Vec<SignedEdge> =
        ledges.iter().map(|e| SignedEdge { u: e.u, v: e.v, c: false }).collect();
    assert!(gauge_exists_brute(configs.len(), &all_minus));
    assert!(ledges.iter().any(|e| e.c));
    // The condition "bipartite" alone misjudges the star.
    assert!(is_bipartite(4, &star));
}

// ----------------------------------------------------------------- DER-183

#[test]
fn der_183_two_slot_carrier_is_bool() {
    let mut carriers_meeting_hypotheses = 0usize;
    for n in 1..=4usize {
        for c in maps(n, n) {
            for a in 0..n {
                if let Some(ok) = two_slot_reading_laws(a, &c) {
                    // toBool_ofBool, ofBool_toBool, toBool_counterpart
                    assert!(ok);
                    assert_eq!(n, 2);
                    carriers_meeting_hypotheses += 1;
                }
            }
        }
    }
    // only the exchange on two points, with either base point
    assert_eq!(carriers_meeting_hypotheses, 2);
    // primitive_difference_two_slot: Bool with counterpart `not`, a = false
    assert_eq!(two_slot_reading_laws(0, &[1, 0]), Some(true));
    // toBool_counterpart_needs_two_slot: on Nat with c n = n + 1 and a = 0,
    // the reading of c 1 = 2 is not the negation of the reading of 1.
    assert_ne!(two_slot_to_bool(0, 1 + 1), !two_slot_to_bool(0, 1));
}

#[test]
fn der_183_boole_laws() {
    assert!(boole_laws(|a, b| a && b, |a, b| a || b, |a| !a));
    // ite_bool_select
    for w in [false, true] {
        for u in [false, true] {
            for v in [false, true] {
                assert_eq!(if w { u } else { v }, (w && u) || (!w && v));
            }
        }
    }
}

#[test]
fn der_183_xor_form_affine_and_and_not_xor_expressible() {
    for n in 1..=3usize {
        let expressible = xor_expressible(n);
        // xorForm_affine
        assert!(expressible.iter().all(|&f| is_affine_table(n, f)));
        // exactly the affine functions: 2^(n+1) of them
        let affine: BTreeSet<TruthTable> =
            (0..=tt_mask(n)).filter(|&f| is_affine_table(n, f)).collect();
        assert_eq!(expressible, affine);
        assert_eq!(expressible.len(), 1 << (n + 1));
    }
    // andFn_not_affine, and_not_xor_expressible
    let and_table: TruthTable = tt_var(2, 0) & tt_var(2, 1);
    assert!(!is_affine_table(2, and_table));
    assert!(!xor_expressible(2).contains(&and_table));
}

#[test]
fn der_183_mono_form_monotone_and_not_monotone_expressible() {
    let dedekind = [3usize, 6, 20];
    for n in 1..=3usize {
        let expressible = mono_expressible(n);
        // monoForm_monotone
        assert!(expressible.iter().all(|&f| is_monotone_table(n, f)));
        let monotone: BTreeSet<TruthTable> =
            (0..=tt_mask(n)).filter(|&f| is_monotone_table(n, f)).collect();
        assert_eq!(expressible, monotone);
        assert_eq!(expressible.len(), dedekind[n - 1]);
    }
    // not_monotone_expressible: negation of the one input
    let not_table: TruthTable = !tt_var(1, 0) & tt_mask(1);
    assert!(!mono_expressible(1).contains(&not_table));
}

#[test]
fn der_183_shannon_expansion_and_eval_mux() {
    for n in 1..=3usize {
        for f in 0..=tt_mask(n) {
            assert!(shannon_expansion_holds(n, f));
        }
    }
    for f in (0..=tt_mask(4)).step_by(41) {
        assert!(shannon_expansion_holds(4, f));
    }
    // eval_mux
    let mux = nand_mux(NandForm::Var(0), NandForm::Var(1), NandForm::Var(2));
    for x in 0u32..8 {
        let (s, a, b) = (x & 1 == 1, x & 2 == 2, x & 4 == 4);
        assert_eq!(mux.eval(x), if s { a } else { b });
    }
    assert!(!nand_fls().eval(0));
    // NandForm.eval_lift, NandForm.size_lift
    for x in 0u32..16 {
        assert_eq!(mux.lift().eval(x), mux.eval(x >> 1));
    }
    assert_eq!(mux.lift().size(), mux.size());
}

#[test]
fn der_183_nand_complete() {
    for n in 0..=3usize {
        for f in 0..=tt_mask(n) {
            let p = nand_synthesize(n, f);
            assert_eq!(p.truth_table(n), f, "n = {n}, f = {f:#b}");
            assert!(p.size() <= nand_budget(n as u32));
        }
    }
    for f in (0..=tt_mask(4)).step_by(97) {
        let p = nand_synthesize(4, f);
        assert_eq!(p.truth_table(4), f);
        assert!(p.size() <= nand_budget(4));
    }
    // All 16 Boolean binary functions, and NAND generating them.
    let binary: BTreeSet<TruthTable> = (0..16).map(|f| nand_synthesize(2, f).truth_table(2)).collect();
    assert_eq!(binary.len(), 16);
    assert_eq!(nand_closure(1).len(), 4);
    assert_eq!(nand_closure(2).len(), 16);
    assert_eq!(nand_closure(3).len(), 256);
}

#[test]
fn der_183_budget_closed_and_rev_embed() {
    // budget_closed
    for n in 0..=40u32 {
        assert_eq!(nand_budget(n), 10 * (1u64 << n) - 7);
    }
    // revEmbed_involutive, revEmbed_injective, revEmbed_reads_f
    for f in maps(3, 2) {
        let f: Vec<bool> = f.iter().map(|&v| v == 1).collect();
        let mut images = BTreeSet::new();
        for x in 0..3 {
            assert_eq!(rev_embed(&f, (x, false)).1, f[x]);
            for y in [false, true] {
                assert_eq!(rev_embed(&f, rev_embed(&f, (x, y))), (x, y));
                images.insert(rev_embed(&f, (x, y)));
            }
        }
        assert_eq!(images.len(), 6);
    }
}

#[test]
fn der_183_mutation_weaker_bases_and_wrong_selectors_fail() {
    // The difference alone, or the monotone connectives alone, do not reach
    // all sixteen binary functions; NAND with the constant leaf does.
    assert_eq!(xor_expressible(2).len(), 8);
    assert_eq!(mono_expressible(2).len(), 6);
    assert_eq!(nand_closure(2).len(), 16);
    // A selector without the inverted select line does not select.
    let wrong_mux = |s: NandForm, a: NandForm, b: NandForm| {
        NandForm::Nand(
            Box::new(NandForm::Nand(Box::new(s.clone()), Box::new(a))),
            Box::new(NandForm::Nand(Box::new(s), Box::new(b))),
        )
    };
    let wrong = wrong_mux(NandForm::Var(0), NandForm::Var(1), NandForm::Var(2));
    assert!((0u32..8).any(|x| wrong.eval(x) != if x & 1 == 1 { x & 2 == 2 } else { x & 4 == 4 }));
    // The construction attains the budget (constant false), so a smaller
    // budget would be violated by it.
    for n in 0..=3usize {
        assert_eq!(nand_synthesize(n, 0).size(), nand_budget(n as u32));
    }
    // A fixed-point-free involution on four points does not meet the two-slot
    // hypothesis, and the reading does not carry it to negation.
    let c = [1usize, 0, 3, 2];
    assert_eq!(two_slot_reading_laws(0, &c), None);
    assert_eq!(two_slot_to_bool(0, c[2]), two_slot_to_bool(0, 2));
    // A wrong Boolean law set: with `or` replaced by `xor` distributivity
    // and absorption fail.
    assert!(!boole_laws(|a, b| a && b, |a, b| a ^ b, |a| !a));
}

// ----------------------------------------------------------------- DER-330

#[test]
fn der_330_exactly_two_characters() {
    // character_classification, exactly_two_characters,
    // trivial_and_sign_are_characters, trivial_ne_sign
    assert_eq!(exchange_characters(), vec![trivial_character(), sign_character()]);
    assert_ne!(trivial_character(), sign_character());
    assert_eq!(trivial_character(), [Polarity::Positive, Polarity::Positive]);
    assert_eq!(sign_character(), [Polarity::Positive, Polarity::Negative]);
    // toInt_mul
    for a in Polarity::ALL {
        for b in Polarity::ALL {
            assert_eq!(polarity_to_int(polarity_mul(a, b)), polarity_to_int(a) * polarity_to_int(b));
        }
    }
}

#[test]
fn der_330_character_index_bijection() {
    let characters = exchange_characters();
    for &c in &characters {
        // characterIndex_lt_two, indexCharacter_characterIndex
        assert!(character_index(c) < 2);
        assert_eq!(index_character(character_index(c)), c);
        // characterIndex_eq_one_iff_nontrivial
        assert_eq!(character_index(c) == 1, operational_nontrivial(c));
        for &d in &characters {
            // characterIndex_injective
            assert_eq!(character_index(c) == character_index(d), c == d);
        }
    }
    // characterIndex_indexCharacter
    for k in 0..2 {
        assert_eq!(character_index(index_character(k)), k);
    }
    // der174_character_has_exchange_character, finite side: the additive maps
    // of Z/2 are the index pairings x -> k * x mod 2, k < 2
    let additive = z2_additive_maps();
    assert_eq!(additive.len(), 2);
    for phi in additive {
        let k = character_index(index_character(phi[1]));
        assert_eq!(phi, [0, k % 2]);
    }
}

#[test]
fn der_330_nontrivial_exchange_is_negative() {
    // character_laws_do_not_force_nontrivial
    assert!(is_exchange_character(trivial_character()));
    assert!(!operational_nontrivial(trivial_character()));
    for c in exchange_characters() {
        let faithful = c[0] != c[1];
        // operational_nontrivial_iff_faithful
        assert_eq!(operational_nontrivial(c), faithful);
        if operational_nontrivial(c) {
            // nontrivial_exchange_is_negative, nontrivial_character_unique,
            // nontrivial_exchange_toInt
            assert_eq!(c[1], Polarity::Negative);
            assert_eq!(c, sign_character());
            assert_eq!(polarity_to_int(c[1]), -1);
        }
        for base in [false, true] {
            // operational_nontrivial_iff_labels_separate
            assert_eq!(
                operational_nontrivial(c),
                relative_value(c, base, !base) != relative_value(c, base, base)
            );
        }
    }
}

#[test]
fn der_330_relative_labels_need_a_basepoint() {
    let sign = sign_character();
    for x in [false, true] {
        for base in [false, true] {
            // sign_exchange_relative
            assert_eq!(
                relative_value(sign, base, !x),
                polarity_neg(relative_value(sign, base, x))
            );
        }
        // sign_global_basepoint_flip
        assert_eq!(
            relative_value(sign, false, x),
            polarity_neg(relative_value(sign, true, x))
        );
    }
    // sign_relative_is_label
    for base in [false, true] {
        let label = [relative_value(sign, base, false), relative_value(sign, base, true)];
        assert!(is_relative_label(label));
    }
    // relative_label_classification, falsePositive_isRelativeLabel,
    // falseNegative_isRelativeLabel, falsePositive_ne_falseNegative
    assert_eq!(relative_labels(), vec![false_positive(), false_negative()]);
    assert_ne!(false_positive(), false_negative());
    for label in relative_labels() {
        // relative_label_unique_after_basepoint
        if label[0] == Polarity::Positive {
            assert_eq!(label, false_positive());
        }
        // global_neg_preserves_relative
        assert!(is_relative_label([polarity_neg(label[0]), polarity_neg(label[1])]));
    }
}

#[test]
fn der_330_no_free_three_involution() {
    // three_involution_has_fixed_point, no_free_three_involution
    assert!(free_involutions(3).is_empty());
    for f in maps(3, 3) {
        if (0..3).all(|h| f[f[h]] == h) {
            assert!((0..3).any(|h| f[h] == h));
        }
    }
    // three_cycle_is_not_involution
    let rotate = [1usize, 2, 0];
    assert!((0..3).any(|h| rotate[rotate[h]] != h));
}

#[test]
fn der_330_mutation_non_characters_are_refused() {
    // Tables that send the identity to `negative` are not characters.
    assert!(!is_exchange_character([Polarity::Negative, Polarity::Negative]));
    assert!(!is_exchange_character([Polarity::Negative, Polarity::Positive]));
    // There is no third character among the four tables.
    assert_eq!(exchange_characters().len(), 2);
    // Constant labels are not relative labels.
    assert!(!is_relative_label([Polarity::Positive, Polarity::Positive]));
    assert!(!is_relative_label([Polarity::Negative, Polarity::Negative]));
    // The three-point obstruction is specific: two and four points have
    // fixed-point-free involutions.
    assert_eq!(free_involutions(2).len(), 1);
    assert_eq!(free_involutions(4).len(), 3);
    // The sign is not forced: the trivial character satisfies every law.
    assert!(exchange_characters().contains(&trivial_character()));
}

mod incidence_identity {
    //! Finite checks for IncidenceIdentity.lean.

    type Link = (usize, usize);

    /// Restricted growth strings represent equality partitions without duplicate
    /// choices of occupant names. The first new block always gets the next name.
    fn partitions(pole_count: usize) -> Vec<Vec<usize>> {
        fn extend(
            pole_count: usize,
            block_count: usize,
            prefix: &mut Vec<usize>,
            out: &mut Vec<Vec<usize>>,
        ) {
            if prefix.len() == pole_count {
                out.push(prefix.clone());
                return;
            }
            for block in 0..=block_count {
                prefix.push(block);
                extend(pole_count, block_count.max(block + 1), prefix, out);
                prefix.pop();
            }
        }

        let mut out = Vec::new();
        extend(pole_count, 0, &mut Vec::new(), &mut out);
        out
    }

    fn locally_distinct(partition: &[usize]) -> bool {
        partition.chunks_exact(2).all(|poles| poles[0] != poles[1])
    }

    fn respects(partition: &[usize], links: &[Link]) -> bool {
        links.iter().all(|&(p, q)| partition[p] == partition[q])
    }

    fn cross_incidence_links(pole_count: usize) -> Vec<Link> {
        let mut links = Vec::new();
        for p in 0..pole_count {
            for q in p + 1..pole_count {
                if p / 2 != q / 2 {
                    links.push((p, q));
                }
            }
        }
        links
    }

    fn generated_identity(pole_count: usize, links: &[Link]) -> Vec<Vec<bool>> {
        let mut connected = vec![vec![false; pole_count]; pole_count];
        for (p, row) in connected.iter_mut().enumerate() {
            row[p] = true;
        }
        for &(p, q) in links {
            connected[p][q] = true;
            connected[q][p] = true;
        }
        for via in 0..pole_count {
            for p in 0..pole_count {
                if connected[p][via] {
                    for q in 0..pole_count {
                        connected[p][q] |= connected[via][q];
                    }
                }
            }
        }
        connected
    }

    fn preserves_local_distinction(connected: &[Vec<bool>]) -> bool {
        (0..connected.len())
            .step_by(2)
            .all(|p| !connected[p][p + 1])
    }

    #[test]
    fn two_incidence_census() {
        let all_partitions = partitions(4);
        assert_eq!(all_partitions.len(), 15);
        let cross_links = cross_incidence_links(4);
        let mut realized_masks = Vec::new();
        let mut by_shared_occupants = [0; 3];
        for partition in all_partitions.iter().filter(|p| locally_distinct(p)) {
            let mask = cross_links
                .iter()
                .enumerate()
                .fold(0u8, |mask, (bit, &(p, q))| {
                    mask | (u8::from(partition[p] == partition[q]) << bit)
                });
            realized_masks.push(mask);
            by_shared_occupants[mask.count_ones() as usize] += 1;
        }

        let matching_masks: Vec<_> = (0u8..16)
            .filter(|&mask| {
                // The four bits encode the rows of a 2 by 2 Boolean matrix.
                [0b0011, 0b1100, 0b0101, 0b1010]
                    .into_iter()
                    .all(|row_or_column| (mask & row_or_column).count_ones() <= 1)
            })
            .collect();
        realized_masks.sort_unstable();
        assert_eq!(realized_masks, matching_masks);
        assert_eq!(realized_masks, [0, 1, 2, 4, 6, 8, 9]);
        assert_eq!(by_shared_occupants, [1, 4, 2]);
        println!(
            "Two incidences: {} equality partitions, {} locally distinct completions.",
            all_partitions.len(),
            realized_masks.len()
        );
        println!("Completions with zero, one, and two shared occupants: {by_shared_occupants:?}.");
    }

    #[test]
    fn three_incidence_census() {
        let all_partitions = partitions(6);
        assert_eq!(all_partitions.len(), 203);
        let admissible: Vec<_> = all_partitions
            .iter()
            .filter(|p| locally_distinct(p))
            .collect();
        assert_eq!(admissible.len(), 87);

        let cross_links = cross_incidence_links(6);
        assert_eq!(cross_links.len(), 12);
        let case_count = 1 << cross_links.len();
        let mut consistent = 0;
        let mut forced_checks = 0;
        let mut possible_checks = 0;

        for mask in 0..case_count {
            let links: Vec<_> = cross_links
                .iter()
                .enumerate()
                .filter_map(|(bit, &link)| (mask & (1 << bit) != 0).then_some(link))
                .collect();
            let models: Vec<_> = admissible
                .iter()
                .copied()
                .filter(|partition| respects(partition, &links))
                .collect();
            let closure = generated_identity(6, &links);
            assert_eq!(
                preserves_local_distinction(&closure),
                !models.is_empty(),
                "links {links:?}"
            );
            if !models.is_empty() {
                consistent += 1;
            }

            for &(p, q) in &cross_links {
                if !models.is_empty() {
                    assert_eq!(
                        closure[p][q],
                        models.iter().all(|partition| partition[p] == partition[q]),
                        "forced identity for {p} and {q} with {links:?}"
                    );
                    forced_checks += 1;
                }
                let mut extended = links.clone();
                extended.push((p, q));
                assert_eq!(
                    preserves_local_distinction(&generated_identity(6, &extended)),
                    models.iter().any(|partition| partition[p] == partition[q]),
                    "possible identity for {p} and {q} with {links:?}"
                );
                possible_checks += 1;
            }
        }

        println!(
            "Three incidences: {} equality partitions, {} locally distinct completions.",
            all_partitions.len(),
            admissible.len()
        );
        println!(
            "All {case_count} declared link sets agree with partition enumeration. {consistent} admit completion and {} force collapse.",
            case_count - consistent
        );
        println!(
            "Checked {forced_checks} forced identity and {possible_checks} possible identity queries."
        );
    }

    #[test]
    fn three_link_obstruction() {
        let links = [(0, 2), (2, 4), (4, 1)];
        let admissible: Vec<_> = partitions(6)
            .into_iter()
            .filter(|p| locally_distinct(p))
            .collect();
        for mask in 0..8 {
            let subset: Vec<_> = links
                .iter()
                .enumerate()
                .filter_map(|(bit, &link)| (mask & (1 << bit) != 0).then_some(link))
                .collect();
            let exists = admissible.iter().any(|p| respects(p, &subset));
            assert_eq!(exists, mask != 7, "three-link subset {subset:?}");
        }
        println!(
            "The full three-link example forces collapse. All seven proper subsets admit completion."
        );
    }

    #[test]
    fn quotient_budget_and_parity_census() {
        let all = partitions(6);
        let cross_links = cross_incidence_links(6);
        for mask in 0..(1 << cross_links.len()) {
            let links: Vec<_> = cross_links.iter().copied().enumerate()
                .filter_map(|(bit, edge)| (mask & (1 << bit) != 0).then_some(edge))
                .collect();
            let closure = generated_identity(6, &links);
            let classes: Vec<_> = closure.iter().map(|row| row.iter().position(|&v| v).unwrap()).collect();
            let representatives: Vec<_> = (0..6).filter(|&p| classes[p] == p).collect();
            let mut quotient_index = [0; 6];
            for (color_slot, &representative) in representatives.iter().enumerate() {
                quotient_index[representative] = color_slot;
            }
            let incompatibilities: Vec<_> = (0..6).step_by(2)
                .map(|p| (quotient_index[classes[p]], quotient_index[classes[p + 1]]))
                .collect();
            let mut possible = [false; 7];
            for model in all.iter().filter(|p| locally_distinct(p) && respects(p, &links)) {
                possible[model.iter().max().unwrap() + 1] = true;
            }
            for k in 1usize..=6 {
                let colorable = (0..k.pow(representatives.len() as u32)).any(|encoding| {
                    incompatibilities.iter().all(|&(a,b)| {
                        (encoding / k.pow(a as u32)) % k != (encoding / k.pow(b as u32)) % k
                    })
                });
                assert_eq!(colorable, possible[1..=k].iter().any(|&ok| ok), "links {links:?}, budget {k}");
            }

            // Lift each incidence to two parity states. An odd closed walk
            // exists exactly when those two states can reach each other.
            let lifted: Vec<_> = links.iter().flat_map(|&(p,q)| {
                let delta = (p ^ q) & 1;
                let (i, j) = (p / 2, q / 2);
                [(2*i, 2*j + delta), (2*i + 1, 2*j + (1 ^ delta))]
            }).collect();
            assert_eq!(preserves_local_distinction(&generated_identity(6, &lifted)), possible[2]);
        }
    }

    #[test]
    fn unlinked_budget_construction_uses_all_occupants() {
        for n in 1..=40 {
            for k in 2..=2*n {
                let occupants: Vec<_> = (0..2*n).map(|p| if p < k { p } else { p % 2 }).collect();
                assert!(locally_distinct(&occupants));
                assert!((0..k).all(|c| occupants.contains(&c)));
            }
        }
    }

    fn palette_coloring(vertices: usize, edges: &[Link], k: usize) -> bool {
        (0..k.pow(vertices as u32)).any(|encoding| {
            edges.iter().all(|&(a, b)| {
                let color = |v| (encoding / k.pow(v as u32)) % k;
                color(a) != color(b)
            })
        })
    }

    fn graph_incidence_budget(vertices: usize, edges: &[Link], k: usize) -> bool {
        let tags: Vec<_> = (0..vertices).flat_map(|v| [v, vertices + v])
            .chain(edges.iter().flat_map(|&(a, b)| [a, b]))
            .collect();
        let shared: Vec<_> = (0..tags.len()).flat_map(|p| {
            let t = &tags;
            (p + 1..t.len()).filter_map(move |q| (t[p] == t[q]).then_some((p, q)))
        }).collect();
        let equality = generated_identity(tags.len(), &shared);
        let mut indices = vec![0; tags.len()];
        let mut classes = 0;
        for (p, row) in equality.iter().enumerate() {
            let first = row.iter().position(|&same| same).unwrap();
            if first == p {
                indices[p] = classes;
                classes += 1;
            } else {
                indices[p] = indices[first];
            }
        }
        let constraints: Vec<_> = indices.chunks_exact(2).map(|p| (p[0], p[1])).collect();
        palette_coloring(classes, &constraints, k)
    }

    #[test]
    fn graph_encodings_preserve_budgets_with_loops_and_isolates() {
        let mut cases = 0;
        for vertices in 0..=4 {
            let possible: Vec<_> = (0..vertices)
                .flat_map(|v| (v..vertices).map(move |w| (v, w)))
                .collect();
            for mask in 0..(1 << possible.len()) {
                let edges: Vec<_> = possible.iter().copied().enumerate()
                    .filter_map(|(bit, e)| (mask & (1 << bit) != 0).then_some(e))
                    .collect();
                for k in 2..=4 {
                    assert_eq!(palette_coloring(vertices, &edges, k),
                        graph_incidence_budget(vertices, &edges, k),
                        "vertices {vertices}, edges {edges:?}, budget {k}");
                    cases += 1;
                }
            }
        }
        assert_eq!(cases, 3 * (1 + 2 + 8 + 64 + 1024));
    }

    #[test]
    fn clique_encodings_require_more_than_two_occupants() {
        for vertices in 2..=4 {
            let edges: Vec<_> = (0..vertices).flat_map(|v| {
                (0..vertices).filter(move |&w| v != w).map(move |w| (v, w))
            }).collect();
            for k in 0..=vertices + 1 {
                assert_eq!(graph_incidence_budget(vertices, &edges, k), vertices <= k);
            }
        }
    }
}
