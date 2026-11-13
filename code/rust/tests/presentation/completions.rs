//! Rung 5 completion tests.
//!
//! One or more tests per DAG node, named `<node id>_<what>`; each checks the
//! content of the Lean theorem on concrete finite instances. Tests whose name
//! contains `mutation` break an instance (or drop a hypothesis) and require the
//! check to fail. Passing tests are finite evidence for the listed instances
//! only.

use omega_codex_kernels::presentation::completions::characters as ch;
use omega_codex_kernels::presentation::completions::characters::ExactScalars;
use omega_codex_kernels::presentation::completions::component as co;
use omega_codex_kernels::presentation::completions::constraints as cs;
use omega_codex_kernels::presentation::completions::dyadic as dy;
use omega_codex_kernels::presentation::completions::protected as pr;
use omega_codex_kernels::ExactRat;

fn abs_dist(a: &i128, b: &i128) -> i128 {
    (a - b).abs()
}

/// Every map from `0..len` into `0..values`.
fn all_maps(len: usize, values: i128) -> Vec<Vec<i128>> {
    let mut out: Vec<Vec<i128>> = vec![Vec::new()];
    for _ in 0..len {
        let mut next = Vec::new();
        for prefix in &out {
            for v in 0..values {
                let mut m = prefix.clone();
                m.push(v);
                next.push(m);
            }
        }
        out = next;
    }
    out
}

fn rat(n: i128, d: i128) -> ExactRat {
    ExactRat::new(n, d).unwrap()
}

// ===========================================================================
// TFQ-0642 PresentationCompletion
// ===========================================================================

#[test]
fn tfq_0642_relative_control_forces_fiber_constancy_and_image_query_agreement() {
    let (mut controlled, mut uncontrolled) = (0, 0);
    for p in all_maps(3, 2) {
        for q in all_maps(3, 3) {
            assert!(pr::distance_hypotheses(&p, &q, abs_dist, abs_dist).unwrap());
            if pr::relative_control(&p, &q, abs_dist, abs_dist).unwrap() {
                controlled += 1;
                // relative_control_fiber_constant
                assert!(pr::fiber_constant(&p, &q).unwrap());
                // imageQuery_agrees, with the first-witness selector
                let sel = pr::first_witness_selector(&p);
                assert!(pr::selector_is_section(&p, &sel).unwrap());
                assert!(pr::image_query_agrees(&p, &q, &sel).unwrap());
            } else {
                uncontrolled += 1;
                assert!(pr::separated_fiber(&p, &q).unwrap().is_some());
            }
        }
    }
    assert!(controlled > 0 && uncontrolled > 0);
}

#[test]
fn tfq_0642_control_delta_on_a_fixed_table() {
    let p = [0i128, 0, 5, 9];
    let q = [1i128, 1, 4, 4];
    assert_eq!(pr::control_delta(&p, &q, abs_dist, abs_dist, 1).unwrap(), Some(5));
    assert_eq!(pr::control_delta(&p, &q, abs_dist, abs_dist, 3).unwrap(), Some(5));
    assert_eq!(pr::control_delta(&p, &q, abs_dist, abs_dist, 4).unwrap(), Some(1));
    assert!(pr::control_delta(&p, &q, abs_dist, abs_dist, 0).is_err());
    // The returned delta does what RelativeControl asks at that tolerance.
    for x in 0..4 {
        for y in 0..4 {
            if abs_dist(&p[x], &p[y]) < 5 {
                assert!(abs_dist(&q[x], &q[y]) < 1);
            }
        }
    }
}

#[test]
fn tfq_0642_mutation_separated_fiber_breaks_control_and_agreement() {
    let p = [0i128, 0, 1];
    let q = [0i128, 1, 1];
    assert!(!pr::relative_control(&p, &q, abs_dist, abs_dist).unwrap());
    assert_eq!(pr::separated_fiber(&p, &q).unwrap(), Some((0, 1)));
    let sel = pr::first_witness_selector(&p);
    assert!(!pr::image_query_agrees(&p, &q, &sel).unwrap());
}

#[test]
fn tfq_0642_mutation_dropped_hypotheses() {
    // Without distY_pos, control no longer forces fibre constancy.
    let p = [0i128, 0, 1];
    let q = [0i128, 1, 1];
    let flat = |_: &i128, _: &i128| 0i128;
    assert!(pr::relative_control(&p, &q, abs_dist, flat).unwrap());
    assert!(!pr::distance_hypotheses(&p, &q, abs_dist, flat).unwrap());
    assert!(!pr::fiber_constant(&p, &q).unwrap());
    // Without hsel, the image query need not agree even for a fibre-constant q.
    let p2 = [0i128, 1, 1];
    let q2 = [5i128, 6, 6];
    assert!(pr::fiber_constant(&p2, &q2).unwrap());
    let bad_sel = [0usize, 0];
    assert!(!pr::selector_is_section(&p2, &bad_sel).unwrap());
    assert!(!pr::image_query_agrees(&p2, &q2, &bad_sel).unwrap());
    assert!(pr::image_query(&p2, &q2, &[0, 7]).is_err());
}

// ===========================================================================
// TFQ-0643 PresentationDuality
// ===========================================================================

#[test]
fn tfq_0643_character_extension_to_the_image_is_unique() {
    let p = [10i128, 10, 20, 30, 20];
    let chi = [3i128, 3, -1, 7, -1];
    // character_pc_of_lipschitz: the control statement is the same statement.
    assert!(pr::relative_control(&p, &chi, abs_dist, abs_dist).unwrap());
    let ext = pr::character_extension(&p, &chi).unwrap();
    assert_eq!(ext, vec![(10, 3), (20, -1), (30, 7)]);
    assert!(pr::is_character_extension(&p, &chi, &ext).unwrap());
    // Among all 27 candidate maps on the image with values in {-1, 3, 7},
    // exactly one extends chi, and it is `ext`.
    let values = [-1i128, 3, 7];
    let mut found = Vec::new();
    for a in values {
        for b in values {
            for c in values {
                let g = vec![(10i128, a), (20, b), (30, c)];
                if pr::is_character_extension(&p, &chi, &g).unwrap() {
                    found.push(g);
                }
            }
        }
    }
    assert_eq!(found, vec![ext.clone()]);
    let reordered: Vec<(i128, i128)> = ext.iter().rev().cloned().collect();
    assert!(pr::extensions_agree(&p, &chi, &ext, &reordered).unwrap());
}

#[test]
fn tfq_0643_mutation_no_extension_across_a_separated_fibre() {
    let p = [10i128, 10, 20];
    let chi = [3i128, 4, -1];
    assert!(pr::character_extension(&p, &chi).is_err());
    for a in -2..6i128 {
        assert!(!pr::is_character_extension(&p, &chi, &[(10, a), (20, -1)]).unwrap());
    }
    // A tampered map is not an extension of a good character.
    let good = [3i128, 3, -1];
    let ext = pr::character_extension(&p, &good).unwrap();
    let tampered = vec![(10i128, 3i128), (20, 0)];
    assert!(!pr::is_character_extension(&p, &good, &tampered).unwrap());
    assert!(pr::extensions_agree(&p, &good, &ext, &tampered).is_err());
}

// ===========================================================================
// TFQ-0644 ProtectedCharacterQuotient
// ===========================================================================

/// Points `(a, b)` of a 4 x 4 grid at index `4a + b`; the family is the linear
/// functionals `c1*a + c2*b` with `c1, c2` in `-2..=2`.
fn grid_family() -> Vec<Vec<ExactRat>> {
    let mut family = Vec::new();
    for c1 in -2..=2i128 {
        for c2 in -2..=2i128 {
            family.push(
                (0..16i128)
                    .map(|i| ExactRat::from_int(c1 * (i / 4) + c2 * (i % 4)))
                    .collect(),
            );
        }
    }
    family
}

fn grid_predicate(points: &[(usize, usize)]) -> Vec<bool> {
    (0..16).map(|i| points.contains(&(i / 4, i % 4))).collect()
}

#[test]
fn tfq_0644_closure_contains_predicate_and_has_the_same_annihilator() {
    let family = grid_family();
    let n = grid_predicate(&[(1, 1)]);
    let closure = pr::character_closure(&n, &family).unwrap();
    assert_eq!(closure, grid_predicate(&[(0, 0), (1, 1), (2, 2), (3, 3)]));
    // subgroup_le_doubleAnnihilator
    assert!(pr::predicate_le(&n, &closure).unwrap());
    // character_vanishes_closure_iff
    assert!(pr::vanishes_closure_iff(&n, &closure, &family).unwrap());
    // closing twice changes nothing
    assert_eq!(pr::character_closure(&closure, &family).unwrap(), closure);
    // Every predicate on the grid, against a second family (indicators): the
    // closure over all functions is the predicate itself.
    let indicators = pr::indicator_family(16);
    for points in [vec![], vec![(0, 3)], vec![(1, 1), (2, 0), (3, 3)]] {
        let m = grid_predicate(&points);
        assert_eq!(pr::character_closure(&m, &indicators).unwrap(), m);
        let c = pr::character_closure(&m, &family).unwrap();
        assert!(pr::predicate_le(&m, &c).unwrap());
        assert!(pr::vanishes_closure_iff(&m, &c, &family).unwrap());
    }
}

#[test]
fn tfq_0644_mutation_tampered_closure_fails_the_annihilator_iff() {
    let family = grid_family();
    let n = grid_predicate(&[(1, 1)]);
    let mut too_big = pr::character_closure(&n, &family).unwrap();
    too_big[1] = true; // the point (0, 1) is not killed by a - b
    assert!(!pr::vanishes_closure_iff(&n, &too_big, &family).unwrap());
    let mut too_small = pr::character_closure(&n, &family).unwrap();
    too_small[5] = false; // drop (1, 1) itself
    assert!(!pr::predicate_le(&n, &too_small).unwrap());
    assert!(pr::vanishes_on(&n, &family[0][..3]).is_err());
}

// ===========================================================================
// TFQ-0645 RefinementFactorization
// ===========================================================================

#[test]
fn tfq_0645_surjective_factorization_iff_kernel_condition() {
    let eta = [0usize, 0, 1, 1];
    let sect = [0usize, 2];
    assert!(pr::is_section(&eta, &sect).unwrap());
    let (mut yes, mut no) = (0, 0);
    for f in all_maps(4, 3) {
        let factors: Vec<Vec<i128>> = all_maps(2, 3)
            .into_iter()
            .filter(|g| pr::is_factor(&eta, &f, g).unwrap())
            .collect();
        if pr::respects_kernel(&eta, &f).unwrap() {
            yes += 1;
            // section_factorization: existence and uniqueness
            let g = pr::section_factorization(&eta, &f, &sect).unwrap();
            assert_eq!(factors, vec![g]);
        } else {
            no += 1;
            // separated_fiber_refutes_factorization
            assert!(factors.is_empty());
            assert!(pr::separated_fiber(&eta, &f).unwrap().is_some());
            assert!(pr::section_factorization(&eta, &f, &sect).is_err());
        }
    }
    assert_eq!((yes, no), (9, 72));
}

#[test]
fn tfq_0645_collapsed_bool_identity_does_not_factor() {
    let eta = [0usize, 0];
    let identity = [false, true];
    assert!(!pr::respects_kernel(&eta, &identity).unwrap());
    for g in [[false], [true]] {
        assert!(!pr::is_factor(&eta, &identity, &g).unwrap());
    }
}

fn system(same: &[&[u8]], actions: &[&[usize]]) -> pr::ContextSystem {
    pr::ContextSystem::new(
        same.iter().map(|row| row.iter().map(|&b| b == 1).collect()).collect(),
        actions.iter().map(|a| a.to_vec()).collect(),
    )
    .unwrap()
}

#[test]
fn tfq_0645_contextual_factorization_on_a_two_fibre_refinement() {
    let s = system(
        &[&[1, 1, 0, 0], &[1, 1, 0, 0], &[0, 0, 1, 1], &[0, 0, 1, 1]],
        &[&[2, 3, 0, 1]],
    );
    let t = system(&[&[1, 0], &[0, 1]], &[&[1, 0]]);
    let n = system(&[&[1, 0], &[0, 1]], &[&[1, 0]]);
    let eta = [0usize, 0, 1, 1];
    let f = [1usize, 1, 0, 0];
    let sect = [0usize, 2];
    let g = pr::contextual_factorization(&s, &t, &n, &eta, &f, &sect).unwrap();
    assert_eq!(g, vec![1, 0]);
    assert!(pr::is_context_hom(&t, &n, &g).unwrap());
    // Uniqueness on underlying maps.
    let all: Vec<Vec<usize>> = vec![vec![0, 0], vec![0, 1], vec![1, 0], vec![1, 1]];
    let factors: Vec<&Vec<usize>> = all.iter().filter(|k| pr::is_factor(&eta, &f, k.as_slice()).unwrap()).collect();
    assert_eq!(factors, vec![&g]);
}

#[test]
fn tfq_0645_reflecting_unit_requires_source_congruence() {
    // Every system on a two-point carrier with one context.
    let mut systems = Vec::new();
    for bits in 0..16u8 {
        for a0 in 0..2usize {
            for a1 in 0..2usize {
                let same = vec![
                    vec![bits & 1 != 0, bits & 2 != 0],
                    vec![bits & 4 != 0, bits & 8 != 0],
                ];
                systems.push(pr::ContextSystem::new(same, vec![vec![a0, a1]]).unwrap());
            }
        }
    }
    let maps = [[0usize, 0], [0, 1], [1, 0], [1, 1]];
    let (mut applicable, mut reflection_needed) = (0, 0);
    for s in &systems {
        for t in &systems {
            for eta in &maps {
                if !pr::is_context_hom(s, t, eta).unwrap() || !t.context_congruent() {
                    continue;
                }
                if pr::reflects_profile(s, t, eta).unwrap() {
                    applicable += 1;
                    assert!(s.context_congruent());
                } else if !s.context_congruent() {
                    reflection_needed += 1;
                }
            }
        }
    }
    assert!(applicable > 0);
    // Without reflection the conclusion fails on some instance.
    assert!(reflection_needed > 0);
}

#[test]
fn tfq_0645_mutation_broken_hypotheses_are_refused() {
    let s = system(
        &[&[1, 1, 0, 0], &[1, 1, 0, 0], &[0, 0, 1, 1], &[0, 0, 1, 1]],
        &[&[2, 3, 0, 1]],
    );
    let t = system(&[&[1, 0], &[0, 1]], &[&[1, 0]]);
    let n = system(&[&[1, 0], &[0, 1]], &[&[1, 0]]);
    let eta = [0usize, 0, 1, 1];
    let f = [1usize, 1, 0, 0];
    // A unit that does not reflect profiles: the set-level factor exists but is
    // not a contextual morphism.
    let t_coarse = system(&[&[1, 1], &[1, 1]], &[&[1, 0]]);
    assert!(!pr::reflects_profile(&s, &t_coarse, &eta).unwrap());
    assert_eq!(
        pr::contextual_factorization(&s, &t_coarse, &n, &eta, &f, &[0, 2]),
        Err("unit does not reflect profiles")
    );
    let g = pr::section_factorization(&eta, &f, &[0, 2]).unwrap();
    assert!(!pr::is_context_hom(&t_coarse, &n, &g).unwrap());
    // A map that separates a fibre.
    let f_bad = [1usize, 0, 0, 0];
    assert!(pr::contextual_factorization(&s, &t, &n, &eta, &f_bad, &[0, 2]).is_err());
    // A non-section.
    assert!(pr::section_factorization(&eta, &f, &[0, 1]).is_err());
    // Without surjectivity the factor is not unique.
    let eta_ns = [0usize, 0];
    let f_ns = [1i128, 1];
    assert!(pr::is_factor(&eta_ns, &f_ns, &[1, 0]).unwrap());
    assert!(pr::is_factor(&eta_ns, &f_ns, &[1, 1]).unwrap());
}

// ===========================================================================
// DER-66 / TFQ-0656 FiniteConstraintRepresentation
// ===========================================================================

/// x0 != x1 on scope [0, 1]; x1 = x2 on scope [1, 2]; all domains {0, 1}.
fn chain_network() -> cs::Network {
    cs::Network::new(
        vec![vec![0, 1], vec![0, 1], vec![0, 1]],
        vec![vec![0, 1], vec![1, 2]],
        vec![vec![vec![0, 1], vec![1, 0]], vec![vec![0, 0], vec![1, 1]]],
    )
    .unwrap()
}

fn all_rows2() -> Vec<Vec<cs::Value>> {
    cs::cartesian(&[vec![0, 1], vec![0, 1]], 16).unwrap()
}

#[test]
fn der_66_restriction_and_gluing_are_mutually_inverse_on_compatible_families() {
    let net = chain_network();
    let cover = net.first_cover().unwrap();
    assert_eq!(cover, vec![0, 0, 1]);
    // restrict_compatible, glue_restrict, restrict_local
    for x in cs::cartesian(net.domain(), 64).unwrap() {
        let f = net.restrict(&x).unwrap();
        assert!(net.compatible(&f).unwrap());
        assert_eq!(net.glue(&cover, &f).unwrap(), x);
        if net.global(&x).unwrap() {
            assert!(net.local(&f).unwrap());
        }
    }
    // restrict_glue, glue_global, unique_gluing, zero_defect_iff_compatible
    let mut compatible_count = 0;
    for f in cs::cartesian(&[all_rows2(), all_rows2()], 64).unwrap() {
        let compatible = net.compatible(&f).unwrap();
        assert_eq!(net.zero_defect(&cover, &f).unwrap(), compatible);
        let glued = net.glue(&cover, &f).unwrap();
        let preimages = cs::cartesian(net.domain(), 64)
            .unwrap()
            .into_iter()
            .filter(|x| net.restrict(x).unwrap() == f)
            .count();
        assert!(preimages <= 1);
        if compatible {
            compatible_count += 1;
            assert_eq!(net.restrict(&glued).unwrap(), f);
            assert_eq!(preimages, 1);
            if net.local(&f).unwrap() {
                assert!(net.global(&glued).unwrap());
            }
        } else {
            assert_eq!(preimages, 0);
        }
    }
    assert_eq!(compatible_count, 8);
}

#[test]
fn der_66_solution_iff_certificate_by_exhaustion() {
    let net = chain_network();
    let x = net.find_global(64).unwrap().unwrap();
    assert!(net.global(&x).unwrap());
    let f = net.find_certificate(64).unwrap().unwrap();
    assert!(net.global(&net.glue(&net.first_cover().unwrap(), &f).unwrap()).unwrap());
    // An unsatisfiable variant: x0 != x1, x1 = x2, x0 = x2.
    let unsat = cs::Network::new(
        vec![vec![0, 1], vec![0, 1], vec![0, 1]],
        vec![vec![0, 1], vec![1, 2], vec![0, 2]],
        vec![
            vec![vec![0, 1], vec![1, 0]],
            vec![vec![0, 0], vec![1, 1]],
            vec![vec![0, 0], vec![1, 1]],
        ],
    )
    .unwrap();
    assert_eq!(unsat.find_global(64).unwrap(), None);
    assert_eq!(unsat.find_certificate(64).unwrap(), None);
    // indicator_difference_zero_iff
    for a in 0..3u32 {
        for b in 0..3u32 {
            let zero = (0..3u32).all(|t| cs::indicator(a, t) - cs::indicator(b, t) == 0);
            assert_eq!(zero, a == b);
        }
    }
}

#[test]
fn der_66_mutation_incompatible_or_inadmissible_family_fails() {
    let net = chain_network();
    let cover = net.first_cover().unwrap();
    // Rows disagree on the shared variable x1.
    let clash: cs::Family = vec![vec![0, 1], vec![0, 0]];
    assert!(net.local(&clash).unwrap());
    assert!(!net.compatible(&clash).unwrap());
    assert!(!net.zero_defect(&cover, &clash).unwrap());
    assert_ne!(net.restrict(&net.glue(&cover, &clash).unwrap()).unwrap(), clash);
    // Compatible but not admitted: the glued assignment is not a solution.
    let not_local: cs::Family = vec![vec![0, 0], vec![0, 0]];
    assert!(net.compatible(&not_local).unwrap());
    assert!(!net.local(&not_local).unwrap());
    assert!(!net.global(&net.glue(&cover, &not_local).unwrap()).unwrap());
    // A cover naming a scope that misses the variable is refused.
    assert!(net.glue(&[1, 0, 1], &clash).is_err());
    assert!(cs::Network::new(vec![vec![0]], vec![vec![0, 0]], vec![vec![]]).is_err());
}

#[test]
fn tfq_0656_augmentation_is_faithful_for_an_uncovered_network() {
    // Variable 2 occurs in no scope.
    let net = cs::Network::new(
        vec![vec![0, 1], vec![0, 1], vec![0, 2]],
        vec![vec![0, 1]],
        vec![vec![vec![0, 1], vec![1, 0]]],
    )
    .unwrap();
    assert!(net.first_cover().is_err());
    let aug = net.augment();
    let cover = net.augmented_cover();
    assert_eq!(cover, vec![1, 2, 3]);
    // augmentation_preserves_original_goal, on a box larger than the domains
    for x in cs::cartesian(&[vec![0, 1, 2], vec![0, 1, 2], vec![0, 1, 2]], 64).unwrap() {
        assert_eq!(aug.global(&x).unwrap(), net.global(&x).unwrap());
    }
    // arbitrary_network_faithful
    let f = aug.find_certificate(64).unwrap().unwrap();
    let glued = aug.glue(&cover, &f).unwrap();
    assert!(net.global(&glued).unwrap());
    assert!(net.find_global(64).unwrap().is_some());
}

#[test]
fn tfq_0656_empty_domain_and_empty_relation_refute() {
    // empty_domain_refutes: the empty domain belongs to a variable in no scope.
    let empty_domain = cs::Network::new(
        vec![vec![0, 1], vec![0, 1], vec![]],
        vec![vec![0, 1]],
        vec![vec![vec![0, 1]]],
    )
    .unwrap();
    assert_eq!(empty_domain.find_global(64).unwrap(), None);
    assert_eq!(empty_domain.augment().find_certificate(64).unwrap(), None);
    // cartesian_empty_domain
    assert!(cs::cartesian(&[vec![], vec![1u32, 2]], 64).unwrap().is_empty());
    // empty_relation_refutes
    let empty_relation =
        cs::Network::new(vec![vec![0, 1], vec![0, 1]], vec![vec![0, 1]], vec![vec![]]).unwrap();
    assert_eq!(empty_relation.find_global(64).unwrap(), None);
    assert_eq!(empty_relation.augment().find_certificate(64).unwrap(), None);
}

#[test]
fn tfq_0656_cartesian_join_projection_and_auxiliary_laws() {
    // cartesian_exact
    let rows = vec![vec![0u32, 2], vec![1u32], vec![0u32, 1, 2]];
    let product = cs::cartesian(&rows, 64).unwrap();
    assert_eq!(product.len(), 6);
    for xs in cs::cartesian(&[vec![0u32, 1, 2], vec![0u32, 1, 2], vec![0u32, 1, 2]], 64).unwrap() {
        assert_eq!(product.contains(&xs), cs::choices(&rows, &xs));
    }
    assert!(cs::cartesian(&rows, 5).is_err());
    // projection_join_contains_original and lossless_split_iff_no_spurious
    let universe = cs::cartesian(&[vec![0u32, 1], vec![0u32, 1], vec![0u32, 1]], 64).unwrap();
    let lossy = vec![vec![0u32, 0, 0], vec![1u32, 0, 1]];
    for row in &lossy {
        assert!(cs::joined_projections(&lossy, &[0, 1], &[1, 2], row).unwrap());
    }
    assert_eq!(
        cs::spurious_rows(&lossy, &[0, 1], &[1, 2], &universe).unwrap(),
        vec![vec![0u32, 0, 1], vec![1u32, 0, 0]]
    );
    let lossless = vec![vec![0u32, 0, 0], vec![1u32, 1, 1]];
    assert!(cs::spurious_rows(&lossless, &[0, 1], &[1, 2], &universe).unwrap().is_empty());
    for x in &universe {
        assert_eq!(
            cs::joined_projections(&lossless, &[0, 1], &[1, 2], x).unwrap(),
            lossless.contains(x)
        );
    }
    // auxiliary_forward, auxiliary_backward, auxiliary_roundtrip
    let good = |x: &u32| x % 3 == 0;
    let f = |x: &u32| x + 10;
    for x in 0..9u32 {
        assert_eq!(cs::auxiliary(good, f, &(x, f(&x))), good(&x));
        for y in 0..20u32 {
            if cs::auxiliary(good, f, &(x, y)) {
                assert!(good(&x));
                assert_eq!((x, f(&x)), (x, y));
            }
        }
    }
    // rename_predicate_iff with a value recoding
    let points: Vec<u32> = (0..9).collect();
    assert!(cs::rename_preserves(good, |x| 8 - x, |y| 8 - y, &points).unwrap());
}

#[test]
fn tfq_0656_mutation_bad_recoding_and_tampered_certificate() {
    let good = |x: &u32| x % 3 == 0;
    let points: Vec<u32> = (0..9).collect();
    assert!(cs::rename_preserves(good, |x| x / 2, |y| y * 2, &points).is_err());
    // A certificate of the augmented network with one unary row moved out of
    // its domain is no longer admitted, and its glue is not a solution.
    let net = chain_network();
    let aug = net.augment();
    let cover = net.augmented_cover();
    let mut f = aug.find_certificate(1024).unwrap().unwrap();
    assert!(aug.local(&f).unwrap() && aug.compatible(&f).unwrap());
    let last = f.len() - 1;
    f[last] = vec![7];
    assert!(!aug.local(&f).unwrap());
    assert!(!aug.compatible(&f).unwrap());
    assert!(!net.global(&aug.glue(&cover, &f).unwrap()).unwrap());
}

// ===========================================================================
// DER-67 / TFQ-0662 DyadicPresentation
// ===========================================================================

#[test]
fn der_67_tower_pairing_and_restriction_laws_at_levels_0_to_6() {
    for n in 0..=6u32 {
        let level = dy::DyadicLevel::new(n).unwrap();
        let order = level.order();
        assert!(order > 0);
        assert_eq!(order, dy::pow2(n).unwrap());
        for a in 0..order {
            for b in 0..order {
                assert!(dy::inclusion_addition_holds(level, a, b).unwrap());
            }
        }
        for k in 0..40u128 {
            assert!(dy::restriction_composition_holds(level, k).unwrap());
            for m in 0..40u128 {
                assert!(dy::tower_pairing_holds(level, k, m).unwrap());
                assert!(dy::pairing_restriction_holds(level, k, m).unwrap());
                assert_eq!(level.pairing(k, m).unwrap(), (k * m) % order);
            }
        }
    }
    // The same laws through the 256-bit product at a level beyond u64.
    let high = dy::DyadicLevel::new(100).unwrap();
    let k = (1u128 << 99) + 0x1234_5678_9abc_def1;
    let m = (1u128 << 98) + 0x0fed_cba9_8765_4321;
    assert!(dy::tower_pairing_holds(high, k, m).unwrap());
    assert!(dy::pairing_restriction_holds(high, k + high.order(), m).unwrap());
}

#[test]
fn der_67_restriction_fibers_have_exactly_two_points() {
    for n in 0..=6u32 {
        let level = dy::DyadicLevel::new(n).unwrap();
        let order = level.order();
        for a in 0..order {
            let ext = level.extensions(a).unwrap();
            // extensions_in_carrier, extensions_distinct, lower/upper restricts
            assert!(ext[0] < 2 * order && ext[1] < 2 * order && ext[0] != ext[1]);
            assert_eq!(level.restrict(ext[0]).unwrap(), a);
            assert_eq!(level.restrict(ext[1]).unwrap(), a);
            // restriction_fiber
            let mut fibre = 0;
            for b in 0..2 * order {
                let in_fibre = level.restrict(b).unwrap() == a;
                assert_eq!(in_fibre, level.in_restriction_fiber(a, b).unwrap());
                fibre += usize::from(in_fibre);
            }
            assert_eq!(fibre, 2);
        }
    }
}

#[test]
fn tfq_0662_inclusion_is_injective_and_prefixes_extend_two_ways() {
    let level = dy::DyadicLevel::new(5).unwrap();
    for a in 0..level.order() {
        assert!(level.include(a).unwrap() < 2 * level.order());
        for b in 0..level.order() {
            assert_eq!(level.include(a).unwrap() == level.include(b).unwrap(), a == b);
        }
    }
    // no_unique_adjacent_extension on a coherent prefix
    let prefix = dy::FiniteDualPrefix::new(&[0, 1, 3, 3, 11]).unwrap();
    let next = prefix.next_indices().unwrap();
    assert_eq!(next, [11, 27]);
    for candidate in next {
        let mut longer = prefix.indices().to_vec();
        longer.push(candidate);
        assert!(dy::FiniteDualPrefix::new(&longer).is_ok());
    }
}

#[test]
fn tfq_0662_mutation_incoherent_prefix_and_wrong_fibre_point() {
    assert_eq!(
        dy::FiniteDualPrefix::new(&[0, 1, 2]),
        Err("character indices are not coherent under reduction")
    );
    assert!(dy::FiniteDualPrefix::new(&[1]).is_err());
    assert!(dy::FiniteDualPrefix::new(&[]).is_err());
    let level = dy::DyadicLevel::new(4).unwrap();
    assert!(!level.in_restriction_fiber(3, 4).unwrap());
    assert_ne!(level.restrict(4).unwrap(), 3);
    assert!(level.include(16).is_err());
    assert!(level.restrict(32).is_err());
    assert!(dy::DyadicLevel::new(127).is_err());
    // The tower law is about even points: an odd point at the next level is
    // not twice a pairing in general.
    let up = level.next().unwrap();
    assert_ne!(up.pairing(3, 2 * 5 + 1).unwrap(), 2 * level.pairing(3, 5).unwrap());
}

// ===========================================================================
// TFQ-0663 DyadicCompactOpen
// ===========================================================================

#[test]
fn tfq_0663_dyadic_points_and_denominator_bound() {
    let mut previous = rat(1, 1);
    for n in 0..=20u32 {
        let point = dy::dyadic_point(n).unwrap();
        // dyadic_point_value
        assert_eq!(point.to_pair(), (1, 1u128 << (n + 1)));
        assert!(dy::mem_dyadic_circle(point.to_pair()));
        let value = point.to_exact_rat().unwrap();
        assert_eq!(value, rat(1, 1i128 << (n + 1)));
        assert!(value < previous);
        previous = value;
        // dyadicPoint_tendsto
        for big_n in 0..=n {
            assert!(dy::dyadic_point_denominator_bound(big_n, n).unwrap());
        }
    }
    // mem_dyadicCircle_iff on a box
    for d in 1..=64u128 {
        for k in 0..=64u128 {
            let member = (0..=6u32).any(|n| d == 1u128 << n && k < d);
            assert_eq!(dy::mem_dyadic_circle((k, d)), member);
        }
    }
    assert_eq!(dy::DyadicPoint::new(3, 4).unwrap().to_exact_rat().unwrap(), rat(1, 2));
}

#[test]
fn tfq_0663_mutation_non_dyadic_points_are_rejected() {
    assert!(dy::DyadicPoint::new(3, 8).is_err());
    assert!(!dy::mem_dyadic_circle((1, 6)));
    assert!(!dy::mem_dyadic_circle((4, 4)));
    assert!(!dy::mem_dyadic_circle((0, 0)));
    assert!(dy::dyadic_point_denominator_bound(5, 4).is_err());
}

// ===========================================================================
// TFQ-0658 ComponentCompletion
// ===========================================================================

#[test]
fn tfq_0658_bisection_table_for_two() {
    let b = co::Bracket::new;
    assert_eq!(co::start(2), b(0, 2, 1));
    let rows = [b(0, 2, 1), b(2, 4, 2), b(4, 6, 4), b(10, 12, 8), b(22, 24, 16), b(44, 46, 32), b(90, 92, 64)];
    for pair in rows.windows(2) {
        assert_eq!(pair[0].step(2).unwrap(), pair[1]);
    }
    let sixth = b(0, 2, 1).iter(2, 6).unwrap();
    assert_eq!(sixth, b(90, 92, 64));
    assert_eq!(sixth.mid().unwrap(), 182);
    assert_eq!(sixth.endpoints().unwrap(), (rat(45, 32), rat(23, 16)));
}

#[test]
fn tfq_0658_invariant_width_and_nesting_under_iteration() {
    for a in 0..=20i128 {
        let first = co::start(a);
        // inv_start
        assert!(first.inv(a).unwrap());
        let mut bracket = first;
        for n in 0..12u32 {
            let next = bracket.step(a).unwrap();
            // inv_step / inv_iter
            assert!(next.inv(a).unwrap());
            // width_step / width_iter
            assert_eq!(next.width().unwrap(), first.width().unwrap());
            assert_eq!(next.s, 2 * bracket.s);
            // step_nested
            assert!(2 * bracket.l <= next.l && next.u <= 2 * bracket.u);
            assert_eq!(first.iter(a, n + 1).unwrap(), next);
            // The rational endpoints square to either side of a.
            let (lo, hi) = next.endpoints().unwrap();
            let target = ExactRat::from_int(a);
            assert!(lo.checked_mul(lo).unwrap() <= target && target <= hi.checked_mul(hi).unwrap());
            // mid_close at both endpoints and one interior point
            for x in [next.l, next.u, (next.l + next.u) / 2] {
                assert!(next.mid_close(x).unwrap());
            }
            bracket = next;
        }
    }
    // root_in_bracket for perfect squares
    for r0 in 0..=6i128 {
        let a = r0 * r0;
        for n in 0..10u32 {
            let bracket = co::start(a).iter(a, n).unwrap();
            assert!(bracket.contains_scaled_root(a, r0 * bracket.s).unwrap());
        }
    }
}

#[test]
fn tfq_0658_no_rational_square_root_of_two_on_a_box() {
    assert!(co::rational_sqrt_two_candidates(300).is_empty());
    // sq_mod_two
    for n in 0..200u64 {
        assert_eq!(n * n % 2, n % 2);
    }
}

#[test]
fn tfq_0658_mutation_negative_endpoint_and_swapped_branch() {
    // negative_endpoint_control: without 0 <= l the squares bracket 1 but the
    // root 1 lies outside [-1, -1].
    let negative = co::Bracket::new(-1, -1, 1);
    assert!((-1i128) * -1 <= 1 && 1 <= (-1i128) * -1);
    assert!(!(negative.l <= 1 && 1 <= negative.u));
    assert!(!negative.inv(1).unwrap());
    assert!(negative.contains_scaled_root(1, 1).is_err());
    // Taking the wrong half breaks the invariant at once.
    let b = co::Bracket::new(0, 2, 1);
    assert_eq!(b.step(2).unwrap(), co::Bracket::new(2, 4, 2));
    let swapped = co::Bracket::new(2 * b.l, b.mid().unwrap(), 2 * b.s);
    assert!(!swapped.inv(2).unwrap());
    // A non-root is refused, a point outside is refused, and overflow is refused.
    assert!(co::start(2).contains_scaled_root(2, 1).is_err());
    assert!(b.mid_close(3).is_err());
    assert!(b.iter(2, 80).is_err());
}

// ===========================================================================
// TFQ-0666 DistinctImageCompletion
// ===========================================================================

fn e(n: usize, i: usize) -> co::Vector {
    (0..n).map(|j| ExactRat::from_int(i128::from(i == j))).collect()
}

/// The Lean example: observer q3 = last coordinate, repair line B = span e1,
/// realizable plane R = span(e1, e2); B is contained in R.
fn reverse_inclusion() -> co::DistinctImageProblem {
    co::DistinctImageProblem::new(3, vec![e(3, 0), e(3, 1)], vec![e(3, 0)], vec![e(3, 2)]).unwrap()
}

#[test]
fn tfq_0666_counts_on_the_three_inclusion_examples() {
    // joint_count_on_reverse_inclusion, separate_sum_exceeds_joint...,
    // excess_is_the_visible_realizable_complement
    let facts = reverse_inclusion().analyze().unwrap();
    assert_eq!((facts.dim_r, facts.dim_b, facts.dim_k), (2, 1, 2));
    assert_eq!((facts.dim_rk, facts.dim_kb, facts.dim_t), (2, 1, 1));
    assert_eq!(facts.joint_count, 2);
    assert_eq!(facts.separate_sum, 3);
    assert!(facts.joint_count < facts.separate_sum);
    assert_eq!(facts.separate_sum - facts.joint_count, 1);
    assert_eq!((facts.raw_count, facts.quotient_count, facts.realizable_quotient_count), (2, 1, 1));
    // proper_inclusion_counts: R = span e1 inside B = span(e1, e2)
    let proper =
        co::DistinctImageProblem::new(3, vec![e(3, 0)], vec![e(3, 0), e(3, 1)], vec![e(3, 2)]).unwrap();
    let facts = proper.analyze().unwrap();
    assert_eq!((facts.dim_k, facts.dim_kb, facts.dim_t), (2, 2, 1));
    assert_eq!((facts.joint_count, facts.quotient_count), (1, 0));
    // neither_inclusion_gap: R = span(e1, e3), B = span(e1, e2) in dimension 4
    let neither = co::DistinctImageProblem::new(
        4,
        vec![e(4, 0), e(4, 2)],
        vec![e(4, 0), e(4, 1)],
        vec![e(4, 3)],
    )
    .unwrap();
    let facts = neither.analyze().unwrap();
    assert_eq!((facts.dim_k, facts.dim_kb, facts.dim_t), (3, 2, 1));
    assert_eq!(facts.joint_count, 2);
    assert_eq!(facts.separate_sum, 3);
    // A non-axis-aligned rational instance: K = {x = y}.
    let skew = co::DistinctImageProblem::new(
        3,
        vec![co::int_vector(&[1, 1, 0]), co::int_vector(&[1, 0, 0])],
        vec![vec![rat(2, 3), rat(2, 3), rat(0, 1)]],
        vec![vec![rat(1, 2), rat(-1, 2), rat(0, 1)]],
    )
    .unwrap();
    let facts = skew.analyze().unwrap();
    assert_eq!((facts.dim_r, facts.dim_b, facts.dim_k), (2, 1, 2));
    assert_eq!((facts.dim_rk, facts.dim_kb, facts.dim_t), (1, 1, 1));
    assert_eq!((facts.joint_count, facts.separate_sum), (2, 2));
}

#[test]
fn tfq_0666_raw_pair_and_quotient_row_on_the_lean_example() {
    let problem = reverse_inclusion();
    let raw_pair = vec![e(3, 0), e(3, 1)];
    let quotient_row = vec![e(3, 1)];
    // both_rows_leave_only_zero
    assert!(problem.joint_kernel(&raw_pair).unwrap().is_empty());
    assert!(problem.raw_holds(&raw_pair).unwrap());
    assert!(problem.quotient_holds(&raw_pair).unwrap());
    // quotient_row_kernel_lies_in_repair
    assert_eq!(problem.joint_kernel(&quotient_row).unwrap(), vec![e(3, 0)]);
    assert!(problem.quotient_holds(&quotient_row).unwrap());
    assert!(problem.realizable_quotient_holds(&quotient_row).unwrap());
    // quotient_row_hides_realizable_defect: (1, 0, 0) is nonzero and invisible
    let defect = e(3, 0);
    assert_eq!(co::report(&[e(3, 2)], &defect).unwrap(), vec![rat(0, 1)]);
    assert_eq!(co::report(&quotient_row, &defect).unwrap(), vec![rat(0, 1)]);
    assert!(!problem.raw_holds(&quotient_row).unwrap());
    // annihilator_of_repair_line and every_repair_annihilator_misses_e1
    for a in -2..=2i128 {
        for b in -2..=2i128 {
            for c in -2..=2i128 {
                let row = co::int_vector(&[a, b, c]);
                assert_eq!(problem.annihilates_repair(&row).unwrap(), a == 0);
                if a == 0 {
                    assert_eq!(co::report(&[row], &defect).unwrap(), vec![rat(0, 1)]);
                }
            }
        }
    }
    // full_space_repair_is_quotient_trivial: B = V needs no quotient row.
    let full =
        co::DistinctImageProblem::new(3, vec![e(3, 0)], vec![e(3, 0), e(3, 1), e(3, 2)], vec![e(3, 2)])
            .unwrap();
    assert!(full.quotient_holds(&[]).unwrap());
    assert_eq!(full.analyze().unwrap().quotient_count, 0);
}

#[test]
fn tfq_0666_mutation_wrong_row_and_wrong_shape() {
    let problem = reverse_inclusion();
    // The first coordinate instead of the second leaves e2 hidden, outside B.
    let wrong_row = vec![e(3, 0)];
    assert!(!problem.quotient_holds(&wrong_row).unwrap());
    assert!(!problem.raw_holds(&wrong_row).unwrap());
    // One row of the raw pair is not enough.
    assert!(!problem.raw_holds(&[e(3, 0)]).unwrap());
    assert!(!problem.raw_holds(&[]).unwrap());
    // Shape errors are refused.
    assert!(problem.joint_kernel(&[e(4, 0)]).is_err());
    assert!(co::DistinctImageProblem::new(3, vec![e(2, 0)], vec![], vec![]).is_err());
    assert!(co::DistinctImageProblem::new(0, vec![], vec![], vec![]).is_err());
}

// ===========================================================================
// DER-163 CompletionRelativeObstruction
// ===========================================================================

#[test]
fn der_163_every_stage_is_solvable_and_stages_are_compatible() {
    for n in 0..=100u32 {
        let x = co::thread_x(n).unwrap();
        // x_eq_neg_sum
        assert_eq!(x, -co::geo_sum(n).unwrap());
        // thread_identity
        assert!(co::thread_identity_holds(n).unwrap());
        // stage_solvable
        assert!(co::solves_stage(x, n).unwrap());
        // stage_compatible
        assert!(co::stage_compatible(n).unwrap());
    }
    assert_eq!(
        (0..7).map(|n| co::thread_x(n).unwrap()).collect::<Vec<_>>(),
        vec![0, -1, 1, -3, 5, -11, 21]
    );
}

#[test]
fn der_163_no_integer_solves_every_stage() {
    for z in -2000..=2000i128 {
        let n = co::first_failing_stage(z).unwrap();
        assert!(!co::solves_stage(z, n).unwrap());
        for lower in 0..n {
            assert!(co::solves_stage(z, lower).unwrap());
        }
        // The proof's bound: 3 z + 1 is nonzero, so its 2-power divisors are bounded.
        assert!(n >= 1 && (1i128 << (n - 1)) <= (3 * z + 1).abs());
    }
    // The stage-n solution itself fails at the next stage: 3 x(n) + 1 = (-2)^n.
    for n in 0..=60u32 {
        assert_eq!(co::first_failing_stage(co::thread_x(n).unwrap()).unwrap(), n + 1);
    }
    // shifted_equation_has_solution: 3 z + 3 at z = -1
    for n in 0..=100u32 {
        assert!(co::solves_shifted_stage(-1, n).unwrap());
    }
}

#[test]
fn der_163_stage_factors_iff_no_collision_on_fin_four() {
    let states = [0u64, 1, 2, 3];
    let parity = |s: &u64| s % 2;
    // small_descent_stage_zero
    assert_eq!(co::stage_collision(&states, |s| *s, parity), None);
    assert!(co::decoder_agrees_on(&states, |s| *s, parity, 0));
    // small_descent_stage_one
    assert_eq!(co::stage_collision(&states, |s| s / 2, parity), Some((0, 1)));
    assert!(!co::decoder_agrees_on(&states, |s| s / 2, parity, 0));
    // all_stages_collide_not_descent, in the bounded form
    let halves = |_: u32, s: &u64| s / 2;
    assert!(co::moving_witnesses(&states, 8, halves, parity).iter().all(|w| w.is_some()));
    assert!(!co::desc_below(&states, 8, halves, parity, 0));
    // stage_factors_iff and moving_witness_below for every defect into {0, 1}
    // and every stage map in a small family.
    let stage_maps: [fn(&u64) -> u64; 4] = [|s| *s, |s| s / 2, |s| s % 2, |_| 0];
    for defect in all_maps(4, 2) {
        let d = |s: &u64| defect[*s as usize];
        for p in stage_maps {
            let exists_decoder = all_maps(4, 2)
                .iter()
                .any(|dec| states.iter().all(|s| d(s) == dec[p(s) as usize]));
            assert_eq!(exists_decoder, co::stage_collision(&states, p, d).is_none());
            assert_eq!(exists_decoder, co::decoder_agrees_on(&states, p, d, 0));
        }
        let proj = |i: u32, s: &u64| stage_maps[i as usize](s);
        let witnesses = co::moving_witnesses(&states, 4, proj, d);
        assert_eq!(!co::desc_below(&states, 4, proj, d, 0), witnesses.iter().all(|w| w.is_some()));
    }
}

#[test]
fn der_163_mutation_perturbed_thread_and_incomplete_list() {
    // A perturbed thread value no longer solves its stage.
    for n in 1..=60u32 {
        assert!(!co::solves_stage(co::thread_x(n).unwrap() + 1, n).unwrap());
    }
    // The shifted equation is solved by -1 only: 0 already fails at stage 1.
    assert!(!co::solves_shifted_stage(0, 1).unwrap());
    // incomplete_list_needs_complete: on the list [0] there is no collision and
    // the search decoder agrees, yet on the carrier {0, 1} the stage collides.
    let constant = |_: &u64| 0u64;
    let identity = |s: &u64| *s;
    assert_eq!(co::stage_collision(&[0u64], constant, identity), None);
    assert!(co::decoder_agrees_on(&[0u64], constant, identity, 0));
    assert_eq!(co::stage_collision(&[0u64, 1], constant, identity), Some((0, 1)));
    assert!(!co::decoder_agrees_on(&[0u64, 1], constant, identity, 0));
    // One collision-free stage restores descent.
    let states = [0u64, 1, 2, 3];
    let mixed = |i: u32, s: &u64| if i == 3 { *s } else { s / 2 };
    let witnesses = co::moving_witnesses(&states, 5, mixed, |s| s % 2);
    assert_eq!(witnesses[3], None);
    assert!(co::desc_below(&states, 5, mixed, |s| s % 2, 0));
    assert!(co::thread_x(200).is_err());
}

// ===========================================================================
// DER-174 FiniteCyclicDuality
// ===========================================================================

#[test]
fn der_174_pairing_laws_and_index_bijection_for_cyclic_groups() {
    for n in 1..=12u128 {
        for k in 0..2 * n {
            for x in 0..2 * n {
                let p = ch::pair(n, k, x).unwrap();
                assert!(p < n);
                assert_eq!(p, ch::pair(n, x, k).unwrap());
                assert_eq!(p, ch::pair(n, k % n, x).unwrap());
                assert_eq!(p, ch::pair(n, k, x % n).unwrap());
                for k2 in 0..n {
                    let sum = (p + ch::pair(n, k2, x).unwrap()) % n;
                    assert_eq!(ch::pair(n, k + k2, x).unwrap(), sum);
                    assert_eq!(ch::pair(n, x, k + k2).unwrap(), sum);
                }
            }
            assert_eq!(ch::pair(n, k, 1).unwrap(), k % n);
            assert_eq!(ch::pair(n, k, n).unwrap(), 0);
            // nondegenerate
            assert_eq!(ch::pairs_trivially(n, k).unwrap(), k % n == 0);
        }
        // ofIndex gives characters; character_is_index; index_injective
        let tables: Vec<Vec<u128>> = (0..n).map(|k| ch::of_index(n, k).unwrap()).collect();
        for (k, table) in tables.iter().enumerate() {
            assert!(ch::is_character(n, table).unwrap());
            assert_eq!(ch::character_index(n, table).unwrap(), k as u128);
            assert_eq!(tables.iter().filter(|other| *other == table).count(), 1);
        }
        // points_separated
        for x in 0..n {
            for y in 0..n {
                assert_eq!(ch::separating_index(n, x, y).unwrap().is_some(), x != y);
            }
        }
    }
}

#[test]
fn der_174_every_additive_table_on_z8_is_an_index_pairing() {
    // A character is determined by its value at 1 (Character.eq_pair): among
    // all 4^4 tables on Z/4 the additive ones are exactly the four index
    // pairings, and on Z/8 each table x -> a*x is the pairing of index a.
    let mut count4 = 0;
    for table in all_maps(4, 4) {
        let table: Vec<u128> = table.iter().map(|&v| v as u128).collect();
        if ch::is_character(4, &table).unwrap() {
            count4 += 1;
            let k = ch::character_index(4, &table).unwrap();
            assert_eq!(ch::of_index(4, k).unwrap(), table);
        }
    }
    assert_eq!(count4, 4);
    let mut count8 = 0;
    for a in 0..8u128 {
        let table: Vec<u128> = (0..8u128).map(|x| (a * x) % 8).collect();
        assert!(ch::is_character(8, &table).unwrap());
        assert_eq!(ch::character_index(8, &table).unwrap(), a);
        count8 += 1;
    }
    assert_eq!(count8, 8);
}

#[test]
fn der_174_two_dimensional_characters_correspond_to_bounded_index_pairs() {
    for (n1, n2) in [(2u128, 4u128), (3, 4), (4, 6), (2, 2)] {
        let modulus = n1 * n2;
        let mut tables = Vec::new();
        for k1 in 0..n1 {
            for k2 in 0..n2 {
                let table = ch::of_index2(n1, n2, (k1, k2)).unwrap();
                assert!(ch::is_character2(n1, n2, &table).unwrap());
                // character2_is_bounded_pairing
                assert_eq!(ch::character2_index(n1, n2, &table).unwrap(), (k1, k2));
                // pair2_axis1, pair2_axis2
                assert_eq!(ch::pair2(n1, n2, (k1, k2), (1, 0)).unwrap(), k1 * n2 % modulus);
                assert_eq!(ch::pair2(n1, n2, (k1, k2), (0, 1)).unwrap(), k2 * n1 % modulus);
                // pair2_mod, pair2_symm
                for x1 in 0..n1 {
                    for x2 in 0..n2 {
                        let v = ch::pair2(n1, n2, (k1, k2), (x1, x2)).unwrap();
                        assert_eq!(v, ch::pair2(n1, n2, (k1 + n1, k2 + 3 * n2), (x1, x2)).unwrap());
                        assert_eq!(v, ch::pair2(n1, n2, (x1, x2), (k1, k2)).unwrap());
                    }
                }
                // nondegenerate2
                let trivial = table.iter().flatten().all(|&v| v == 0);
                assert_eq!(trivial, k1 == 0 && k2 == 0);
                tables.push(table);
            }
        }
        // index2_injective / points_separated2
        for (i, a) in tables.iter().enumerate() {
            for (j, b) in tables.iter().enumerate() {
                assert_eq!(a == b, i == j);
            }
        }
        // character2_is_pairing with split_axes and period_forces_multiple: the
        // additive maps with axis values (a, b) kill the periods exactly when
        // N2 | a and N1 | b, and there are N1 * N2 of them.
        let mut characters = 0u128;
        for a in 0..modulus {
            for b in 0..modulus {
                let table: Vec<Vec<u128>> = (0..n1)
                    .map(|x1| (0..n2).map(|x2| (a * x1 + b * x2) % modulus).collect())
                    .collect();
                let is_char = ch::is_character2(n1, n2, &table).unwrap();
                assert_eq!(is_char, a % n2 == 0 && b % n1 == 0);
                if is_char {
                    characters += 1;
                    assert!(tables.contains(&table));
                }
            }
        }
        assert_eq!(characters, modulus);
    }
}

#[test]
fn der_174_mutation_perturbed_table_is_not_a_character() {
    let mut table = ch::of_index(8, 3).unwrap();
    table[5] = (table[5] + 1) % 8;
    assert!(!ch::is_character(8, &table).unwrap());
    assert!(ch::character_index(8, &table).is_err());
    let mut table2 = ch::of_index2(2, 4, (1, 3)).unwrap();
    table2[1][2] = (table2[1][2] + 1) % 8;
    assert!(!ch::is_character2(2, 4, &table2).unwrap());
    assert!(ch::character2_index(2, 4, &table2).is_err());
    assert!(ch::pair(0, 1, 1).is_err());
    assert!(ch::is_character(8, &[0, 1, 2]).is_err());
    // Equal points are not separated.
    assert_eq!(ch::separating_index(8, 5, 5).unwrap(), None);
}

// ===========================================================================
// DER-175 CharacterOrthogonality
// ===========================================================================

fn crat(level: u32, n: i128, d: i128) -> ch::Cyclotomic {
    ch::Cyclotomic::rational(level, rat(n, d)).unwrap()
}

#[test]
fn der_175_orthogonality_sums_over_z8_in_the_eighth_cyclotomic_field() {
    let zeta = ch::Cyclotomic::root(3).unwrap();
    assert!(ch::is_primitive_root(&zeta, 8).unwrap());
    let zero = crat(3, 0, 1);
    let one = crat(3, 1, 1);
    let eight = crat(3, 8, 1);
    let inv = crat(3, 1, 8);
    let characters: Vec<Vec<ch::Cyclotomic>> =
        (0..8).map(|k| ch::freq_character(&zeta, 8, k).unwrap()).collect();
    for (k, chi) in characters.iter().enumerate() {
        assert!(ch::is_scalar_character(chi).unwrap());
        let sum = ch::sum_values(&zero, chi).unwrap();
        // translate
        for y in 0..8 {
            assert_eq!(ch::translated_sum(chi, y).unwrap(), sum);
        }
        if k == 0 {
            // trivial_sum, normalized_trivial
            assert_eq!(sum, eight);
            assert_eq!(ch::ones_sum(&one, 8).unwrap(), eight);
            assert_eq!(ch::normalized_sum(&inv, chi).unwrap(), one);
            assert!(ch::nontrivial_sum(chi).is_err());
        } else {
            // nontrivial_sum_zero, normalized_nontrivial
            let witness = ch::nontrivial_sum(chi).unwrap();
            assert!(!chi[witness.y].is_one());
            assert!(witness.product.is_zero());
            assert_eq!(witness.sum, zero);
            assert_eq!(sum, zero);
            assert_eq!(ch::normalized_sum(&inv, chi).unwrap(), zero);
        }
    }
    // Pairwise form sum_x chi_k(x) * chi_{-m}(x) = 8 [k = m]. Lean does not
    // state it; it is the single-character statement for the product character.
    for k in 0..8usize {
        for m in 0..8usize {
            let conj = &characters[(8 - m) % 8];
            let products: Vec<ch::Cyclotomic> = characters[k]
                .iter()
                .zip(conj)
                .map(|(a, b)| a.s_mul(b).unwrap())
                .collect();
            let expected = if k == m { eight.clone() } else { zero.clone() };
            assert_eq!(ch::sum_values(&zero, &products).unwrap(), expected);
        }
    }
}

#[test]
fn der_175_integer_and_gaussian_fixtures() {
    // signChar and sign_character_sum_zero
    let sign = ch::sign_character();
    assert!(ch::is_scalar_character(&sign).unwrap());
    let witness = ch::nontrivial_sum(&sign).unwrap();
    assert_eq!((witness.y, witness.sum, witness.product), (1, ch::IntScalar(0), ch::IntScalar(0)));
    // gaussian_z4_sums: 4, 0, 0, 0
    let expected = [ch::Gaussian(4, 0), ch::Gaussian(0, 0), ch::Gaussian(0, 0), ch::Gaussian(0, 0)];
    for k in 0..4u64 {
        let chi = ch::gaussian_z4_character(k).unwrap();
        assert!(ch::is_scalar_character(&chi).unwrap());
        assert_eq!(ch::sum_values(&ch::Gaussian(0, 0), &chi).unwrap(), expected[k as usize]);
    }
    assert!(ch::is_primitive_root(&ch::Gaussian(0, 1), 4).unwrap());
}

#[test]
fn der_175_mutation_group_ring_negative_control() {
    // group_ring_cancellation_fails: every hypothesis except NoZeroDivisors.
    let regular = ch::regular_character();
    assert!(ch::is_scalar_character(&regular).unwrap());
    assert!(!regular[1].is_one());
    let witness = ch::nontrivial_sum(&regular).unwrap();
    assert_eq!(witness.sum, ch::GroupRingC2(1, 1));
    assert!(!witness.sum.is_zero());
    assert!(witness.product.is_zero());
    let (a, b) = (ch::GroupRingC2(1, -1), ch::GroupRingC2(1, 1));
    assert!(!a.is_zero() && !b.is_zero() && a.s_mul(&b).unwrap().is_zero());
}

#[test]
fn der_175_mutation_broken_character_and_false_inverse() {
    let zeta = ch::Cyclotomic::root(3).unwrap();
    let mut chi = ch::freq_character(&zeta, 8, 3).unwrap();
    chi[5] = chi[5].s_neg().unwrap();
    assert!(!ch::is_scalar_character(&chi).unwrap());
    assert!(ch::nontrivial_sum(&chi).is_err());
    // The perturbed table does not sum to zero.
    assert!(!ch::sum_values(&crat(3, 0, 1), &chi).unwrap().is_zero());
    // normalized_trivial needs a true inverse of N ones.
    let good = ch::freq_character(&zeta, 8, 0).unwrap();
    assert!(ch::normalized_sum(&crat(3, 1, 4), &good).is_err());
    // Elements of different levels do not multiply.
    assert!(zeta.s_mul(&ch::Cyclotomic::root(2).unwrap()).is_err());
    assert!(ch::IntScalar(i128::MAX).s_add(&ch::IntScalar(1)).is_err());
}

// ===========================================================================
// DER-176 DyadicCharacterStabilization
// ===========================================================================

#[test]
fn der_176_normalized_sums_equal_the_indicator_at_every_level_above_the_frequency() {
    for level in 0..=6u32 {
        let n = 1i128 << level;
        let zeta = ch::Cyclotomic::root(level).unwrap();
        assert!(ch::is_primitive_root(&zeta, n as u64).unwrap());
        for k in (1 - n)..n {
            // normalized_alias_free / dyadic_normalized_stabilization
            let expected = crat(level, i128::from(k == 0), 1);
            assert_eq!(ch::dyadic_normalized_sum(level, k).unwrap(), expected);
            // alias_free / dyadic_stabilization (unnormalized)
            let sum = ch::freq_sum(&zeta, n as u64, k).unwrap();
            assert_eq!(sum, ch::alias_free_value(&crat(level, 1, 1), n as u64, k).unwrap());
            // freq_trivial_iff and expo_zero_iff
            let chi = ch::freq_character(&zeta, n as u64, k).unwrap();
            assert_eq!(chi.iter().all(|v| v.is_one()), k % n == 0);
            assert_eq!(ch::expo(n as u64, k).unwrap() == 0, k % n == 0);
            assert!(ch::expo(n as u64, k).unwrap() < n as u64);
        }
    }
}

#[test]
fn der_176_stabilization_from_the_first_level_above_the_frequency() {
    for k in -9..=9i128 {
        let first = ch::first_alias_free_level(k).unwrap();
        assert!(k.abs() < (1i128 << first));
        assert!(first == 0 || k.abs() >= (1i128 << (first - 1)));
        for level in first..=7u32 {
            // The normalized value is the same rational number at every level.
            let value = ch::dyadic_normalized_sum(level, k).unwrap();
            assert_eq!(value.coeffs()[0], rat(i128::from(k == 0), 1));
            assert!(value.coeffs()[1..].iter().all(|c| *c == rat(0, 1)));
        }
    }
    // The unnormalized k = 0 sum is 2^n ones and grows with n.
    for level in 0..=7u32 {
        let n = 1u64 << level;
        let sum = ch::freq_sum(&ch::Cyclotomic::root(level).unwrap(), n, 0).unwrap();
        assert_eq!(sum, crat(level, i128::from(n), 1));
    }
    // freq_sum_multiple / freq_sum_nonmultiple without the bound |k| < N
    let zeta = ch::Cyclotomic::root(3).unwrap();
    for k in -40..=40i128 {
        let expected = if k % 8 == 0 { crat(3, 8, 1) } else { crat(3, 0, 1) };
        assert_eq!(ch::freq_sum(&zeta, 8, k).unwrap(), expected);
    }
}

#[test]
fn der_176_laurent_polynomials_sum_to_their_constant_coefficient() {
    let level = 3u32;
    let zeta = ch::Cyclotomic::root(level).unwrap();
    let terms = vec![
        (0i128, crat(level, 2, 1)),
        (1, crat(level, 3, 1)),
        (-2, crat(level, 1, 2)),
        (0, crat(level, -1, 3)),
        (3, zeta.clone()),
        (-7, crat(level, 5, 1)),
    ];
    let zero = crat(level, 0, 1);
    let constant = ch::const_coeff(&zero, &terms).unwrap();
    assert_eq!(constant, crat(level, 5, 3));
    let values = ch::poly_at(&zeta, 8, &terms).unwrap();
    // poly_sum / dyadic_polynomial_stabilization
    let sum = ch::sum_values(&zero, &values).unwrap();
    assert_eq!(sum, constant.s_mul(&crat(level, 8, 1)).unwrap());
    // dyadic_polynomial_normalized
    assert_eq!(ch::normalized_sum(&crat(level, 1, 8), &values).unwrap(), constant);
}

#[test]
fn der_176_integer_fixtures_and_fourth_roots() {
    // neg_one_primitive and int_level_one_sums
    let minus_one = ch::IntScalar(-1);
    assert!(ch::is_primitive_root(&minus_one, 2).unwrap());
    assert_eq!(ch::freq_sum(&minus_one, 2, 1).unwrap(), ch::IntScalar(0));
    assert_eq!(ch::freq_sum(&minus_one, 2, 0).unwrap(), ch::IntScalar(2));
    assert!(ch::is_primitive_root(&ch::IntScalar(1), 1).unwrap());
    // no_integer_fourth_root / no_integer_dyadic_root on a box of integers
    for z in -30..=30i128 {
        for n in [4u64, 8, 16] {
            assert!(!ch::is_primitive_root(&ch::IntScalar(z), n).unwrap());
        }
    }
    // fourth_root_of_dyadic: zeta^(2^m) is a primitive fourth root at level m + 2
    for m in 0..=4u32 {
        let zeta = ch::Cyclotomic::root(m + 2).unwrap();
        let fourth = ch::pow(&zeta, 1u64 << m).unwrap();
        assert!(ch::is_primitive_root(&fourth, 4).unwrap());
    }
    // pow_add, pow_mul, pow_mod on the eighth root
    let zeta = ch::Cyclotomic::root(3).unwrap();
    for a in 0..12u64 {
        for b in 0..12u64 {
            let lhs = ch::pow(&zeta, a + b).unwrap();
            assert_eq!(lhs, ch::pow(&zeta, a).unwrap().s_mul(&ch::pow(&zeta, b).unwrap()).unwrap());
            assert_eq!(ch::pow(&zeta, a * b).unwrap(), ch::pow(&ch::pow(&zeta, a).unwrap(), b).unwrap());
        }
        assert_eq!(ch::pow(&zeta, a).unwrap(), ch::pow(&zeta, a % 8).unwrap());
        assert_eq!(ch::pow(&zeta, a).unwrap(), ch::Cyclotomic::root_power(3, u128::from(a)).unwrap());
    }
}

#[test]
fn der_176_mutation_aliasing_below_the_frequency_and_non_primitive_root() {
    // Dropping |k| < 2^n: the frequency k = 2^n is not zero, but its normalized
    // level-n sum is one.
    for level in 0..=6u32 {
        for k in [1i128 << level, -(1i128 << level), 3 * (1i128 << level)] {
            assert_ne!(k, 0);
            assert_eq!(ch::dyadic_normalized_sum(level, k).unwrap(), crat(level, 1, 1));
        }
    }
    // A polynomial with a frequency at or above the level aliases.
    let level = 1u32;
    let zeta = ch::Cyclotomic::root(level).unwrap();
    let terms = vec![(0i128, crat(level, 2, 1)), (-2, crat(level, 1, 2))];
    let zero = crat(level, 0, 1);
    let sum = ch::sum_values(&zero, &ch::poly_at(&zeta, 2, &terms).unwrap()).unwrap();
    let claimed = ch::const_coeff(&zero, &terms).unwrap().s_mul(&crat(level, 2, 1)).unwrap();
    assert_ne!(sum, claimed);
    assert_eq!(sum, crat(level, 5, 1));
    // A non-primitive root is refused: zeta^2 has order 4, not 8.
    let eighth = ch::Cyclotomic::root(3).unwrap();
    let square = ch::pow(&eighth, 2).unwrap();
    assert!(!ch::is_primitive_root(&square, 8).unwrap());
    assert!(ch::freq_character(&square, 8, 1).is_err());
    assert!(ch::freq_sum(&ch::IntScalar(1), 2, 1).is_err());
    assert!(ch::Cyclotomic::root(11).is_err());
}

// ===========================================================================
// DER-177 DyadicDualThreads
// ===========================================================================

#[test]
fn der_177_inverse_of_three_thread_is_compatible_across_levels_1_to_20() {
    assert_eq!(
        (0..=8).map(|n| ch::third(n).unwrap()).collect::<Vec<_>>(),
        vec![0, 1, 3, 3, 11, 11, 43, 43, 171]
    );
    for n in 1..=20u32 {
        let t = ch::third(n).unwrap();
        // third_spec
        assert!(t < (1u128 << n));
        assert_eq!((3 * t) % (1u128 << n), 1);
        assert!(ch::is_inverse_of_three(t, n).unwrap());
        // thirdThread.compat
        assert_eq!(ch::third(n + 1).unwrap() % (1u128 << n), t);
    }
    // The same through the largest supported level.
    for n in 0..ch::MAX_THREAD_LEVEL {
        assert!(ch::is_inverse_of_three(ch::third(n).unwrap(), n).unwrap());
        assert_eq!(ch::third(n + 1).unwrap() % dy::pow2(n).unwrap(), ch::third(n).unwrap());
    }
    let prefix = ch::thread_prefix(21, ch::third).unwrap();
    assert!(dy::FiniteDualPrefix::new(&prefix).is_ok());
}

#[test]
fn der_177_integer_threads_are_threads_and_restriction_is_reduction() {
    // intThread: bounds and compatibility, negative integers included.
    for m in -60..=60i128 {
        let prefix = ch::thread_prefix(21, |n| ch::int_thread(m, n)).unwrap();
        assert!(dy::FiniteDualPrefix::new(&prefix).is_ok());
        for n in 0..20u32 {
            assert_eq!(ch::int_thread(m, n + 1).unwrap() % (1u128 << n), ch::int_thread(m, n).unwrap());
        }
    }
    for n in 0..=20u32 {
        assert_eq!(ch::int_thread(-1, n).unwrap(), (1u128 << n) - 1);
    }
    // restriction_is_reduction
    for n in 0..=8u32 {
        for k in 0..40u128 {
            for m in 0..40u128 {
                assert!(ch::restriction_is_reduction_holds(n, k, m).unwrap());
            }
        }
    }
}

#[test]
fn der_177_inverse_of_three_thread_is_the_thread_of_no_integer() {
    // third_thread_not_integer on a box, with the level where each integer
    // leaves the thread: one more than the 2-adic valuation of 3 m - 1.
    for m in -5000..=5000i128 {
        let level = ch::first_level_off_third(m).unwrap().expect("an integer left the thread");
        let defect = 3 * m - 1;
        assert_ne!(defect, 0);
        assert_eq!(level, defect.trailing_zeros() + 1);
        for n in 0..level {
            assert_eq!(ch::int_thread(m, n).unwrap(), ch::third(n).unwrap());
        }
    }
    // prefix_agrees_with_natural / third_prefix_is_natural: every finite prefix
    // is the prefix of a natural number, which then leaves the thread later.
    for n in 0..=40u32 {
        let prefix = ch::thread_prefix(n + 1, ch::third).unwrap();
        assert!(ch::prefix_agrees_with_natural(&prefix).unwrap());
        let natural = ch::third(n).unwrap() as i128;
        for j in 0..=n {
            assert_eq!(ch::int_thread(natural, j).unwrap(), ch::third(j).unwrap());
        }
        let leaves = ch::first_level_off_third(natural).unwrap().unwrap();
        assert!(leaves > n);
    }
}

#[test]
fn der_177_stage_solutions_of_der_163_are_the_negated_thread() {
    // Rust-side cross-check, not a Lean theorem: DER-163 solves 3 z + 1 = 0
    // stage by stage, so -x(n) is the inverse of three mod 2^n.
    for n in 0..=100u32 {
        let x = co::thread_x(n).unwrap();
        assert_eq!(ch::int_thread(-x, n).unwrap(), ch::third(n).unwrap());
    }
}

#[test]
fn der_177_mutation_other_fibre_point_and_incoherent_prefix() {
    // The other point of the restriction fibre is coherent but is not an
    // inverse of three.
    for n in 2..=20u32 {
        let other = ch::third(n).unwrap() ^ (1u128 << (n - 1));
        assert_eq!(other % (1u128 << (n - 1)), ch::third(n - 1).unwrap());
        assert!(!ch::is_inverse_of_three(other, n).unwrap());
    }
    // A prefix with one entry shifted is not a thread prefix.
    let mut prefix = ch::thread_prefix(12, ch::third).unwrap();
    prefix[7] += 1;
    assert!(dy::FiniteDualPrefix::new(&prefix).is_err());
    assert!(ch::prefix_agrees_with_natural(&prefix).is_err());
    // Out-of-range values and levels are refused or rejected.
    assert!(!ch::is_inverse_of_three(1u128 << 5, 5).unwrap());
    assert!(ch::third(ch::MAX_THREAD_LEVEL + 1).is_err());
    // The integer 1/3 does not exist: 3 m = 1 has no solution on the box, which
    // is why every integer leaves the thread.
    assert!((-5000..=5000i128).all(|m| 3 * m != 1));
}
