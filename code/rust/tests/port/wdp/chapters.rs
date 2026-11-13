//! Ports of test_canonical_chapters_{01_to_05,06_to_11,12_to_17,18_to_22}_unit.py and
//! test_canonical_chapters_pipeline.py.
use std::collections::{BTreeMap, BTreeSet};

use omega_codex_kernels::wdp::canonical_chapters::*;
use omega_codex_kernels::wdp::chapters::*;
use omega_codex_kernels::wdp::cochains::FiniteComplex;
use omega_codex_kernels::wdp::core_types::{rat, rint, GaussianRational, Matrix, Rat, RefusalCode, Value};
use omega_codex_kernels::wdp::obstruction::exact_quotient_l1;

fn m(rows: &[&[i64]]) -> Matrix {
    rows.iter().map(|r| r.iter().map(|&x| rint(x)).collect()).collect()
}

fn smap(p: &[(&str, &str)]) -> BTreeMap<String, String> {
    p.iter().map(|(a, b)| ((*a).to_owned(), (*b).to_owned())).collect()
}

fn ok(r: &ChapterReport) {
    assert_eq!(r.get("authority_effect"), Some(&Value::from("None")));
}

#[test]
fn ch01_census_matches_enumeration() {
    for n in 1..=3u32 {
        let rels = enumerate_pointed_relations(n as i64).unwrap();
        let cf = closed_form_pointed_census(n);
        let count = |f: &dyn Fn(&PointedRelation) -> bool| rels.iter().filter(|r| f(r)).count();
        assert_eq!(rels.len().to_string(), cf.total.to_string());
        let rel = count(&|r| check_pointed_relation_predicates(r).is_related);
        assert_eq!(rel.to_string(), cf.related.to_string());
        let dist = count(&|r| r.a != r.b);
        assert_eq!(dist.to_string(), cf.distinct.to_string());
        let ri = count(&|r| {
            let p = check_pointed_relation_predicates(r);
            p.is_related && p.is_irreflexive
        });
        assert_eq!(ri.to_string(), cf.related_irreflexive.to_string());
        let rie = count(&|r| {
            let p = check_pointed_relation_predicates(r);
            p.is_related && p.is_irreflexive && !p.is_distinct
        });
        assert_eq!(rie, 0);
    }
    // The Python closed form gave 8 here; enumeration gives 4.
    assert_eq!(closed_form_pointed_census(2).related_irreflexive.to_string(), "4");
    assert!(enumerate_pointed_relations(4).is_err());
    ok(&evaluate_ch01().unwrap());
}

#[test]
fn ch02_role_isolation_and_python_digest() {
    let payload: BTreeMap<String, Value> = [("k".to_owned(), Value::from("v"))].into_iter().collect();
    let tok = create_typed_witness(WitnessRole::Registration, "tag_0", payload).unwrap();
    assert_eq!(tok.digest.len(), 64);
    for target in WitnessRole::ALL {
        if target != tok.role {
            let r = adapt_witness_role(&tok, target, &[]).unwrap_err();
            assert_eq!(r.code, RefusalCode::ScopeViolation);
        }
    }
    let hyp = format!("ADAPTER_{}_TO_{}", tok.role.name(), WitnessRole::Receipt.name());
    let adapted = adapt_witness_role(&tok, WitnessRole::Receipt, &[hyp.as_str()]).unwrap();
    assert_eq!(adapted.role, WitnessRole::Receipt);
    assert_ne!(adapted.digest, tok.digest);
    let r = evaluate_ch02().unwrap();
    // Digest computed by code/python/src/wdp/chapters on 2026-11-12.
    assert_eq!(
        r["token_digest"],
        Value::from("022f4951b6e689ff6cfebb2427d3252aef55a80f7ce2b8e4844649aa8c226dd8")
    );
    ok(&r);
}

#[test]
fn ch02_adapter_gate_all_ordered_pairs() {
    let roles = [
        (WitnessRole::Registration, "REGISTRATION"),
        (WitnessRole::Distinction, "DISTINCTION"),
        (WitnessRole::Residual, "RESIDUAL"),
        (WitnessRole::Observation, "OBSERVATION"),
        (WitnessRole::Evaluation, "EVALUATION"),
        (WitnessRole::Reaccess, "REACCESS"),
        (WitnessRole::Receipt, "RECEIPT"),
    ];
    assert_eq!(roles.map(|(role, _)| role), WitnessRole::ALL);
    let mut same_role = 0;
    let mut cross_role = 0;
    for (source, source_name) in roles {
        let token = create_typed_witness(source, "gate_fixture", BTreeMap::new()).unwrap();
        for (target, target_name) in roles {
            if source == target {
                assert_eq!(adapt_witness_role(&token, target, &[]).unwrap(), token);
                same_role += 1;
                continue;
            }

            let reverse = format!("ADAPTER_{target_name}_TO_{source_name}");
            for declared in [&[][..], &[reverse.as_str()][..]] {
                let refusal = adapt_witness_role(&token, target, declared).unwrap_err();
                assert_eq!(refusal.code, RefusalCode::ScopeViolation, "{source:?} → {target:?}");
            }
            let exact = format!("ADAPTER_{source_name}_TO_{target_name}");
            let adapted = adapt_witness_role(&token, target, &[&exact]).unwrap();
            assert_eq!(adapted.role, target);
            assert_eq!(adapted.tag, token.tag);
            assert_eq!(adapted.payload.get("_adapted_from"), Some(&Value::from(source.value())));
            assert_eq!(adapted.payload.get("_adapter_hypothesis"), Some(&Value::from(exact)));
            cross_role += 1;
        }
    }
    assert_eq!((same_role, cross_role), (7, 42));
}

#[test]
fn ch03_nonselection_and_refinement() {
    assert!(verify_no_equivariant_selection(2).unwrap());
    assert!(verify_no_equivariant_selection(3).unwrap());
    assert!(!verify_no_equivariant_selection(1).unwrap());
    let transitions: BTreeMap<String, BTreeMap<i64, i64>> =
        [("a".to_owned(), [(0, 1), (1, 3), (2, 3), (3, 3)].into_iter().collect())].into_iter().collect();
    let readouts: BTreeMap<i64, String> =
        [(0, "start"), (1, "mid"), (2, "mid"), (3, "end")].into_iter().map(|(k, v)| (k, v.to_owned())).collect();
    let blocks = partition_refinement_congruence(&[0, 1, 2, 3], &transitions, &readouts).unwrap();
    assert_eq!(blocks.len(), 3);
    assert!(blocks.contains(&[1, 2].into_iter().collect::<BTreeSet<i64>>()));
    assert!(PermutationAction::new(vec![0, 1], vec![vec![0, 0]]).is_err());
    ok(&evaluate_ch03().unwrap());
}

#[test]
fn ch04_triangle_certificate() {
    let c = solve_triangle_circulation_certificate().unwrap();
    assert_eq!(c.phi1, rint(2));
    assert_eq!(c.gamma2, rint(2));
    assert_eq!(c.d1_norm, rint(1));
    assert_eq!(c.r_cl, rint(1));
    assert_eq!(c.dual_circulation, vec![rint(1), rint(1), rint(-1)]);
    assert_eq!(c.potential, vec![rint(0), rint(0), rint(0)]);
    assert!(verify_growth_monotonicity(&rint(2), &rint(3)));
    assert!(!verify_growth_monotonicity(&rint(2), &rint(1)));
    let field: BTreeMap<(i64, i64), Rat> = [((0, 1), rint(1)), ((1, 2), rint(1)), ((0, 2), rint(5))].into_iter().collect();
    assert_eq!(compute_path_discrepancy(&[(0, 1), (1, 2)], &[(0, 2)], &field), rint(-3));
    ok(&evaluate_ch04().unwrap());
}

#[test]
fn ch05_carriers() {
    let tr: BTreeMap<(i64, i64), GaussianRational> = [((0, 1), GaussianRational::from_ints(0, 1))].into_iter().collect();
    let w: BTreeMap<(i64, i64), Rat> = [((0, 1), rint(1))].into_iter().collect();
    assert_eq!(connection_laplacian_hermitian_psd(&[0, 1], &[(0, 1)], &tr, &w).unwrap(), (true, true));
    // Non-unitary transport 2 on one edge: diag(1, 1) with off-diagonal -2 is not PSD.
    let tr2: BTreeMap<(i64, i64), GaussianRational> = [((0, 1), GaussianRational::from_ints(2, 0))].into_iter().collect();
    assert_eq!(connection_laplacian_hermitian_psd(&[0, 1], &[(0, 1)], &tr2, &w).unwrap(), (true, false));
    // Vertex labels that are not 0..n-1.
    let tr3: BTreeMap<(i64, i64), GaussianRational> = BTreeMap::new();
    assert_eq!(connection_laplacian_hermitian_psd(&[10, 20, 30], &[(10, 20), (20, 30)], &tr3, &BTreeMap::new()).unwrap(), (true, true));
    // Frustrated triangle with unitary transports is still PSD.
    let tri: BTreeMap<(i64, i64), GaussianRational> = [((0, 1), GaussianRational::from_ints(0, 1))].into_iter().collect();
    assert_eq!(connection_laplacian_hermitian_psd(&[0, 1, 2], &[(0, 1), (1, 2), (0, 2)], &tri, &BTreeMap::new()).unwrap(), (true, true));
    for d in 2..5 {
        assert!(commutator_trace_obstruction(d, &rint(1)).unwrap());
    }
    assert!(!commutator_trace_obstruction(3, &rint(0)).unwrap());
    assert_eq!(commutator_trace(&m(&[&[1, 2], &[3, 4]]), &m(&[&[0, 1], &[5, -2]])).unwrap(), rint(0));
    let wv = discrete_wigner_signed_valuation().unwrap();
    assert_eq!(wv.wigner_origin_value, rat(-1, 3));
    assert!(wv.has_negative_quasiprobability);
    // |0><0| in d = 3 has W(0, 0) = 1/3.
    assert_eq!(wigner_origin_value(&m(&[&[1, 0, 0], &[0, 0, 0], &[0, 0, 0]])).unwrap(), rat(1, 3));
    let half = |re, im| GaussianRational::new(re, im);
    let rho = [[half(rat(1, 2), rint(0)), half(rint(0), rint(0))], [half(rint(0), rint(0)), half(rat(1, 2), rint(0))]];
    assert!(mub_rank1_projector_sum_identity_qubit(&rho));
    // The identity is linear, so it holds for a non-Hermitian matrix too.
    let any = [[half(rint(2), rint(1)), half(rint(-3), rat(1, 7))], [half(rint(5), rint(0)), half(rint(0), rint(-4))]];
    assert!(mub_rank1_projector_sum_identity_qubit(&any));
    ok(&evaluate_ch05().unwrap());
}

#[test]
fn ch06_order_and_scc() {
    assert_eq!(is_reachability_strict_partial_order(&[0, 1, 2], &[(0, 1), (1, 2)]).unwrap(), (true, true));
    assert!(!is_reachability_strict_partial_order(&[0, 1], &[(0, 1), (1, 0)]).unwrap().1);
    assert_eq!(tarjan_scc_condensation(&[0, 1], &[(0, 1), (1, 0)]).unwrap(), vec![vec![0, 1]]);
    assert_eq!(
        tarjan_scc_condensation(&[0, 1, 2, 3, 4], &[(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 3)]).unwrap(),
        vec![vec![0, 1, 2], vec![3, 4]]
    );
    assert!(is_reachability_strict_partial_order(&[0], &[(0, 5)]).is_err());
    ok(&evaluate_ch06().unwrap());
}

#[test]
fn ch07_durations() {
    assert_eq!(duration_sum(&[rat(1, 3), rat(2, 3), rat(4, 3)]).unwrap(), rat(7, 3));
    assert_eq!(duration_sum(&[]).unwrap(), rint(0));
    assert_eq!(duration_sum(&[rat(-1, 2)]).unwrap_err().code, RefusalCode::InvalidInput);
    let pot: BTreeMap<i64, Rat> = [(0, rint(0)), (1, rat(1, 3)), (2, rat(2, 3)), (3, rint(1))].into_iter().collect();
    assert!(check_exact_path_independence(&pot, &[0, 1, 2, 3], &[0, 3]).unwrap());
    assert!(check_exact_path_independence(&pot, &[0, 3], &[0, 2]).is_err());
    assert!(check_exact_path_independence(&pot, &[0, 9, 3], &[0, 3]).is_err());
    ok(&evaluate_ch07().unwrap());
}

#[test]
fn ch08_measures() {
    assert_eq!(normalize_finite_weights(&[rint(3), rint(7)]).unwrap(), vec![rat(3, 10), rat(7, 10)]);
    assert!(normalize_finite_weights(&[]).is_err());
    assert!(normalize_finite_weights(&[rint(0)]).is_err());
    let atoms: BTreeMap<String, Rat> = [("a".to_owned(), rat(1, 4)), ("b".to_owned(), rat(3, 4))].into_iter().collect();
    let nu = pushforward_measure(&atoms, &smap(&[("a", "t"), ("b", "t")])).unwrap();
    assert_eq!(nu["t"], rint(1));
    assert!(pushforward_measure(&atoms, &smap(&[("a", "t")])).is_err());
    ok(&evaluate_ch08().unwrap());
}

#[test]
fn ch09_lp_norms() {
    let a = [rint(1), rint(2)];
    assert_eq!(normalize_lp(&a, 1).unwrap(), vec![rat(1, 3), rat(2, 3)]);
    assert_eq!(normalize_lp(&a, 2).unwrap(), vec![rat(1, 5), rat(4, 5)]);
    assert!(verify_lp_norms_distinct(&a, 1, 2).unwrap());
    assert!(normalize_lp(&a, 0).is_err());
    ok(&evaluate_ch09().unwrap());
}

#[test]
fn ch10_observers() {
    let classes: Vec<String> = ["c1", "c2", "c3"].iter().map(|s| (*s).to_owned()).collect();
    let vocab: Vec<String> = ["word1", "word2"].iter().map(|s| (*s).to_owned()).collect();
    let b = grammar_resolution_bound(&classes, &smap(&[("c1", "word1"), ("c2", "word1"), ("c3", "word2")]), &vocab).unwrap();
    assert!(b.respects_bound && b.pigeonhole_forced);
    assert_eq!(b.collision_witness, Some(("c1".to_owned(), "c2".to_owned())));
    let out = grammar_resolution_bound(&classes, &smap(&[("c1", "word1"), ("c2", "alien"), ("c3", "word2")]), &vocab).unwrap();
    assert!(!out.reports_in_grammar && !out.respects_bound);
    let obs: BTreeMap<String, Matrix> = [("identity".to_owned(), m(&[&[1]])), ("zero".to_owned(), m(&[&[0]]))].into_iter().collect();
    let pairs = observer_family_order(&obs).unwrap();
    assert!(pairs.contains(&("identity".to_owned(), "zero".to_owned())));
    assert!(!pairs.contains(&("zero".to_owned(), "identity".to_owned())));
    // Order is read from the matrices, not the names.
    let obs2: BTreeMap<String, Matrix> = [
        ("identity".to_owned(), m(&[&[0, 0]])),
        ("zero".to_owned(), m(&[&[1, 0], &[0, 1]])),
        ("proj".to_owned(), m(&[&[1, 0]])),
    ]
    .into_iter()
    .collect();
    let pairs = observer_family_order(&obs2).unwrap();
    assert!(!pairs.contains(&("identity".to_owned(), "zero".to_owned())));
    assert!(pairs.contains(&("zero".to_owned(), "proj".to_owned())));
    assert!(pairs.contains(&("proj".to_owned(), "identity".to_owned())));
    ok(&evaluate_ch10().unwrap());
}

#[test]
fn ch11_descent() {
    assert_eq!(cycle_patch_max_cost(3, &rint(1)).unwrap(), rat(2, 3));
    assert_eq!(cycle_patch_max_cost(5, &rint(10)).unwrap(), rint(8));
    assert!(cycle_patch_max_cost(2, &rint(1)).is_err());
    // The declared value is not Phi1: on the unit 3-cycle with circulation 1, Phi1 = 1.
    let c3 = FiniteComplex::new(vec![0, 1, 2], vec![(0, 1), (1, 2), (2, 0)]);
    assert_eq!(exact_quotient_l1(&c3, &[rint(1), rint(0), rint(0)], None).unwrap().value, rint(1));
    let ctx = vec!["C_base".to_owned(), "C_split".to_owned()];
    let profile: BTreeMap<(String, i64), String> = [
        (("C_base".to_owned(), 0), "same".to_owned()),
        (("C_base".to_owned(), 1), "same".to_owned()),
        (("C_split".to_owned(), 0), "val0".to_owned()),
        (("C_split".to_owned(), 1), "val1".to_owned()),
    ]
    .into_iter()
    .collect();
    assert!(critical_context_witnesses(&[0, 1], &ctx, &profile).contains(&(0, 1, "C_split".to_owned())));
    ok(&evaluate_ch11().unwrap());
}

#[test]
fn ch12_ladder() {
    let good = sample_ladder_receipt();
    let v = validate_observation_receipt(&good).unwrap();
    assert_eq!(v.evaluator_status, "ACCEPT");
    let mut only1: BTreeMap<String, Value> = BTreeMap::new();
    only1.insert("1_interaction".into(), good["1_interaction"].clone());
    assert_eq!(validate_observation_receipt(&only1).unwrap_err().code, RefusalCode::ScopeViolation);
    let mut missing4 = good.clone();
    missing4.remove("4_recomparison");
    assert_eq!(validate_observation_receipt(&missing4).unwrap_err().code, RefusalCode::ScopeViolation);
    let mut empty_stage = good.clone();
    empty_stage.insert("2_registration".into(), Value::Map(BTreeMap::new()));
    assert_eq!(validate_observation_receipt(&empty_stage).unwrap_err().code, RefusalCode::ScopeViolation);
    let mut bad_status = good.clone();
    bad_status.insert("5_evaluator_result".into(), Value::map([("status", "MAYBE".into())]));
    assert_eq!(validate_observation_receipt(&bad_status).unwrap_err().code, RefusalCode::InvalidInput);
    ok(&evaluate_ch12().unwrap());
}

#[test]
fn ch13_calibration() {
    let stages = [CalibrationStage::new(rint(2), rint(1), rat(1, 10), rat(1, 5), rint(0))];
    assert_eq!(compose_affine_calibrations(&stages, &rint(2), &rat(1, 10)).unwrap(), (rint(5), rat(61, 100)));
    assert!(verify_interval_order_preservation(&rint(1), &rint(1), &rint(4), &rint(1)));
    assert!(!verify_interval_order_preservation(&rint(1), &rint(2), &rint(4), &rint(2)));
    let r = compose_affine_calibrations(&stages, &rint(0), &rat(-1, 10)).unwrap_err();
    assert!(r.message.contains("Initial radius must be non-negative"));
    ok(&evaluate_ch13().unwrap());
}

#[test]
fn ch14_subspaces() {
    let r = subspace_injectivity_elimination(&m(&[&[1, 0]]), &m(&[&[0, 1]])).unwrap();
    assert!(r.trivial_intersection);
    // span(1,1) meets span(1,0)+span(0,1); Python's equality test missed this.
    let r = subspace_injectivity_elimination(&m(&[&[1, 1]]), &m(&[&[1, 0], &[0, 1]])).unwrap();
    assert_eq!(r.intersection_dim, 1);
    ok(&evaluate_ch14().unwrap());
}

#[test]
fn ch15_simulation() {
    let o1: BTreeMap<i64, String> = [(0, "yes".to_owned()), (1, "no".to_owned())].into_iter().collect();
    let o2: BTreeMap<i64, String> = [(100, "TRUE".to_owned()), (200, "FALSE".to_owned())].into_iter().collect();
    let ad: BTreeMap<i64, i64> = [(0, 100), (1, 200)].into_iter().collect();
    assert!(observer_report_simulation(&o1, &o2, &ad, &smap(&[("yes", "TRUE"), ("no", "FALSE")])).unwrap());
    assert!(!observer_report_simulation(&o1, &o2, &ad, &smap(&[("yes", "FALSE"), ("no", "FALSE")])).unwrap());
    assert!(observer_report_simulation(&o1, &o2, &ad, &smap(&[("yes", "TRUE")])).is_err());
    ok(&evaluate_ch15().unwrap());
}

#[test]
fn ch16_descent_and_retraction() {
    let q: BTreeMap<i64, &str> = [(0, "p"), (1, "p")].into_iter().collect();
    let t1: BTreeMap<i64, &str> = [(0, "v"), (1, "v")].into_iter().collect();
    let (d, o) = function_descends_obstruction(&[0, 1], &q, &t1).unwrap();
    assert!(d && o.is_empty());
    let t2: BTreeMap<i64, &str> = [(0, "v1"), (1, "v2")].into_iter().collect();
    let (d, o) = function_descends_obstruction(&[0, 1], &q, &t2).unwrap();
    assert!(!d && o.contains(&(0, 1)));
    let bad: BTreeMap<i64, i64> = [(0, 100), (1, 999), (2, 200), (3, 200)].into_iter().collect();
    let q4: BTreeMap<i64, &str> = [(0, "p0"), (1, "p0"), (2, "p1"), (3, "p1")].into_iter().collect();
    assert!(function_descends_obstruction(&[0, 1, 2, 3], &q4, &bad).unwrap().1.contains(&(0, 1)));
    let i = m(&[&[1, 0], &[0, 1], &[0, 0]]);
    let r = m(&[&[1, 0, 0], &[0, 1, 0]]);
    assert!(normalized_chain_contraction_check(&i, &r));
    assert!(!normalized_chain_contraction_check(&i, &m(&[&[1, 0, 0], &[0, 2, 0]])));
    assert!(!normalized_chain_contraction_check(&[], &r));
    ok(&evaluate_ch16().unwrap());
}

#[test]
fn ch17_histories() {
    let mm = m(&[&[1, 2], &[0, 1]]);
    assert_eq!(history_matrix_power_sum(&mm, 0, 1, 2).unwrap(), rint(4));
    assert_eq!(history_matrix_power_sum(&mm, 0, 1, 3).unwrap(), rint(6));
    assert_eq!(history_matrix_power_sum(&mm, 0, 1, 0).unwrap(), rint(0));
    assert!(history_matrix_power_sum(&mm, 0, 2, 1).is_err());
    assert!(history_matrix_power_sum(&mm, 0, 1, -1).is_err());
    assert!(verify_zerosumfree_semiring(&[rint(0), rint(0)]));
    assert!(verify_zerosumfree_semiring(&[rat(1, 2), rint(0)]));
    assert!(!verify_zerosumfree_semiring(&[rint(1), rint(-1)]));
    let part: Vec<BTreeSet<usize>> = vec![[0].into_iter().collect(), [1].into_iter().collect()];
    assert!(matrix_lumpability_block_sums(&mm, &part).unwrap().0);
    let m3: Matrix = vec![
        vec![rat(1, 2), rat(1, 4), rat(1, 4)],
        vec![rint(0), rat(1, 2), rat(1, 2)],
        vec![rint(0), rat(1, 2), rat(1, 2)],
    ];
    assert_eq!(history_matrix_power_sum(&m3, 0, 0, 2).unwrap(), rat(1, 4));
    let part: Vec<BTreeSet<usize>> = vec![[0].into_iter().collect(), [1, 2].into_iter().collect()];
    let (l, b) = matrix_lumpability_block_sums(&m3, &part).unwrap();
    assert!(l);
    assert_eq!(b, vec![vec![rat(1, 2), rat(1, 2)], vec![rint(0), rint(1)]]);
    let ident = m(&[&[1, 0, 0], &[0, 1, 0], &[0, 0, 1]]);
    let (l, b) = matrix_lumpability_block_sums(&ident, &[[0, 1].into_iter().collect(), [2].into_iter().collect()]).unwrap();
    assert!(l && b == m(&[&[1, 0], &[0, 1]]));
    assert!(matrix_lumpability_block_sums(&ident, &[[5].into_iter().collect()]).is_err());
    let (l, _) = matrix_lumpability_block_sums(&m(&[&[1, 0, 0], &[0, 0, 1], &[0, 0, 1]]), &[[0, 1].into_iter().collect(), [2].into_iter().collect()]).unwrap();
    assert!(!l);
    ok(&evaluate_ch17().unwrap());
}

#[test]
fn ch18_audit() {
    assert_eq!(verify_stochastic_and_permutation_inverse(&m(&[&[1, 0], &[0, 1]])), (true, true));
    assert_eq!(verify_stochastic_and_permutation_inverse(&m(&[&[2, 0], &[-1, 1]])), (false, false));
    assert_eq!(
        verify_stochastic_and_permutation_inverse(&vec![vec![rat(1, 2), rint(0)], vec![rat(1, 2), rint(2)]]),
        (false, false)
    );
    assert_eq!(
        verify_stochastic_and_permutation_inverse(&vec![vec![rat(1, 2), rint(0)], vec![rat(1, 2), rint(1)]]),
        (true, false)
    );
    let c = census_gaussian_integer_2x2_unitaries();
    assert_eq!(c.total_matrices_evaluated, 625);
    assert_eq!(c.unitaries_found, 32);
    assert!(c.all_unitaries_are_monomial && c.phase_blind_readout_is_permutation);
    let s = signed_shear_breaks_corner();
    assert!(s.preserves_column_sums && s.exits_nonnegative_cone && s.has_negative_entry);
    assert_eq!(s.determinant, rint(1));
    assert_eq!(s.image_of_e0, vec![rint(2), rint(-1)]);
    let half = vec![vec![rat(1, 2), rint(0)], vec![rint(0), rat(1, 2)]];
    assert_eq!(verify_classical_instrument(&half, &half).unwrap().dimension, 2);
    let r = verify_classical_instrument(&m(&[&[2, 0], &[0, 2]]), &m(&[&[-1, 0], &[0, -1]])).unwrap_err();
    assert_eq!(r.code, RefusalCode::CertificateMismatch);
    let sc = signed_cancellation_fixture_rejected();
    assert!(sc.sum_is_stochastic && sc.branch_true_has_negative_entry && sc.instrument_rejected);
    let ks = kochen_specker_18_vectors();
    assert_eq!(ks.distinct_vectors, 18);
    assert!(ks.contexts_orthogonal && ks.each_vector_in_two_contexts);
    assert_eq!(ks.colorings_searched, 1 << 18);
    assert_eq!(ks.valid_colorings, 0);
    assert!(kochen_specker_18_vectors_uncolorable());
    assert!(verify_quantum_imports_boundary().is_ok());
    let r = evaluate_ch18().unwrap();
    assert_eq!(r["signed_cancellation_instrument_rejected"], Value::from(true));
    ok(&r);
}

#[test]
fn ch19_interfaces() {
    let a = [rint(1), rint(1), rint(1)];
    assert_eq!(sorkin_3path_alternating_sum(&a, 2), rint(0));
    assert_eq!(sorkin_3path_alternating_sum(&a, 4), rint(36));
    assert_eq!(sorkin_3path_alternating_sum(&[rint(2), rat(-1, 3), rint(5)], 2), rint(0));
    let pr = pr_box_missing_global_section();
    assert_eq!(pr.chsh_value, rint(4));
    assert!(pr.violates_classical_bound && !pr.has_nonnegative_global_table && pr.contextuality_witnessed);
    // Positive control: the deterministic box p(0, 0 | x, y) = 1 has a global table.
    assert!(has_global_table(|_, _, a, b| if a == 0 && b == 0 { rint(1) } else { rint(0) }));
    assert!(pythagorean_phase_no_square_root());
    assert!(has_rational_square_root(&rat(9, 25)) && has_rational_square_root(&rat(16, 25)));
    assert!(!has_rational_square_root(&rat(4, 5)));
    let z = GaussianRational::new(rat(-7, 25), rat(24, 25));
    let root = gaussian_rational_sqrt(&z).unwrap();
    assert_eq!(&root * &root, z);
    assert!(gaussian_rational_sqrt(&GaussianRational::from_ints(0, 2)).is_some());
    assert!(gaussian_rational_sqrt(&GaussianRational::from_ints(-4, 0)).is_some());
    assert!(gaussian_rational_sqrt(&GaussianRational::from_ints(2, 0)).is_none());
    let p = povm_does_not_determine_instrument();
    assert!(p.same_effects && p.post_states_differ && p.povm_underdetermines_instrument);
    assert_eq!(p.prepare_post_state, vec![vec![rat(9, 25), rat(12, 25)], vec![rat(12, 25), rat(16, 25)]]);
    ok(&evaluate_ch19().unwrap());
}

#[test]
fn ch20_to_ch22() {
    assert_eq!(QueryStatus::ALL.len(), 5);
    let q: Vec<String> = vec!["q1".into(), "q2".into()];
    assert!(evaluate_relative_completeness(&smap(&[("q1", "PROVED"), ("q2", "REFUTED")]), &q));
    assert!(!evaluate_relative_completeness(&smap(&[("q1", "SOME_UNKNOWN_STATUS"), ("q2", "REFUTED")]), &q));
    assert!(!evaluate_relative_completeness(&smap(&[("q1", "PROVED")]), &q));
    ok(&evaluate_ch20().unwrap());
    let p = verify_bridge_obligation_pricing(&smap(&[("adm1", "provider1"), ("adm2", "provider2")]));
    assert!(p.all_admissions_priced);
    assert_eq!(p.admissions_count, 2);
    assert!(!verify_bridge_obligation_pricing(&smap(&[("adm1", "adm1")])).all_admissions_priced);
    ok(&evaluate_ch21().unwrap());
    assert_eq!(replay_all_canonical_chapters().unwrap().len(), 21);
    let r = evaluate_ch22().unwrap();
    assert_eq!(r["master_synthesis_replayed_chapters"], Value::from(21usize));
}

#[test]
fn registry_and_dispatch() {
    assert_eq!(CANONICAL_CHAPTER_REGISTRY.len(), 22);
    for (i, e) in CANONICAL_CHAPTER_REGISTRY.iter().enumerate() {
        assert_eq!(e.number as usize, i + 1);
    }
    for bad in [0, 23, -1, i64::MAX] {
        assert_eq!(evaluate_canonical_chapter(bad).unwrap_err().code, RefusalCode::ScopeViolation);
    }
    let all = evaluate_all_canonical_chapters().unwrap();
    assert_eq!(all.len(), 22);
    for (n, r) in &all {
        assert_eq!(r["chapter"], Value::from(*n as i64));
        ok(r);
    }
}

#[test]
fn pipeline_cut_to_measurement() {
    let rel = PointedRelation { carrier: vec![0, 1], relation: BTreeSet::new(), a: 0, b: 1 };
    assert!(check_pointed_relation_predicates(&rel).is_distinct);
    assert_eq!(solve_triangle_circulation_certificate().unwrap().phi1, rint(2));
    assert!(validate_observation_receipt(&sample_ladder_receipt()).is_ok());
    let stages = [
        CalibrationStage::new(rint(1), rint(0), rat(1, 10), rat(1, 20), rat(1, 50)),
        CalibrationStage::new(rint(2), rat(1, 10), rat(1, 20), rat(1, 20), rat(1, 50)),
    ];
    let (_, r) = compose_affine_calibrations(&stages, &rint(0), &rat(1, 100)).unwrap();
    assert!(r > rint(0));
}

#[test]
fn pipeline_quantum_audit() {
    assert_eq!(census_gaussian_integer_2x2_unitaries().unitaries_found, 32);
    let a = [rint(1), rint(1), rint(1)];
    assert_ne!(sorkin_3path_alternating_sum(&a, 4), rint(0));
    assert!(!povm_does_not_determine_instrument().lueders_post_state.is_empty());
    assert!(evaluate_ch18().is_ok());
}
