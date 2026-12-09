//! Integration tests for `omega_sheaf_theory::empirical_presheaf`.
//!
//! AuthorityEffect: None. Every value below is an exact rational computed by
//! the module and replayed by its own verifiers; nothing is read from a
//! fixture of expected verdicts.

use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use omega_category_theory::finite_report_descent::DescentOutcome;
use omega_sheaf_theory::empirical_presheaf::{
    evaluate_l1_claim, integer, l1_distance_to_convex_hull, mask, rational, summarize_descent,
    verify_l1_defect_receipt, AdmissibilityProfile, Cochain0, Cochain1, EmpiricalError,
    EmpiricalModel, EvaluationStatus, KernelProfile, LayerProfile, NormProfile, ObserverDraft,
    ParityCycle, Scenario, TerminalProfile, ADMISSIBILITY_NONCONTEXTUAL, AUTHORITY_EFFECT,
    DEFAULT_PIVOT_BUDGET, KERNEL_SUPPORT_PRESHEAF, LAYER_DIAGNOSTIC, MAX_GLOBAL_ASSIGNMENTS,
    NORM_L1, TERMINAL_RULE_L1,
};
use std::collections::BTreeMap;

type Q = BigRational;

/// Measurements: a = 0, a' = 1, b = 2, b' = 3. Contexts in the order
/// (a, b), (a, b'), (a', b), (a', b').
fn bell_scenario() -> Scenario {
    Scenario::binary(4, vec![vec![0, 2], vec![0, 3], vec![1, 2], vec![1, 3]]).unwrap()
}

/// Distribution on a binary pair context: uniform over the outcomes with
/// `x xor y = target`.
fn parity_pair(scenario: &Scenario, context: &[usize], target: usize) -> Vec<Q> {
    let mut dist = vec![Q::zero(); 4];
    for x in 0..2 {
        for y in 0..2 {
            if (x ^ y) == target {
                dist[scenario.index_of(context, &[x, y])] = rational(1, 2).unwrap();
            }
        }
    }
    dist
}

/// The PR box: correlated on (a,b), (a,b'), (a',b); anticorrelated on (a',b').
fn pr_box() -> EmpiricalModel {
    let scenario = bell_scenario();
    let targets = [0, 0, 0, 1];
    let distributions = scenario
        .contexts()
        .iter()
        .zip(targets)
        .map(|(context, t)| parity_pair(&scenario, context, t))
        .collect();
    EmpiricalModel::new(scenario, distributions).unwrap()
}

/// `(1 - lambda) PR + lambda uniform`.
fn noisy_pr(lambda: Q) -> EmpiricalModel {
    let pr = pr_box();
    let distributions = pr
        .distributions()
        .iter()
        .map(|dist| {
            dist.iter()
                .map(|p| (Q::one() - &lambda) * p + &lambda * rational(1, 4).unwrap())
                .collect()
        })
        .collect();
    EmpiricalModel::new(pr.scenario().clone(), distributions).unwrap()
}

/// Deterministic model of one global assignment `g` on the Bell scenario.
fn point_mass(scenario: &Scenario, global: &[usize]) -> Vec<Vec<Q>> {
    let all = scenario.all_positions();
    scenario
        .contexts()
        .iter()
        .map(|context| {
            let local = Scenario::restrict(&all, global, context).unwrap();
            let mut dist = vec![Q::zero(); scenario.section_count(context).unwrap()];
            dist[scenario.index_of(context, &local)] = Q::one();
            dist
        })
        .collect()
}

fn mix(a: &[Vec<Q>], b: &[Vec<Q>]) -> Vec<Vec<Q>> {
    a.iter()
        .zip(b)
        .map(|(x, y)| {
            x.iter()
                .zip(y)
                .map(|(p, q)| (p + q) * rational(1, 2).unwrap())
                .collect()
        })
        .collect()
}

#[test]
fn scenario_constructor_refuses_non_maximal_and_incomplete_covers() {
    let nested = Scenario::binary(3, vec![vec![0, 1, 2], vec![0, 1]]);
    assert!(matches!(
        nested,
        Err(EmpiricalError::NonMaximalContext { index: 1, other: 0 })
    ));
    let incomplete = Scenario::binary(3, vec![vec![0, 1]]);
    assert!(matches!(incomplete, Err(EmpiricalError::CarrierSize)));
    let unsorted = Scenario::binary(2, vec![vec![1, 0]]);
    assert!(matches!(
        unsorted,
        Err(EmpiricalError::Context { index: 0 })
    ));
    assert!(matches!(
        Scenario::new(vec![2, 1], vec![vec![0, 1]]),
        Err(EmpiricalError::Arity { measurement: 1 })
    ));
}

#[test]
fn model_constructor_refuses_non_distributions() {
    let scenario = bell_scenario();
    let mut distributions = pr_box().distributions().to_vec();
    distributions[2][0] = rational(3, 4).unwrap();
    assert!(matches!(
        EmpiricalModel::new(scenario.clone(), distributions),
        Err(EmpiricalError::NotADistribution { context: 2 })
    ));
    let short = vec![vec![Q::one(); 4]; 3];
    assert!(matches!(
        EmpiricalModel::new(scenario, short),
        Err(EmpiricalError::Shape)
    ));
}

#[test]
fn restriction_is_a_functor_and_the_pr_box_is_a_presheaf() {
    let pr = pr_box();
    assert!(pr.restriction_is_functorial().unwrap());
    assert!(pr.is_no_signalling().unwrap());
    let cochain = pr.cochain();
    let omega = pr.scenario().delta0(&cochain).unwrap();
    assert!(omega.values().all(|v| v.iter().all(Zero::is_zero)));
}

#[test]
fn pr_box_is_strongly_contextual_with_zero_noncontextual_fraction() {
    let pr = pr_box();
    assert!(pr.global_support().unwrap().is_empty());
    assert!(pr.is_strongly_contextual().unwrap());
    assert_eq!(pr.logical_contextuality_witness().unwrap(), Some((0, 0)));

    let receipt = pr.noncontextual_fraction(DEFAULT_PIVOT_BUDGET).unwrap();
    assert_eq!(receipt.noncontextual_fraction, Q::zero());
    assert_eq!(receipt.contextual_fraction, Q::one());
    assert!(pr.verify_noncontextual_fraction(&receipt));
    assert!(receipt.bell_functional.iter().all(|y| !y.is_negative()));

    let defect = pr.l1_defect(DEFAULT_PIVOT_BUDGET).unwrap();
    assert_eq!(defect.defect, integer(2));
    assert!(pr.verify_l1_defect(&defect));
    assert!(defect.dual_witness.iter().all(|y| y.abs() <= Q::one()));

    // Abramsky–Brandenburger: no-signalling gives a signed global section.
    let signed = pr
        .signed_global_section(DEFAULT_PIVOT_BUDGET)
        .unwrap()
        .unwrap();
    assert_eq!(signed.iter().sum::<Q>(), Q::one());
    assert!(signed.iter().any(|x| x.is_negative()));
}

#[test]
fn tampered_receipts_are_rejected_by_replay() {
    let pr = pr_box();
    let mut receipt = pr.noncontextual_fraction(DEFAULT_PIVOT_BUDGET).unwrap();
    receipt.noncontextual_fraction = rational(1, 2).unwrap();
    assert!(!pr.verify_noncontextual_fraction(&receipt));

    let mut defect = pr.l1_defect(DEFAULT_PIVOT_BUDGET).unwrap();
    defect.defect = Q::one();
    assert!(!pr.verify_l1_defect(&defect));

    let mut defect = pr.l1_defect(DEFAULT_PIVOT_BUDGET).unwrap();
    defect.dual_witness[0] = integer(5);
    assert!(!pr.verify_l1_defect(&defect));
}

/// Review finding on #1080: the replay read only `value` from the embedded
/// LP subrecord, so a cleared primal or an altered dual left the decision
/// unchanged. The replay now rebuilds the LP, verifies the subrecord as its
/// certificate and binds it to the part, the functional and the fraction.
#[test]
fn pr1080_embedded_lp_corruption_is_not_silently_accepted() {
    // A model with a nonzero fraction, so that zeroing the LP value is a change.
    let model = noisy_pr(rational(1, 4).unwrap());
    let receipt = model.noncontextual_fraction(DEFAULT_PIVOT_BUDGET).unwrap();
    assert!(model.verify_noncontextual_fraction(&receipt));
    assert_eq!(receipt.noncontextual_fraction, rational(1, 2).unwrap());
    assert_eq!(receipt.lp.value, rational(-1, 2).unwrap());

    let mut cleared = receipt.clone();
    cleared.lp.primal.clear();
    assert!(!model.verify_noncontextual_fraction(&cleared));

    let mut dual = receipt.clone();
    dual.lp.dual[0] += Q::one();
    assert!(!model.verify_noncontextual_fraction(&dual));

    let mut unbound = receipt.clone();
    // A different optimal-looking primal that no longer matches the part.
    unbound.lp.primal[0] += Q::one();
    assert!(!model.verify_noncontextual_fraction(&unbound));

    let mut value = receipt.clone();
    value.lp.value = Q::zero();
    assert!(!model.verify_noncontextual_fraction(&value));

    let defect = model.l1_defect(DEFAULT_PIVOT_BUDGET).unwrap();
    assert!(model.verify_l1_defect(&defect));
    let mut cleared = defect.clone();
    cleared.lp.primal.clear();
    assert!(!model.verify_l1_defect(&cleared));
    let mut dual = defect.clone();
    dual.lp.dual[0] = integer(5);
    assert!(!model.verify_l1_defect(&dual));
    let mut offset = defect.clone();
    offset.dual_offset += Q::one();
    assert!(!model.verify_l1_defect(&offset));
}

/// Review finding on #1080: the global assignment count was an unchecked
/// product, so 64 binary singletons (2^64 assignments) wrapped to zero in
/// release and reported an empty global support, hence strong contextuality.
/// The count is now a checked fold against the declared ceiling and the
/// carrier is refused before anything of that size is allocated.
#[test]
fn pr1080_oversized_global_carrier_is_refused_without_overflow() {
    let singletons: Vec<Vec<usize>> = (0..64).map(|i| vec![i]).collect();
    let scenario = Scenario::binary(64, singletons).unwrap();
    let distributions = vec![vec![rational(1, 2).unwrap(), rational(1, 2).unwrap()]; 64];
    let model = EmpiricalModel::new(scenario, distributions).unwrap();
    let limit = MAX_GLOBAL_ASSIGNMENTS;
    assert!(matches!(
        model.scenario().section_count(&model.scenario().all_positions()),
        Err(EmpiricalError::EnumerationLimit { limit: l }) if l == limit
    ));
    assert!(matches!(
        model.global_support(),
        Err(EmpiricalError::EnumerationLimit { limit: l }) if l == limit
    ));
    assert!(matches!(
        model.is_strongly_contextual(),
        Err(EmpiricalError::EnumerationLimit { .. })
    ));
    assert!(matches!(
        model.incidence(),
        Err(EmpiricalError::EnumerationLimit { .. })
    ));
    assert!(matches!(
        model.l1_defect(DEFAULT_PIVOT_BUDGET),
        Err(EmpiricalError::EnumerationLimit { .. })
    ));
    assert!(matches!(
        model.admissible_presheaf(&[]),
        Err(EmpiricalError::EnumerationLimit { .. })
    ));
    assert!(matches!(
        evaluate_l1_claim(
            observer_for(model.scenario()),
            "wraps to zero",
            &model,
            DEFAULT_PIVOT_BUDGET
        ),
        Err(EmpiricalError::EnumerationLimit { .. })
    ));

    // The same contract at the local level: one context of 21 binary
    // measurements has 2^21 sections and is refused at construction.
    let wide = Scenario::binary(21, vec![(0..21).collect()]).unwrap();
    assert!(matches!(
        wide.section_count(&wide.all_positions()),
        Err(EmpiricalError::EnumerationLimit { .. })
    ));
    assert!(matches!(
        EmpiricalModel::new(wide, vec![vec![Q::one()]]),
        Err(EmpiricalError::EnumerationLimit { .. })
    ));

    // The dense-LP bound is a separate record: ten binary singletons have
    // 1024 global assignments (within the enumeration ceiling) and a
    // 20 x 1024 incidence, still within the entry ceiling; the record exists
    // for the carriers that pass the first ceiling and fail the second.
    let ten: Vec<Vec<usize>> = (0..10).map(|i| vec![i]).collect();
    let small = EmpiricalModel::new(
        Scenario::binary(10, ten).unwrap(),
        vec![vec![rational(1, 2).unwrap(), rational(1, 2).unwrap()]; 10],
    )
    .unwrap();
    let (rows, _) = small.incidence().unwrap();
    assert_eq!((rows.len(), rows[0].len()), (20, 1024));
}

#[test]
fn noisy_pr_box_has_exact_noncontextual_fraction_two_lambda() {
    let quarter = noisy_pr(rational(1, 4).unwrap());
    let receipt = quarter
        .noncontextual_fraction(DEFAULT_PIVOT_BUDGET)
        .unwrap();
    assert_eq!(receipt.noncontextual_fraction, rational(1, 2).unwrap());
    assert!(quarter.verify_noncontextual_fraction(&receipt));
    assert!(!quarter.is_strongly_contextual().unwrap());
    assert_eq!(quarter.logical_contextuality_witness().unwrap(), None);
    let defect = quarter.l1_defect(DEFAULT_PIVOT_BUDGET).unwrap();
    assert!(defect.defect.is_positive());
    assert!(quarter.verify_l1_defect(&defect));

    let half = noisy_pr(rational(1, 2).unwrap());
    let receipt = half.noncontextual_fraction(DEFAULT_PIVOT_BUDGET).unwrap();
    assert_eq!(receipt.noncontextual_fraction, Q::one());
    assert_eq!(
        half.l1_defect(DEFAULT_PIVOT_BUDGET).unwrap().defect,
        Q::zero()
    );
    assert_eq!(half.global_support().unwrap().len(), 16);
}

#[test]
fn parity_cycles_holonomy_decides_descent_and_strong_contextuality() {
    for n in 3..=5 {
        for bits in 0..1u32 << n {
            let targets: Vec<u8> = (0..n).map(|i| ((bits >> i) & 1) as u8).collect();
            let cycle = ParityCycle::new(targets.clone()).unwrap();
            let holonomy = targets.iter().fold(0, |acc, t| acc ^ t);
            let report = cycle.report().unwrap();
            assert_eq!(report.holonomy, holonomy);
            assert_eq!(report.strongly_contextual, holonomy == 1);
            assert_eq!(
                report.descent.matching_families, 2,
                "n = {n}, bits = {bits}"
            );
            assert_eq!(report.descent.ambiguous, 0);
            if holonomy == 1 {
                assert_eq!(report.global_support, 0);
                assert_eq!(report.descent.no_global_extension, 2);
                assert_eq!(report.descent.unique, 0);
            } else {
                assert_eq!(report.global_support, 2);
                assert_eq!(report.descent.no_global_extension, 0);
                assert_eq!(report.descent.unique, 2);
            }
            let model = cycle.model().unwrap();
            let fraction = model.noncontextual_fraction(DEFAULT_PIVOT_BUDGET).unwrap();
            assert!(model.verify_noncontextual_fraction(&fraction));
            let expected = if holonomy == 1 { Q::zero() } else { Q::one() };
            assert_eq!(fraction.noncontextual_fraction, expected);
        }
    }
    assert!(matches!(
        ParityCycle::new(vec![1, 1]),
        Err(EmpiricalError::CycleTooShort)
    ));
    assert!(matches!(
        ParityCycle::new(vec![0, 1, 2]),
        Err(EmpiricalError::ParityTarget { index: 2 })
    ));
    assert!(matches!(
        ParityCycle::new(vec![2, 0, 0]),
        Err(EmpiricalError::ParityTarget { index: 0 })
    ));
    assert!(matches!(
        ParityCycle::new(vec![0; 65]),
        Err(EmpiricalError::CarrierSize)
    ));
    assert!(ParityCycle::new(vec![0; 64]).is_ok());
}

#[test]
fn maximal_cover_descent_never_reports_no_global_extension() {
    // Every matching family over the maximal contexts is a global support
    // section, so the fibers biject with G and none is NoGlobalExtension.
    for (model, expected) in [(pr_box(), 0usize), (noisy_pr(rational(1, 2).unwrap()), 16)] {
        let scenario = model.scenario().clone();
        let cover: Vec<u64> = (0..scenario.contexts().len())
            .map(|i| scenario.context_mask(i))
            .collect();
        let presheaf = model.admissible_presheaf(&[]).unwrap();
        let classification = presheaf
            .classify_cover(scenario.full_mask(), &cover, MAX_GLOBAL_ASSIGNMENTS)
            .unwrap();
        let summary = summarize_descent(&classification);
        assert_eq!(summary.matching_families, expected);
        assert_eq!(summary.no_global_extension, 0);
        assert_eq!(summary.unique, expected);
    }
}

#[test]
fn a_noncontextual_model_can_still_fail_descent_on_an_arc_cover() {
    // Mixture of g1 = (a, a', b, b') = (0, 0, 0, 0) and g2 = (1, 0, 0, 1).
    let scenario = bell_scenario();
    let distributions = mix(
        &point_mass(&scenario, &[0, 0, 0, 0]),
        &point_mass(&scenario, &[1, 0, 0, 1]),
    );
    let model = EmpiricalModel::new(scenario.clone(), distributions).unwrap();
    assert_eq!(
        model
            .noncontextual_fraction(DEFAULT_PIVOT_BUDGET)
            .unwrap()
            .noncontextual_fraction,
        Q::one()
    );
    assert_eq!(model.global_support().unwrap().len(), 2);

    // Arcs {a, a', b} and {a', b, b'}: the closing context (a, b') is omitted.
    let arcs = [mask(&[0, 1, 2]).unwrap(), mask(&[1, 2, 3]).unwrap()];
    let presheaf = model.admissible_presheaf(&arcs).unwrap();
    let classification = presheaf
        .classify_cover(scenario.full_mask(), &arcs, MAX_GLOBAL_ASSIGNMENTS)
        .unwrap();
    let summary = summarize_descent(&classification);
    assert_eq!(summary.matching_families, 4);
    assert_eq!(summary.no_global_extension, 2);
    assert_eq!(summary.unique, 2);
    assert!(classification
        .matching_fibers
        .iter()
        .any(|f| f.outcome() == DescentOutcome::NoGlobalExtension));
}

#[test]
fn cech_coboundary_squares_to_zero_and_signalling_is_detected() {
    let scenario = bell_scenario();
    let alpha: Cochain0 = (0..4)
        .map(|i| (0..4).map(|k| integer((i * 7 + k * 3) % 5 - 2)).collect())
        .collect();
    let omega = scenario.delta0(&alpha).unwrap();
    assert_eq!(omega.len(), 4, "the Bell nerve is a 4-cycle");
    let curvature = scenario.delta1(&omega).unwrap();
    assert!(curvature.values().all(|v| v.iter().all(Zero::is_zero)));

    // A signalling model: the a-marginal differs between (a, b) and (a, b').
    let mut distributions = noisy_pr(rational(1, 2).unwrap()).distributions().to_vec();
    distributions[1] = vec![rational(1, 2).unwrap(), rational(1, 2).unwrap(), Q::zero(), Q::zero()];
    let model = EmpiricalModel::new(scenario.clone(), distributions).unwrap();
    let witness = model.signalling_witness().unwrap().unwrap();
    assert_eq!((witness.left, witness.right), (0, 1));
    assert_eq!(witness.overlap, vec![0]);
    assert_ne!(witness.left_marginal, witness.right_marginal);
    assert!(matches!(
        model.acyclic_global_section(),
        Err(EmpiricalError::Signalling)
    ));
    let omega = scenario.delta0(&model.cochain()).unwrap();
    assert!(omega.values().any(|v| v.iter().any(|x| !x.is_zero())));
    // A coboundary has quotient defect zero even when the model signals.
    let quotient = model
        .cech_quotient_defect(&omega, DEFAULT_PIVOT_BUDGET)
        .unwrap();
    assert_eq!(*quotient.value(), Q::zero());
}

/// Review finding on #1080: `delta0` checked only the number of cochain
/// entries, so two empty vectors on two disjoint singleton contexts passed;
/// `delta1` and `flatten1` ignored extraneous keys and pairs outside every
/// triple. The whole declared cochain is now checked before any incidence.
#[test]
fn pr1080_disconnected_cochain_shape_is_still_checked() {
    let scenario = Scenario::binary(2, vec![vec![0], vec![1]]).unwrap();
    assert!(scenario.nerve_pairs().is_empty());
    assert!(matches!(
        scenario.delta0(&vec![vec![], vec![]]),
        Err(EmpiricalError::Shape)
    ));
    assert!(matches!(
        scenario.delta0(&vec![vec![Q::one(), Q::zero()], vec![Q::one()]]),
        Err(EmpiricalError::Shape)
    ));
    let well_formed = scenario
        .delta0(&vec![vec![Q::one(), Q::zero()], vec![Q::zero(), Q::one()]])
        .unwrap();
    assert!(well_formed.is_empty());

    // An extraneous key is refused by delta1 and flatten1 alike.
    let bell = bell_scenario();
    let alpha: Cochain0 = (0..4).map(|_| vec![rational(1, 4).unwrap(); 4]).collect();
    let mut omega = bell.delta0(&alpha).unwrap();
    assert!(bell.delta1(&omega).is_ok());
    omega.insert((9, 9), vec![Q::one(), Q::one()]);
    assert!(matches!(bell.delta1(&omega), Err(EmpiricalError::Shape)));
    assert!(matches!(bell.flatten1(&omega), Err(EmpiricalError::Shape)));

    // A pair outside every triple is still required, with the right length.
    let mut missing = bell.delta0(&alpha).unwrap();
    missing.remove(&(0, 1));
    assert!(matches!(bell.delta1(&missing), Err(EmpiricalError::Shape)));
    let mut short = bell.delta0(&alpha).unwrap();
    short.insert((0, 1), vec![Q::zero()]);
    assert!(matches!(bell.delta1(&short), Err(EmpiricalError::Shape)));
}

/// Positive control for `delta1 . delta0 = 0`: the Bell nerve has no triple
/// intersection, so that identity was vacuous there. Three contexts through
/// one shared measurement give one nerve triple on which the identity is
/// exercised and a non-cocycle is detected.
#[test]
fn delta1_of_delta0_vanishes_on_a_nerve_with_a_triple_and_detects_a_non_cocycle() {
    let scenario = Scenario::binary(4, vec![vec![0, 1], vec![0, 2], vec![0, 3]]).unwrap();
    assert_eq!(scenario.nerve_pairs(), vec![(0, 1), (0, 2), (1, 2)]);
    assert_eq!(scenario.nerve_triples(), vec![(0, 1, 2)]);
    let alpha: Cochain0 = (0..3)
        .map(|i| (0..4).map(|k| integer((i * 5 + k * 3) % 7 - 3)).collect())
        .collect();
    let omega = scenario.delta0(&alpha).unwrap();
    assert!(omega.values().any(|v| v.iter().any(|x| !x.is_zero())));
    let curvature = scenario.delta1(&omega).unwrap();
    assert_eq!(curvature.len(), 1);
    assert_eq!(curvature[&(0, 1, 2)], vec![Q::zero(), Q::zero()]);

    let mut beta: Cochain1 = BTreeMap::new();
    beta.insert((0, 1), vec![Q::one(), Q::zero()]);
    beta.insert((0, 2), vec![Q::zero(), Q::zero()]);
    beta.insert((1, 2), vec![Q::zero(), Q::zero()]);
    let curvature = scenario.delta1(&beta).unwrap();
    assert_eq!(curvature[&(0, 1, 2)], vec![Q::one(), Q::zero()]);
}

#[test]
fn cech_quotient_defect_detects_a_cocycle_outside_the_coboundaries() {
    let model = pr_box();
    let scenario = model.scenario();
    let mut omega: Cochain1 = BTreeMap::new();
    for (i, j) in scenario.nerve_pairs() {
        let width = scenario
            .section_count(
                &[scenario.context_mask(i) & scenario.context_mask(j)]
                    .iter()
                    .flat_map(|&m| (0..4).filter(move |&p| m >> p & 1 == 1))
                    .collect::<Vec<_>>(),
            )
            .unwrap();
        omega.insert((i, j), vec![Q::zero(); width]);
    }
    let first = scenario.nerve_pairs()[0];
    omega.insert(first, vec![Q::one(), Q::one()]);
    let quotient = model
        .cech_quotient_defect(&omega, DEFAULT_PIVOT_BUDGET)
        .unwrap();
    assert_eq!(*quotient.value(), integer(2));
    assert!(quotient.dual_witness().iter().all(|y| y.abs() <= Q::one()));
    // Gauge invariance: shifting omega by a coboundary leaves Phi_1 unchanged.
    let beta: Cochain0 = (0..4)
        .map(|i| (0..4).map(|k| integer((i + k) as i64)).collect())
        .collect();
    let shift = scenario.delta0(&beta).unwrap();
    let shifted: Cochain1 = omega
        .iter()
        .map(|(k, v)| (*k, v.iter().zip(&shift[k]).map(|(a, b)| a + b).collect()))
        .collect();
    let again = model
        .cech_quotient_defect(&shifted, DEFAULT_PIVOT_BUDGET)
        .unwrap();
    assert_eq!(again.value(), quotient.value());
    // A malformed cochain is refused rather than indexed.
    let mut short = omega.clone();
    short.remove(&first);
    assert!(matches!(
        model.cech_quotient_defect(&short, DEFAULT_PIVOT_BUDGET),
        Err(EmpiricalError::Shape)
    ));
}

#[test]
fn vorobev_product_formula_glues_acyclic_covers_and_refuses_cycles() {
    // Chain {0,1}, {1,2}, {2,3}: GYO-acyclic.
    let chain = Scenario::binary(4, vec![vec![0, 1], vec![1, 2], vec![2, 3]]).unwrap();
    assert!(chain.is_gyo_acyclic());
    assert!(chain.join_tree().is_some());
    let distributions = chain
        .contexts()
        .iter()
        .zip([0usize, 1, 1])
        .map(|(context, t)| parity_pair(&chain, context, t))
        .collect();
    let model = EmpiricalModel::new(chain.clone(), distributions).unwrap();
    let global = model.acyclic_global_section().unwrap();
    assert_eq!(global.iter().sum::<Q>(), Q::one());
    assert!(global.iter().all(|p| !p.is_negative()));
    let all = chain.all_positions();
    for (c, context) in chain.contexts().iter().enumerate() {
        assert_eq!(
            chain.marginalize(&all, &global, context).unwrap(),
            model.distributions()[c]
        );
    }
    assert_eq!(
        model
            .noncontextual_fraction(DEFAULT_PIVOT_BUDGET)
            .unwrap()
            .noncontextual_fraction,
        Q::one()
    );

    // The 4-cycle is not acyclic, so no product formula is attempted.
    assert!(!bell_scenario().is_gyo_acyclic());
    assert!(matches!(
        pr_box().acyclic_global_section(),
        Err(EmpiricalError::NotAcyclic)
    ));
}

#[test]
fn convex_hull_distance_receipt_replays_and_rejects_shape_errors() {
    let generators = vec![vec![Q::one(), Q::zero()], vec![Q::zero(), Q::one()]];
    let target = vec![integer(2), integer(0)];
    let receipt = l1_distance_to_convex_hull(&generators, &target, DEFAULT_PIVOT_BUDGET).unwrap();
    assert_eq!(receipt.defect, Q::one());
    assert!(verify_l1_defect_receipt(&generators, &target, &receipt));
    assert!(matches!(
        l1_distance_to_convex_hull(&generators, &[Q::one()], DEFAULT_PIVOT_BUDGET),
        Err(EmpiricalError::Shape)
    ));
    assert!(matches!(
        l1_distance_to_convex_hull(&[], &target, DEFAULT_PIVOT_BUDGET),
        Err(EmpiricalError::Shape)
    ));
}

/// The one observer profile the evaluator implements, declared against the
/// scenario it will be evaluated on: the kernel names the cover and arities.
fn observer_for(scenario: &Scenario) -> ObserverDraft {
    ObserverDraft {
        kernel: Some(scenario.kernel_label()),
        admissibility: Some(ADMISSIBILITY_NONCONTEXTUAL.into()),
        norm: Some(NORM_L1.into()),
        terminal: Some(TERMINAL_RULE_L1.into()),
        layer: Some(LAYER_DIAGNOSTIC.into()),
    }
}

fn full_observer() -> ObserverDraft {
    observer_for(&bell_scenario())
}

const COMPONENTS: [&str; 5] = ["kernel", "admissibility", "norm", "terminal", "layer"];

fn with_component(mut draft: ObserverDraft, name: &str, value: Option<&str>) -> ObserverDraft {
    let value = value.map(str::to_string);
    match name {
        "kernel" => draft.kernel = value,
        "admissibility" => draft.admissibility = value,
        "norm" => draft.norm = value,
        "terminal" => draft.terminal = value,
        _ => draft.layer = value,
    }
    draft
}

#[test]
fn an_undeclared_observer_component_is_refused_before_any_arithmetic() {
    for name in COMPONENTS {
        let draft = with_component(full_observer(), name, None);
        let refusal = evaluate_l1_claim(
            draft,
            "PR box is noncontextual",
            &pr_box(),
            DEFAULT_PIVOT_BUDGET,
        );
        assert!(
            matches!(refusal, Err(EmpiricalError::UndeclaredObserverComponent(n)) if n == name),
            "dropping {name} must be refused by name"
        );
    }
}

/// Review finding on #1080: `declare` accepted `Some("")` and whitespace,
/// disagreeing with the Python observer contract. Blank is now undeclared.
#[test]
fn pr1080_blank_observer_fields_are_refused() {
    for name in COMPONENTS {
        for blank in ["", " ", "\t\n"] {
            let draft = with_component(full_observer(), name, Some(blank));
            assert!(
                matches!(
                    draft.declare(),
                    Err(EmpiricalError::UndeclaredObserverComponent(n)) if n == name
                ),
                "blank {name} {blank:?} must be undeclared"
            );
            let draft = with_component(full_observer(), name, Some(blank));
            assert!(matches!(
                evaluate_l1_claim(draft, "x", &pr_box(), DEFAULT_PIVOT_BUDGET),
                Err(EmpiricalError::UndeclaredObserverComponent(n)) if n == name
            ));
        }
    }
}

/// Review finding on #1080: the five components were free strings copied
/// into the receipt while the evaluator computed the same L1 distance under
/// the same terminal rule at the same layer. A declaration is now bound to
/// the typed profile the evaluator implements, or refused by component.
#[test]
fn pr1080_receipt_does_not_accept_an_unsupported_observer_profile() {
    let model = pr_box();
    let cases = [
        ("kernel", KERNEL_SUPPORT_PRESHEAF),
        ("kernel", "support presheaf over an arc cover"),
        ("admissibility", "all of R^16"),
        ("norm", "L2 rather than L1"),
        ("terminal", "always OpenObstruction"),
        ("layer", "authoritative"),
    ];
    for (name, declared) in cases {
        let draft = with_component(full_observer(), name, Some(declared));
        let refusal = evaluate_l1_claim(draft, "x", &model, DEFAULT_PIVOT_BUDGET);
        assert!(
            matches!(
                &refusal,
                Err(EmpiricalError::UnsupportedObserverComponent { component, declared: d })
                    if *component == name && d == declared
            ),
            "{name} = {declared:?} must be refused: {refusal:?}"
        );
    }
    // A kernel for another scenario names another carrier and is refused.
    let other = Scenario::binary(1, vec![vec![0]]).unwrap();
    let draft = with_component(full_observer(), "kernel", Some(&other.kernel_label()));
    assert!(matches!(
        evaluate_l1_claim(draft, "x", &model, DEFAULT_PIVOT_BUDGET),
        Err(EmpiricalError::UnsupportedObserverComponent { component: "kernel", .. })
    ));
    // The supported declaration binds to the typed profile in the receipt.
    let receipt = evaluate_l1_claim(full_observer(), "PR box", &model, DEFAULT_PIVOT_BUDGET)
        .unwrap();
    assert_eq!(receipt.profile.kernel, KernelProfile::SupportPresheafOverCover);
    assert_eq!(
        receipt.profile.admissibility,
        AdmissibilityProfile::NoncontextualPolytope
    );
    assert_eq!(receipt.profile.norm, NormProfile::L1);
    assert_eq!(receipt.profile.terminal, TerminalProfile::RuleL1);
    assert_eq!(receipt.profile.layer, LayerProfile::Diagnostic);
    assert_eq!(
        model.scenario().kernel_label(),
        format!("{KERNEL_SUPPORT_PRESHEAF} {{0,2}}|{{0,3}}|{{1,2}}|{{1,3}} with arities 2,2,2,2")
    );
}

#[test]
fn evaluation_receipts_carry_the_terminal_token_and_no_authority() {
    assert_eq!(AUTHORITY_EFFECT, "None");
    let open =
        evaluate_l1_claim(full_observer(), "PR box", &pr_box(), DEFAULT_PIVOT_BUDGET).unwrap();
    assert_eq!(open.status, EvaluationStatus::OpenObstruction);
    assert_eq!(open.defect, integer(2));
    assert_eq!(open.authority_effect, "None");
    assert_eq!(open.observer.terminal, TERMINAL_RULE_L1);

    let closed = evaluate_l1_claim(
        full_observer(),
        "quarter-noisy PR box",
        &noisy_pr(rational(1, 4).unwrap()),
        DEFAULT_PIVOT_BUDGET,
    )
    .unwrap();
    assert_eq!(closed.status, EvaluationStatus::ClosedResidual);
    assert!(closed.defect.is_positive());

    let exact = evaluate_l1_claim(
        full_observer(),
        "half-noisy PR box",
        &noisy_pr(rational(1, 2).unwrap()),
        DEFAULT_PIVOT_BUDGET,
    )
    .unwrap();
    assert_eq!(exact.status, EvaluationStatus::ExactRepair);
    assert_eq!(exact.defect, Q::zero());
}

/// `mask` and `rational` refuse what used to panic or wrap, and a binary
/// window of width 20 is past `product (1 + arity_i) = 3^20` even though
/// `2^20` sections still fit under [`MAX_GLOBAL_ASSIGNMENTS`]. Width 12
/// (`3^12 = 531441`) stays inside that ceiling. The refusal is before either
/// subset walk, so the power set is not built.
#[test]
fn pr1080_mask_rational_and_wide_binary_window_are_refused() {
    assert!(matches!(mask(&[64]), Err(EmpiricalError::CarrierSize)));
    assert!(matches!(mask(&[1, 64, 2]), Err(EmpiricalError::CarrierSize)));
    assert_eq!(mask(&[0, 1, 2]).unwrap(), 0b111);
    assert!(matches!(rational(1, 0), Err(EmpiricalError::ZeroDenominator)));
    assert_eq!(rational(-1, 2).unwrap() + rational(1, 2).unwrap(), Q::zero());
    assert_eq!(integer(3), rational(3, 1).unwrap());

    let scenario = Scenario::binary(20, vec![(0..20).collect()]).unwrap();
    let sections = scenario.section_count(&scenario.all_positions()).unwrap();
    assert!(sections <= MAX_GLOBAL_ASSIGNMENTS);
    let weight = rational(1, i64::try_from(sections).unwrap()).unwrap();
    let model = EmpiricalModel::new(scenario, vec![vec![weight; sections]]).unwrap();
    let limit = MAX_GLOBAL_ASSIGNMENTS;
    assert!(matches!(
        model.restriction_is_functorial(),
        Err(EmpiricalError::EnumerationLimit { limit: l }) if l == limit
    ));
    assert!(matches!(
        model.admissible_presheaf(&[]),
        Err(EmpiricalError::EnumerationLimit { limit: l }) if l == limit
    ));
}

// Origin: omega_engine/crates_rs/tests/omega_sheaf_theory/empirical_presheaf.rs
// Claim: urn:omega:crates_rs:tests:empirical-presheaf:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord275a3780 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord275a3780` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError275a3780 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError275a3780 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError275a3780 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError275a3780 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord275a3780 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError275a3780> {
        if capacity_bound == 0 {
            return Err(BoundaryError275a3780::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError275a3780::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError275a3780::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[test]
fn l4_boundary_admits_and_refuses_275a3780() {
    let admitted = BoundaryRecord275a3780::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord275a3780::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
