//! Tests of the classical-action wave engine against the flags recorded by
//! dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py (reference output in
//! dag/derivations/evidence/least_action/classical_action_wave_engine/python_reference.json).
//! Each case has a flag test, a perturbation test (adding 1/7 to the potential changes the
//! Hamilton-Jacobi residual by 2/7) and an identity test. Further tests check the typed error
//! paths of validation, that a step-limit, term-limit or overflow outcome is reported as its own
//! kind and never as a pass, and a few named mutants (the full campaign is in
//! mutation_campaign.rs).

use tfqm_classical_action_wave::cases::*;
use tfqm_classical_action_wave::laurent::{rat, Mono, Poly, Verdict};
use tfqm_classical_action_wave::wave::identity_defect;
use tfqm_classical_action_wave::{residuals, run_case, CaseDraft, Kind, PresentationError as PE};

/// A rational literal; the denominator is nonzero in every use below.
fn r(n: i64, d: i64) -> num_rational::BigRational {
    rat(n, d).unwrap()
}

fn g(n: &str, e: i64) -> Poly {
    Poly::gen(n, e)
}

fn flags(draft: &CaseDraft, hj: bool, co: bool, sch: bool) {
    let rep = run_case(draft);
    assert_eq!((rep.hj, rep.continuity, rep.schrodinger, rep.passed), (hj, co, Some(sch), true), "{}", draft.name);
    assert!(rep.refused.is_none());
    let kind = |name: &str| rep.kinds.iter().find(|(n, _)| *n == name).map(|(_, k)| *k);
    assert_eq!(kind("hj"), Some(Kind::Zero));
    assert_eq!(kind("continuity"), Some(Kind::Zero));
    let expected = if sch { Kind::Zero } else { Kind::NotReducedToZero };
    assert_eq!(kind("schrodinger"), Some(expected));
}

fn perturbed_fails(draft: &CaseDraft) {
    let mut bad = draft.clone();
    bad.v = bad.v.add(&Poly::constant(r(1, 7)));
    let rep = run_case(&bad);
    assert!(!rep.hj, "{}: perturbed potential must break HJ", draft.name);
    assert!(!rep.passed, "{}: perturbed case must not pass", draft.name);
    assert!(run_case(draft).passed);
}

fn identity_holds(draft: &CaseDraft) {
    let spec = draft.build().unwrap();
    let d = identity_defect(spec.pres(), spec.a(), spec.phi(), spec.v()).unwrap();
    assert!(spec.pres().decide(&d) == Verdict::Zero, "{}", draft.name);
}

macro_rules! case_tests {
    ($flag:ident, $pert:ident, $ident:ident, $ctor:ident, $hj:expr, $co:expr, $sch:expr) => {
        #[test]
        fn $flag() {
            flags(&$ctor().unwrap(), $hj, $co, $sch);
        }
        #[test]
        fn $pert() {
            perturbed_fails(&$ctor().unwrap());
        }
        #[test]
        fn $ident() {
            identity_holds(&$ctor().unwrap());
        }
    };
}

case_tests!(point_source_1d_flags, point_source_1d_perturbed, point_source_1d_identity, point_source_1d, true, true, true);
case_tests!(point_hole_3d_flags, point_hole_3d_perturbed, point_hole_3d_identity, point_hole_3d, true, true, true);
case_tests!(constant_amplitude_1d_flags, constant_amplitude_1d_perturbed, constant_amplitude_1d_identity, constant_amplitude_1d, true, true, true);
case_tests!(oscillator_flags, oscillator_perturbed, oscillator_identity, oscillator_point_source_1d, true, true, true);
case_tests!(gaussian_rest_flags, gaussian_rest_perturbed, gaussian_rest_identity, gaussian_ensemble_at_rest, true, true, false);
case_tests!(gaussian_momentum_flags, gaussian_momentum_perturbed, gaussian_momentum_identity, gaussian_ensemble_fixed_momentum, true, true, false);
case_tests!(radial_2d_flags, radial_2d_perturbed, radial_2d_identity, stationary_outgoing_radial_2d, true, true, false);
case_tests!(free_kernel_2d_flags, free_kernel_2d_perturbed, free_kernel_2d_identity, free_kernel_2d, true, true, true);
case_tests!(cubic_flags, cubic_perturbed, cubic_identity, cubic_potential_exact_branch_2d, true, true, true);
case_tests!(constant_start_flags, constant_start_perturbed, constant_start_identity, constant_start_classical_evolution, true, true, false);

#[test]
fn closed_form_value_is_18_over_125() {
    let rep = constant_start_residual_closed_form();
    assert!(rep.passed);
    assert_eq!(rep.value, Some(r(18, 125)));
    assert_eq!(rep.schrodinger, None);
    assert_eq!(rep.other, Some(("closed_form_identity", true)));
    assert!(rep.to_json().contains("\"closed_form_identity\": true"));
}

#[test]
fn closed_form_perturbed_coefficient_fails() {
    let spec = constant_start_classical_evolution().unwrap().build().unwrap();
    let res = residuals(spec.pres(), spec.a(), spec.phi(), spec.v()).unwrap();
    let bad = constant_start_closed_form().frac(10, 9);
    let half = res.schrodinger_over_e.frac(1, 2);
    assert!(spec.pres().decide(&half.sub(&bad)) != Verdict::Zero);
    assert!(spec.pres().decide(&half.sub(&constant_start_closed_form())) == Verdict::Zero);
    let (re, _) = bad.eval_complex(&constant_start_point().unwrap()).unwrap();
    assert_ne!(re, r(18, 125));
    assert!(!constant_start_closed_form_row(&bad).passed);
}

#[test]
fn closed_form_start_point_satisfies_the_relation() {
    // w (1 + c x t^2) = 1 at the reported point (w = 2/5) and at t = 0 (w = 1); not with the wrong w.
    let rel = g("w", 1)
        .mul(&Poly::one().add(&constant_start_rate().mul(&g("x", 1)).mul(&g("t", 2))))
        .sub(&Poly::one());
    let zero = Ok((r(0, 1), r(0, 1)));
    assert_eq!(rel.eval_complex(&constant_start_point().unwrap()), zero);
    let mut start = constant_start_point().unwrap();
    start.insert("t".to_string(), r(0, 1));
    start.insert("w".to_string(), r(1, 1));
    assert_eq!(rel.eval_complex(&start), zero);
    start.insert("w".to_string(), r(2, 5));
    assert_ne!(rel.eval_complex(&start), zero);
}

#[test]
fn branch_cancel_flags() {
    let rep = branch_residuals_cancel();
    assert!(rep.hj && rep.continuity && rep.passed);
    assert_eq!(rep.schrodinger, None);
    assert_eq!(rep.other, Some(("branch_sum_and_s4_zero", true)));
}

#[test]
fn branch_cancel_perturbed_fails() {
    // a = 2 - 2 cos x instead of 2 - cos x breaks the cancellation of the branch residuals.
    let pres = branch_presentation().unwrap();
    let z = Poly::zero();
    let c = g("c", 1);
    let plus_f = Poly::int(2).add(&c);
    let minus_f = Poly::int(2).sub(&c.frac(2, 1));
    let w = point(&[("x", 0, 1), ("t", 0, 1), ("c", 1, 1), ("s", 0, 1), ("hbar", 1, 1), ("m", 1, 1)]).unwrap();
    let vp = pres.build(&[("a", &plus_f), ("phi", &z), ("v", &z)], &w).unwrap();
    let plus = residuals(&vp, &plus_f, &z, &z).unwrap();
    let minus = residuals(&vp, &minus_f, &z, &z).unwrap();
    assert!(vp.decide(&plus.schrodinger_over_e.add(&minus.schrodinger_over_e)) != Verdict::Zero);
}

#[test]
fn every_rule_holds_at_each_case_point_and_the_order_is_acyclic() {
    for draft in triple_cases().unwrap() {
        let spec = draft.build().unwrap();
        for rule in spec.pres().rewrites().rules() {
            assert_eq!(rule.defect().eval_complex(spec.point()), Ok((r(0, 1), r(0, 1))), "{}", draft.name);
        }
        assert_eq!(draft.pres.check_rule_order(), Ok(()), "{}", draft.name);
    }
    assert_eq!(branch_presentation().unwrap().check_rule_order(), Ok(()));
}

#[test]
fn every_row_decides_with_zero_or_notreduced_kinds_only() {
    for rep in all_reports() {
        assert!(rep.refused.is_none(), "{}", rep.check);
        assert!(!rep.kinds.is_empty() && rep.kinds.iter().all(|(_, k)| !k.is_failure()), "{}", rep.check);
    }
}

fn refused_row(draft: &CaseDraft, e: PE) {
    assert_eq!(draft.build().err(), Some(e.clone()));
    let rep = run_case(draft);
    assert_eq!(rep.refused, Some(e));
    assert!(!rep.passed && !rep.hj && !rep.continuity && rep.schrodinger.is_none() && rep.kinds.is_empty());
    assert!(rep.to_json().contains("\"refused\": \""));
}

#[test]
fn error_missing_derivative() {
    let mut d = point_source_1d().unwrap();
    d.pres.set_derivative("zz", "t", Poly::zero()); // declared for t only
    refused_row(&d, PE::MissingDerivative { generator: "zz".into(), var: "x".into() });
}

#[test]
fn error_unknown_generator_in_function_and_in_rule() {
    let mut d = point_source_1d().unwrap();
    d.a = d.a.add(&g("forgotten", 1));
    refused_row(&d, PE::UnknownGenerator { generator: "forgotten".into(), place: "function_a".into() });
    let mut d = point_source_1d().unwrap();
    d.pres.add_rule(&[("ghost", 1)], Poly::one()).unwrap();
    refused_row(&d, PE::UnknownGenerator { generator: "ghost".into(), place: "rule_1_lhs".into() });
}

#[test]
fn error_incomplete_point() {
    let mut d = point_source_1d().unwrap();
    d.point.remove("q");
    refused_row(&d, PE::IncompletePoint { name: "q".into() });
    let mut d = point_source_1d().unwrap();
    d.point.remove("t");
    refused_row(&d, PE::IncompletePoint { name: "t".into() });
}

#[test]
fn error_point_violates_rule_and_point_not_evaluable() {
    let mut d = oscillator_point_source_1d().unwrap();
    d.point.insert("c".to_string(), r(1, 1)); // c^2 = 1 but 1 - s^2 = 0
    refused_row(&d, PE::PointViolatesRule { rule: 1 });
    let mut d = oscillator_point_source_1d().unwrap();
    d.point.insert("q".to_string(), r(0, 1)); // the rule s -> q^-2 needs q^-2
    refused_row(&d, PE::PointNotEvaluable { rule: 2 });
}

#[test]
fn error_exponent_overflow_and_zero_denominator() {
    let mut d = point_source_1d().unwrap();
    d.a = g("q", i64::MAX).mul(&g("q", 1));
    refused_row(&d, PE::Overflow);
    let mut d = point_source_1d().unwrap();
    d.a = g("q", 1).frac(1, 0);
    refused_row(&d, PE::ZeroDenominator);
    assert_eq!(point(&[("x", 1, 0)]), Err(PE::ZeroDenominator));
}

#[test]
fn error_rule_incompatible_with_the_derivations() {
    // c^2 -> 1 + s^2 is false: the derivative of c^2 - 1 - s^2 is -4 w s c, which does not reduce to zero.
    let mut d = oscillator_point_source_1d().unwrap();
    d.pres.replace_rule_rhs(1, Poly::one().add(&g("s", 2))).unwrap();
    // The point still satisfies the false rule only by accident of c = 0, s = 1? It does not (0 != 2).
    assert!(matches!(d.build().err(), Some(PE::PointViolatesRule { .. }) | Some(PE::RuleIncompatible { .. })));
    // The false rule s^2 -> c^2 - 1 in the branch case passes the point check (s = 0, c = 1) and is
    // refused only by the derivative compatibility check.
    let mut pres = branch_presentation().unwrap();
    pres.add_rule(&[("s", 2)], g("c", 2).sub(&Poly::one())).unwrap();
    let z = Poly::zero();
    let a = Poly::int(2).add(&g("c", 1));
    let w = point(&[("x", 0, 1), ("t", 0, 1), ("c", 1, 1), ("s", 0, 1), ("hbar", 1, 1), ("m", 1, 1)]).unwrap();
    assert_eq!(
        pres.build(&[("a", &a), ("phi", &z), ("v", &z)], &w).err(),
        Some(PE::RuleIncompatible { rule: 1, var: "x".into() })
    );
}

#[test]
fn error_rule_cycles_and_the_check_is_not_a_termination_proof() {
    let mut d = point_source_1d().unwrap();
    d.pres.add_rule(&[("x", 1)], g("x", 2)).unwrap();
    assert!(matches!(d.pres.check_rule_order(), Err(PE::RuleCycle { .. })));
    let mut osc = oscillator_point_source_1d().unwrap();
    osc.pres.add_rule(&[("q", -2)], g("s", 1)).unwrap();
    assert!(matches!(osc.pres.check_rule_order(), Err(PE::RuleCycle { .. })));
    // x y -> x^2 + y^2 passes the order check (no monomial of the right side matches the rule).
    let mut ok = point_source_1d().unwrap();
    ok.pres.add_rule(&[("x", 1), ("q", 1)], g("x", 2).add(&g("q", 2))).unwrap();
    assert_eq!(ok.pres.check_rule_order(), Ok(()));
}

#[test]
fn step_limit_is_undecided_never_a_pass() {
    let mut d = point_hole_3d().unwrap();
    assert!(run_case(&d).passed);
    d.pres.set_step_limit(1);
    let rep = run_case(&d);
    assert!(!rep.passed);
    assert!(rep.kinds.iter().any(|(_, k)| *k == Kind::Undecided));
    assert!(rep.to_json().contains("\"Undecided\""));
}

#[test]
fn resource_limit_in_rewriting_is_its_own_kind_never_a_pass() {
    let mut d = point_hole_3d().unwrap();
    d.pres.set_rewrite_term_limit(2);
    let rep = run_case(&d);
    assert!(!rep.passed);
    assert!(rep.kinds.iter().any(|(_, k)| *k == Kind::ResourceLimit));
    assert!(rep.to_json().contains("\"ResourceLimit\""));
}

#[test]
fn resource_limit_in_derivatives_is_a_typed_error_on_the_row() {
    let mut d = oscillator_point_source_1d().unwrap();
    assert!(run_case(&d).passed);
    let mut hit = false;
    for limit in 1..60usize {
        d.pres.set_derivative_term_limit(limit);
        let rep = run_case(&d);
        if rep.refused == Some(PE::ResourceLimit) {
            hit = true;
            assert!(!rep.passed && !rep.hj && !rep.continuity);
        } else if rep.passed {
            assert_eq!((rep.hj, rep.continuity, rep.schrodinger), (true, true, Some(true)));
        }
        assert!(!(rep.passed && rep.refused.is_some()));
    }
    assert!(hit);
    d.pres.set_derivative_term_limit(1);
    assert_eq!(run_case(&d).refused, Some(PE::ResourceLimit));
}

#[test]
fn residuals_are_safe_without_the_draft_check() {
    // An undeclared generator in the amplitude is an error, not a constant.
    let spec = point_source_1d().unwrap().build().unwrap();
    let a = spec.a().mul(&g("undeclared", 1));
    assert_eq!(
        residuals(spec.pres(), &a, spec.phi(), spec.v()).err(),
        Some(PE::MissingDerivative { generator: "undeclared".into(), var: "t".into() })
    );
}

fn broken(base: &CaseDraft, edit: impl FnOnce(&mut CaseDraft)) -> tfqm_classical_action_wave::CaseReport {
    assert!(run_case(base).passed, "{}: base must pass", base.name);
    let mut m = base.clone();
    edit(&mut m);
    let rep = run_case(&m);
    assert!(!rep.passed, "{}: mutant must not pass", base.name);
    rep
}

fn rule_at(d: &CaseDraft, items: &[(&str, i64)]) -> usize {
    let m = Mono::from_pairs(items).unwrap();
    d.pres.rewrites().rules().iter().position(|r| *r.lhs() == m).unwrap()
}

#[test]
fn named_mutants_flip_the_expected_flag() {
    let osc = oscillator_point_source_1d().unwrap();
    let rep = broken(&osc, |m| {
        let i = rule_at(m, &[("c", 2)]);
        m.pres.remove_rule(i).unwrap();
    });
    assert!(!rep.hj);
    let hole = point_hole_3d().unwrap();
    assert!(!broken(&hole, |m| {
        let i = rule_at(m, &[("z", 2)]);
        m.pres.remove_rule(i).unwrap();
    })
    .hj);
    let cs = constant_start_classical_evolution().unwrap();
    assert!(!broken(&cs, |m| {
        let i = rule_at(m, &[("x", 1), ("t", 2), ("w", 1)]);
        m.pres.remove_rule(i).unwrap();
    })
    .continuity);
    let gm = gaussian_ensemble_fixed_momentum().unwrap();
    let flipped = gm.pres.derivative("G", "t").unwrap().neg();
    assert!(!broken(&gm, |m| m.pres.set_derivative("G", "t", flipped)).continuity);
}

// Round-5 tests: the loop check runs before the compatibility check, pass composition, the
// nonzero witness, and the generators of a, phi and V.

#[test]
fn a_looping_rule_is_refused_quickly_before_any_rewriting() {
    // point_source_1d at x = 0 with the added rule x -> x^2 + x^3: the point satisfies the rule
    // (0 = 0), so only the loop check can refuse it. The compatibility check would rewrite with
    // the rule and run to its limits, so the loop check must come first.
    let mut d = point_source_1d().unwrap();
    d.point = point(&[("x", 0, 1), ("t", 1, 1), ("q", 1, 2), ("m", 1, 1), ("hbar", 1, 1)]).unwrap();
    d.pres.add_rule(&[("x", 1)], g("x", 2).add(&g("x", 3))).unwrap();
    let start = std::time::Instant::now();
    let err = d.build().err();
    assert!(matches!(err, Some(PE::RuleCycle { .. })), "{:?}", err);
    let rep = run_case(&d);
    assert!(matches!(rep.refused, Some(PE::RuleCycle { .. })));
    assert!(!rep.passed);
    assert!(start.elapsed().as_secs() < 2, "took {:?}", start.elapsed());
}

#[test]
fn a_nonzero_expected_residual_does_not_pass_when_rewriting_hits_the_term_limit() {
    // gaussian_ensemble_at_rest expects a nonzero Schrodinger residual. With the rewrite term
    // limit at 0 every decision is ResourceLimit, which must never count as a pass.
    assert!(run_case(&gaussian_ensemble_at_rest().unwrap()).passed);
    let mut d = gaussian_ensemble_at_rest().unwrap();
    d.pres.set_rewrite_term_limit(0);
    let rep = run_case(&d);
    assert!(!rep.passed);
    assert!(rep.kinds.iter().any(|(_, k)| *k == Kind::ResourceLimit), "{:?}", rep.kinds);
}

#[test]
fn every_failure_kind_is_a_failure_and_the_others_are_not() {
    assert!(Kind::Undecided.is_failure());
    assert!(Kind::Overflow.is_failure());
    assert!(Kind::ResourceLimit.is_failure());
    assert!(!Kind::Zero.is_failure());
    assert!(!Kind::NotReducedToZero.is_failure());
}

#[test]
fn combine_of_mixed_kinds() {
    use Kind::*;
    assert_eq!(Kind::combine(&[]), Zero);
    assert_eq!(Kind::combine(&[Zero, Zero]), Zero);
    assert_eq!(Kind::combine(&[Zero, NotReducedToZero]), NotReducedToZero);
    assert_eq!(Kind::combine(&[NotReducedToZero, NotReducedToZero]), NotReducedToZero);
    assert_eq!(Kind::combine(&[Zero, Undecided, NotReducedToZero]), Undecided);
    assert_eq!(Kind::combine(&[NotReducedToZero, ResourceLimit, Undecided]), ResourceLimit);
    assert_eq!(Kind::combine(&[Overflow, Undecided]), Overflow);
    assert_eq!(Kind::combine(&[Zero, Overflow]), Overflow);
}

#[test]
fn a_nonzero_residual_that_vanishes_at_the_point_does_not_pass() {
    // gaussian_ensemble_at_rest at hbar = 0: the Schrodinger residual is not reduced to zero as a
    // polynomial, yet it evaluates to zero at the point, so the nonzero witness fails.
    let mut d = gaussian_ensemble_at_rest().unwrap();
    d.point = point(&[("x", 0, 1), ("t", 0, 1), ("G", 1, 1), ("sigma", 1, 1), ("hbar", 0, 1), ("m", 1, 1)]).unwrap();
    let rep = run_case(&d);
    assert!(rep.refused.is_none(), "{:?}", rep.refused);
    assert_eq!(rep.schrodinger, Some(false));
    assert!(rep.hj && rep.continuity);
    let kind = rep.kinds.iter().find(|(n, _)| *n == "schrodinger").map(|(_, k)| *k);
    assert_eq!(kind, Some(Kind::NotReducedToZero));
    assert!(!rep.passed);
}

#[test]
fn undeclared_generators_in_a_phi_and_v_are_refused() {
    let mut d = point_source_1d().unwrap();
    d.v = g("ghost", 1);
    assert!(matches!(d.build().err(), Some(PE::UnknownGenerator { .. })), "v");
    let mut d = point_source_1d().unwrap();
    d.phi = g("ghost", 1);
    assert!(matches!(d.build().err(), Some(PE::UnknownGenerator { .. })), "phi");
    let mut d = point_source_1d().unwrap();
    d.a = g("ghost", 1);
    assert!(matches!(d.build().err(), Some(PE::UnknownGenerator { .. })), "a");
}

// Final-review fixes: names, the witness values, and the survivors of the source-level campaign.

fn plain_draft(coords: &[&str], a: Poly, phi: Poly, v: Poly, point_items: &[(&str, i64, i64)]) -> Result<CaseDraft, PE> {
    let mut pres = tfqm_classical_action_wave::Presentation::new(coords)?;
    pres.constants(&["m", "hbar"])?;
    Ok(CaseDraft { name: "plain", pres, a, phi, v, expect_schrodinger: true, point: point(point_items)? })
}

#[test]
fn a_coordinate_named_i_is_refused() {
    // Witness (a): coordinates ["i"], a = i^2, phi = V = 0 used to pass with S/E reduced to zero
    // because i^2 -> -1 and the constant cancelled the second derivative.
    assert_eq!(
        tfqm_classical_action_wave::Presentation::new(&["i"]).err(),
        Some(PE::ReservedName { name: "i".into() })
    );
    assert!(plain_draft(&["i"], g("i", 2), Poly::zero(), Poly::zero(), &[("i", 3, 1), ("t", 1, 1)]).is_err());
}

#[test]
fn a_duplicate_coordinate_is_refused() {
    // Witness (b): coordinates ["x", "x"], a = q with D_t q = -q^3/2, phi = m x^2 q^2/4 used to pass
    // because the Laplacian counted the one coordinate twice.
    assert_eq!(
        tfqm_classical_action_wave::Presentation::new(&["x", "x"]).err(),
        Some(PE::DuplicateCoordinate { name: "x".into() })
    );
}

#[test]
fn the_time_name_and_bad_names_are_refused() {
    use tfqm_classical_action_wave::Presentation;
    assert_eq!(Presentation::new(&["t"]).err(), Some(PE::ReservedName { name: "t".into() }));
    for bad in ["", "1x", "x y", "x\"y", "x\\y", "a-b", "\u{e9}", "_x", "x.y", "x\n"] {
        assert_eq!(Presentation::new(&[bad]).err(), Some(PE::InvalidName { name: bad.into() }), "{:?}", bad);
        let mut p = Presentation::new(&["x"]).unwrap();
        assert_eq!(p.declare(bad, &[]), Err(PE::InvalidName { name: bad.into() }), "{:?}", bad);
        assert_eq!(p.constants(&[bad]), Err(PE::InvalidName { name: bad.into() }), "{:?}", bad);
    }
    let mut p = Presentation::new(&["x"]).unwrap();
    assert_eq!(p.declare("i", &[]), Err(PE::ReservedName { name: "i".into() }));
    assert_eq!(p.declare("t", &[("t", Poly::one())]), Err(PE::ReservedName { name: "t".into() }));
    assert!(p.declare("x1_y", &[]).is_ok());
    // The time generator is still available through its own method.
    assert!(Presentation::new(&["x"]).unwrap().with_time_generator().derivative("t", "t").is_some());
}

#[test]
fn build_refuses_names_edited_in_through_the_table() {
    let mut d = point_source_1d().unwrap();
    d.pres.set_derivative("bad name", "t", Poly::zero());
    d.pres.set_derivative("bad name", "x", Poly::zero());
    assert_eq!(d.build().err(), Some(PE::InvalidName { name: "bad name".into() }));
    let mut d = point_source_1d().unwrap();
    d.pres.set_derivative("i", "t", Poly::zero());
    d.pres.set_derivative("i", "x", Poly::zero());
    assert_eq!(d.build().err(), Some(PE::ReservedName { name: "i".into() }));
}

#[test]
fn a_name_with_a_quote_cannot_break_the_json_row() {
    // An undeclared generator with a quote in its name is reported through describe(), which
    // writes names through json_safe, and the row is still a well-formed object.
    let mut d = point_source_1d().unwrap();
    d.a = g("gh\"ost\\", 1);
    let rep = run_case(&d);
    let json = rep.to_json();
    assert!(matches!(rep.refused, Some(PE::UnknownGenerator { .. })));
    assert!(!json.contains("gh\"ost"), "{}", json);
    assert!(json.contains("unknown_generator:gh~22~ost~5c~:function_a"), "{}", json);
    assert_eq!(json.matches('"').count() % 2, 0, "{}", json);
}

#[test]
fn witness_values_are_the_four_stated() {
    let want = [
        ("gaussian_ensemble_at_rest", r(-1, 2)),
        ("gaussian_ensemble_fixed_momentum", r(-1, 2)),
        ("stationary_outgoing_radial_2d", r(1, 4)),
        ("constant_start_classical_evolution", r(36, 125)),
    ];
    for d in triple_cases().unwrap().iter().filter(|d| !d.expect_schrodinger) {
        let spec = d.build().unwrap();
        let res = residuals(spec.pres(), spec.a(), spec.phi(), spec.v()).unwrap();
        let (re, im) = res.schrodinger_over_e.eval_complex(spec.point()).unwrap();
        let expected = want.iter().find(|(n, _)| *n == d.name).map(|(_, v)| v.clone());
        assert_eq!(Some(re), expected, "{}", d.name);
        assert_eq!(im, r(0, 1), "{}", d.name);
    }
}

#[test]
fn a_rule_limit_in_the_compatibility_check_is_never_compatible() {
    // Rewrite term limit 1: every nonempty derivative of a rule difference has more than one
    // term, so the compatibility check hits the limit. That must be ResourceLimit, not a pass.
    let mut d = oscillator_point_source_1d().unwrap();
    d.pres.set_rewrite_term_limit(1);
    assert_eq!(d.build().err(), Some(PE::ResourceLimit));
    assert_eq!(run_case(&d).refused, Some(PE::ResourceLimit));
}

#[test]
fn a_rule_violated_only_in_its_imaginary_part_is_caught() {
    // x -> x + i holds in the real part at any point (the difference is -i), not in the imaginary part.
    let mut d = point_source_1d().unwrap();
    d.pres.add_rule(&[("x", 1)], g("x", 1).add(&g("i", 1))).unwrap();
    assert_eq!(d.build().err(), Some(PE::PointViolatesRule { rule: 1 }));
}

#[test]
fn an_undeclared_generator_in_a_derivative_value_is_refused() {
    let mut d = point_source_1d().unwrap();
    d.pres.set_derivative("q", "t", g("ghost", 1));
    assert_eq!(
        d.build().err(),
        Some(PE::UnknownGenerator { generator: "ghost".into(), place: "derivative_q_t".into() })
    );
}

#[test]
fn the_closed_form_row_fails_when_the_start_values_are_wrong() {
    // phi + kk has the same residuals as phi (a constant phase), so every other check of the
    // closed-form row passes; only the start condition phi = 0 at t = 0 fails.
    let base = constant_start_classical_evolution().unwrap();
    let ok = constant_start_closed_form_row_for(&base, &constant_start_closed_form());
    assert!(ok.passed);
    let mut d = base.clone();
    d.pres.constants(&["kk"]).unwrap();
    d.point.insert("kk".to_string(), r(1, 1));
    d.phi = d.phi.add(&g("kk", 1));
    let rep = constant_start_closed_form_row_for(&d, &constant_start_closed_form());
    assert!(rep.refused.is_none(), "{:?}", rep.refused);
    assert!(rep.hj && rep.continuity);
    assert_eq!(rep.other, Some(("closed_form_identity", true)));
    assert_eq!(rep.value, Some(r(18, 125)));
    assert!(!rep.passed);
}
