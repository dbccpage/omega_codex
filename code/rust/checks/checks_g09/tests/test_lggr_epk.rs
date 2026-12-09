use checks_g09::lggr_epk::*;
use serde_json::{json, Value};
use std::{fs, path::PathBuf};
fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../..")
}
const DIR: &str = "dag/derivations/09_information/lggr_i_p3_reference_engine";
const LEAN_DIR: &str = "lean4/DerivationSources/N09Information/LggrIP3ReferenceEngine";
fn reference() -> Value {
    serde_json::from_slice(&fs::read(root().join(DIR).join("original_reference.json")).unwrap())
        .unwrap()
}
fn bits(v: &Value) -> f64 {
    let s = v.as_str().unwrap();
    let mut b = [0u8; 8];
    for i in 0..8 {
        b[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()
    }
    f64::from_le_bytes(b)
}
fn near(a: f64, b: f64) {
    assert!(
        a.is_finite() && b.is_finite() && (a - b).abs() <= 32. * f64::EPSILON * b.abs().max(1.),
        "{a:?} != {b:?}"
    )
}
fn traces(n: usize, mut ix: usize) -> Vec<EvaluatorVerdictTriple> {
    let mut words = vec![0; n];
    for i in (0..n).rev() {
        words[i] = ix % 8;
        ix /= 8
    }
    words
        .into_iter()
        .map(|w| EvaluatorVerdictTriple::from_bools(w & 4 != 0, w & 2 != 0, w & 1 != 0))
        .collect()
}
fn seg(start: &str, end: &str, action: &str, a: f64, c: f64, r: f64, p: f64) -> TrajectorySegment {
    TrajectorySegment::new(
        State::new(start),
        State::new(end),
        if action.is_empty() {
            vec![]
        } else {
            vec![action.into()]
        },
        c,
        r,
        p,
        a,
        PythonJsonMetadata(json!({})),
    )
    .unwrap()
}
fn sides() -> (
    Vec<TrajectorySegment>,
    Vec<TrajectorySegment>,
    Vec<ComposedTrajectory>,
) {
    let l = (0..2)
        .map(|i| seg("a", "b", &format!("l{i}"), 0., 0., 0., 1.))
        .collect::<Vec<_>>();
    let r = (0..2)
        .map(|i| seg("b", "c", &format!("r{i}"), 0., 0., 0., 1.))
        .collect::<Vec<_>>();
    let cs = l
        .iter()
        .flat_map(|x| {
            r.iter()
                .map(move |y| ComposedTrajectory::new(x.clone(), y.clone()).unwrap())
        })
        .collect();
    (l, r, cs)
}
fn tag(v: &BoundaryViolation) -> &'static str {
    use BoundaryViolation::*;
    match v {
        OutsideSlice { .. } => "OutsideSlice",
        DuplicateLeft { .. } => "DuplicateLeft",
        DuplicateRight { .. } => "DuplicateRight",
        DuplicateTrajectories { .. } => "DuplicateTrajectories",
        MissingPair { .. } => "MissingPair",
        DuplicatePair { .. } => "DuplicatePair",
        UndeclaredLeft { .. } => "UndeclaredLeft",
        UndeclaredRight { .. } => "UndeclaredRight",
        OutsideProduct { .. } => "OutsideProduct",
        IncompleteObserved { .. } => "IncompleteObserved",
        DuplicateObserved { .. } => "DuplicateObserved",
    }
}
#[test]
fn all_ordered_samples_match_source_counts_rates_and_failure_partition() {
    let r = reference();
    let rows = r["metrics"].as_array().unwrap();
    assert_eq!(rows.len(), 4680);
    let mut diffs = 0;
    for row in rows {
        let n = row[0].as_u64().unwrap() as usize;
        let ix = row[1].as_u64().unwrap() as usize;
        let ts = traces(n, ix);
        let report = EPKMetrics::compute(&ts).unwrap();
        EPKMetrics::validate_report(&report).unwrap();
        let want = &row[2];
        let counts = [
            report.sample_size,
            report.local_pass_count,
            report.global_pass_count,
            report.delta_sum,
            report.ngd_count,
            report.pgd_count,
            report.zdr_count,
        ];
        for (i, c) in counts.iter().enumerate() {
            assert_eq!(json!(c), want[i])
        }
        for (i, a) in [
            report.lpr,
            report.gpr,
            report.mean_delta_e,
            report.ngd_all,
            report.pgd,
            report.zdr,
            report.egd,
        ]
        .iter()
        .enumerate()
        {
            let b = bits(&want[7 + i]);
            near(*a, b);
            diffs += usize::from(a.to_bits() != b.to_bits());
        }
        match report.ngd_cond {
            None => assert!(want[14].is_null()),
            Some(a) => near(a, bits(&want[14])),
        }
        let (f, ng, lr) = EPKMetrics::failure_partition(&ts).unwrap();
        assert_eq!(json!([f, ng, lr]), row[3]);
        assert!(EPKMetrics::failure_partition_holds(&ts).unwrap());
        if ng > 0 && lr > 0 {
            assert!(EPKMetrics::ngd_below_failure_given_both_witnesses(&ts).unwrap())
        } else {
            assert!(EPKMetrics::ngd_below_failure_given_both_witnesses(&ts).is_err())
        }
    }
    println!("P3 metrics: 4680 ordered samples; rate bit differences={diffs}");
    assert!(EPKMetrics::compute(&[]).is_err());
    assert!(EPKMetrics::failure_partition(&[]).is_err());
}
#[test]
fn explicit_and_inferred_boundary_censuses_match_source() {
    let r = reference();
    let rows = r["boundaries"].as_array().unwrap();
    assert_eq!(rows.len(), 1377);
    let (l, rr, cs) = sides();
    let b = BoundarySlice::new([State::new("b")]);
    for row in rows {
        let ix = row[0].as_u64().unwrap() as usize;
        let lm = row[1].as_i64().unwrap();
        let rm = row[2].as_i64().unwrap();
        let ts = (0..4)
            .flat_map(|j| std::iter::repeat_n(cs[j].clone(), (ix / 3usize.pow((3 - j) as u32)) % 3))
            .collect::<Vec<_>>();
        let ls = l
            .iter()
            .enumerate()
            .filter(|(i, _)| lm & (1 << i) != 0)
            .map(|(_, s)| s.clone())
            .collect::<Vec<_>>();
        let rs = rr
            .iter()
            .enumerate()
            .filter(|(i, _)| rm & (1 << i) != 0)
            .map(|(_, s)| s.clone())
            .collect::<Vec<_>>();
        let result = b
            .validate_unique_decomposition(
                &ts,
                if lm < 0 { None } else { Some(&ls) },
                if rm < 0 { None } else { Some(&rs) },
            )
            .unwrap();
        assert_eq!(
            result.valid(),
            row[3].as_bool().unwrap(),
            "case {ix}/{lm}/{rm}"
        );
        assert_eq!(
            json!(result.violations.iter().map(tag).collect::<Vec<_>>()),
            row[4],
            "case {ix}/{lm}/{rm}"
        );
    }
    assert!(b
        .validate_unique_decomposition(&cs, Some(&l), None)
        .is_err());
    assert!(b
        .validate_unique_decomposition(&cs, None, Some(&rr))
        .is_err());
    let outside = BoundarySlice::new([State::new("elsewhere")])
        .validate_unique_decomposition(&cs, None, None)
        .unwrap();
    assert_eq!(outside.violations.len(), 4);
    assert!(outside
        .violations
        .iter()
        .all(|v| matches!(v, BoundaryViolation::OutsideSlice { .. })));
    println!("P3 G1: 1377 source rows matched, including reverse membership and duplicate pairs");
}
#[test]
fn detector_warns_from_actual_cut_and_preserves_flag_order() {
    let (l, _, cs) = sides();
    let terminal =
        ComposedTrajectory::new(l[0].clone(), seg("b", "b", "", 0., 0., 0., 1.)).unwrap();
    let empty_actions =
        ComposedTrajectory::new(l[0].clone(), seg("b", "c", "", 0., 1., 1., 1.)).unwrap();
    let b = BoundarySlice::new([State::new("b")]);
    let cuts: Vec<(Option<BoundarySlice>, Option<Vec<ComposedTrajectory>>)> = vec![
        (None, None),
        (Some(BoundarySlice::new([])), None),
        (Some(b.clone()), None),
        (Some(b.clone()), Some(vec![])),
        (Some(b.clone()), Some(vec![cs[0].clone()])),
        (Some(b.clone()), Some(vec![terminal.clone()])),
        (Some(b.clone()), Some(vec![terminal.clone(), cs[0].clone()])),
        (Some(b.clone()), Some(vec![empty_actions])),
        (
            Some(BoundarySlice::new([State::new("b"), State::new("c")])),
            Some(vec![terminal]),
        ),
    ];
    let r = reference();
    let rows = r["flags"].as_array().unwrap();
    assert_eq!(rows.len(), 657);
    for row in rows {
        let ts = traces(
            row[0].as_u64().unwrap() as usize,
            row[1].as_u64().unwrap() as usize,
        );
        let (b, c) = &cuts[row[2].as_u64().unwrap() as usize];
        let w = DetectorAdequacyGuard::audit(&ts, b.as_ref(), c.as_deref());
        assert_eq!(
            json!(w.iter().map(|x| x.value()).collect::<Vec<_>>()),
            row[3]
        );
        assert_eq!(
            w,
            DetectorAdequacyGuard::check(&ts, b.as_ref(), c.as_deref())
        );
    }
    assert_eq!(
        DetectorAdequacyStatus::TAUTOLOGICAL_COUPLING,
        DetectorAdequacyStatus::OBSERVED_AGREEMENT_SAMPLE_LEVEL
    );
    println!("P3 detector: 657 source rows matched; 9 actual cut variants");
}
#[test]
fn all_three_weight_modes_match_source_with_overflow_and_zero_coefficients() {
    let inputs = [
        (0., 0., 0., 1.),
        (0.4, 1., 0.2, 0.8),
        (0.6, 1.5, 0.3, 0.5),
        (1e308, 1e308, 1e308, 0.25),
        (1., 2., 3., 1e-300),
    ];
    let pars = [(1., 0., 0.), (0., 0., 0.), (0.3, 0.7, 0.2), (2., 3., 4.)];
    let r = reference();
    let rows = r["weights"].as_array().unwrap();
    assert_eq!(rows.len(), 480);
    let mut diffs = 0;
    for row in rows {
        let (a, c, r, p) = inputs[row[0].as_u64().unwrap() as usize];
        let (beta, lam, mu) = pars[row[1].as_u64().unwrap() as usize];
        let mode = row[2].as_str().unwrap();
        let v = row[3].as_u64().unwrap();
        let e1 = VerdictInput::Integer(((v >> 2) & 1) as i128);
        let e2 = VerdictInput::Integer(((v >> 1) & 1) as i128);
        let eg = VerdictInput::Integer((v & 1) as i128);
        let l = seg("a", "b", "left", a, c, r, p);
        let rr = seg("b", "c", "right", a, c, r, p);
        let co = ComposedTrajectory::new(l.clone(), rr.clone()).unwrap();
        let o = KernelOptions::parse(mode, beta, lam, mu).unwrap();
        let k = compute_kernel_with_options(&[l, rr], |_| e1, o).unwrap();
        let mut es = EvaluatorSet {
            eval_1: |_: &TrajectorySegment| e1,
            eval_2: |_: &TrajectorySegment| e2,
            eval_g: |_: &ComposedTrajectory| eg,
        };
        let residual = compute_evaluator_residual_with_options(&[co], &mut es, o).unwrap();
        for (a, b) in [(k, bits(&row[4])), (residual, bits(&row[5]))] {
            near(a, b);
            diffs += usize::from(a.to_bits() != b.to_bits());
        }
    }
    println!("P3 weights: 480 kernel/residual source pairs matched; bit differences={diffs}");
}
fn synthetic_report(n: i64, ng: i64, pg: i64, l: i64) -> MetricReport {
    MetricReport {
        sample_size: n,
        lpr: l as f64 / n as f64,
        gpr: (l + pg - ng) as f64 / n as f64,
        mean_delta_e: (pg - ng) as f64 / n as f64,
        ngd_all: ng as f64 / n as f64,
        ngd_cond: if l == 0 {
            None
        } else {
            Some(ng as f64 / l as f64)
        },
        pgd: pg as f64 / n as f64,
        zdr: (n - ng - pg) as f64 / n as f64,
        egd: (ng + pg) as f64 / n as f64,
        ngd_count: ng,
        pgd_count: pg,
        zdr_count: n - ng - pg,
        local_pass_count: l,
        global_pass_count: l + pg - ng,
        delta_sum: pg - ng,
    }
}
#[test]
fn complete_report_validation_matches_source_realizability_and_rejects_corruption() {
    let r = reference();
    let rows = r["report_feasibility"].as_array().unwrap();
    assert_eq!(rows.len(), 754);
    for row in rows {
        let n = row[0].as_i64().unwrap();
        let ng = row[1].as_i64().unwrap();
        let pg = row[2].as_i64().unwrap();
        let l = row[3].as_i64().unwrap();
        let got = EPKMetrics::validate_report(&synthetic_report(n, ng, pg, l)).is_ok();
        assert_eq!(got, row[4].as_bool().unwrap());
        assert_eq!(got, ng <= l && pg <= n - l);
    }
    let good = EPKMetrics::compute(&make_five_trace_phone_test()).unwrap();
    let raw = good.to_json();
    assert_eq!(MetricReport::from_json(&raw).unwrap(), good);
    let mut killed = 0;
    for key in [
        "sample_size",
        "local_pass_count",
        "global_pass_count",
        "delta_sum",
        "ngd_count",
        "pgd_count",
        "zdr_count",
    ] {
        for bad in [json!(true), json!(1.0), json!("1"), Value::Null] {
            let mut m = raw.clone();
            m[key] = bad;
            assert!(MetricReport::from_json(&m).is_err(), "{key}");
            killed += 1;
        }
        let mut m = raw.clone();
        m[key] = json!(-9);
        assert!(EPKMetrics::validate_report(&MetricReport::from_json(&m).unwrap()).is_err());
        killed += 1;
    }
    for key in [
        "lpr",
        "gpr",
        "mean_delta_e",
        "ngd_all",
        "pgd",
        "zdr",
        "egd",
        "ngd_cond",
    ] {
        let mut m = raw.clone();
        m[key] = json!(0.123);
        assert!(
            EPKMetrics::validate_report(&MetricReport::from_json(&m).unwrap()).is_err(),
            "{key}"
        );
        killed += 1;
    }
    let mut m = good.clone();
    m.lpr = 0.7;
    m.gpr = 0.3;
    EPKMetrics::verify_identities(&m).unwrap();
    assert!(EPKMetrics::validate_report(&m).is_err());
    let mut m = good.clone();
    m.ngd_cond = None;
    assert!(EPKMetrics::validate_report(&m).is_err());
    let mut m = good.clone();
    m.mean_delta_e = f64::NAN;
    assert!(EPKMetrics::verify_identities(&m).is_err());
    let mut m = good.clone();
    m.ngd_cond = Some(f64::NAN);
    assert!(EPKMetrics::verify_identities(&m).is_err());
    println!(
        "P3 reports: 754 realizability rows matched; {killed} malformed-field controls rejected"
    );
}

#[test]
fn state_path_metadata_and_constructor_contracts() {
    let s = State::new("a");
    assert_eq!(s.id(), "a");
    let l: PathSegment =
        TrajectorySegment::with_defaults(s.clone(), State::new("b"), vec!["l".into()]);
    assert_eq!(l.source(), &s);
    assert_eq!(l.target().id(), "b");
    assert_eq!(
        (l.cost(), l.risk(), l.proposal_prob(), l.action()),
        (0., 0., 1., 0.)
    );
    let rr = seg("b", "c", "r", 0.6, 1.5, 0.3, 0.5);
    let comp: ComposedPath =
        ComposedTrajectory::new(seg("a", "b", "l", 0.4, 1., 0.2, 0.8), rr.clone()).unwrap();
    assert_eq!(comp.start_state().id(), "a");
    assert_eq!(comp.intermediate_state().id(), "b");
    assert_eq!(comp.end_state().id(), "c");
    assert_eq!(comp.combined_actions(), vec!["l", "r"]);
    assert_eq!(
        (
            comp.total_raw_action(),
            comp.total_cost(),
            comp.total_risk(),
            comp.proposal_product()
        ),
        (1., 2.5, 0.5, 0.4)
    );
    let _: Trajectory = comp;
    assert_eq!(
        ComposedTrajectory::new(rr, l.clone()).unwrap_err(),
        EpkError::BoundaryMismatch
    );
    let mut rejected = 0;
    for field in 0..3 {
        for bad in [-1., f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            let mut v = [0.; 3];
            v[field] = bad;
            assert!(TrajectorySegment::new(
                State::new("a"),
                State::new("b"),
                vec![],
                v[0],
                v[1],
                1.,
                v[2],
                ()
            )
            .is_err());
            rejected += 1;
        }
    }
    for p in [0., -1., 1.01, f64::NAN, f64::INFINITY] {
        assert!(TrajectorySegment::new(
            State::new("a"),
            State::new("b"),
            vec![],
            0.,
            0.,
            p,
            0.,
            ()
        )
        .is_err());
        rejected += 1;
    }
    let (_, right, _) = sides();
    let b = BoundarySlice::new([State::new("b")]);
    for row in reference()["metadata"].as_array().unwrap() {
        let make = |meta: Value| {
            TrajectorySegment::new(
                State::new("a"),
                State::new("b"),
                vec!["same".into()],
                0.,
                0.,
                1.,
                0.,
                PythonJsonMetadata(meta),
            )
            .unwrap()
        };
        let a = make(row[0].clone());
        let c = make(row[1].clone());
        assert_eq!(a == c, row[2].as_bool().unwrap());
        let ts = vec![
            ComposedTrajectory::new(a.clone(), right[0].clone()).unwrap(),
            ComposedTrajectory::new(c.clone(), right[0].clone()).unwrap(),
        ];
        let out = b
            .validate_unique_decomposition(&ts, Some(&[a, c]), Some(&right[..1]))
            .unwrap();
        assert_eq!(out.valid(), row[3].as_bool().unwrap());
        assert_eq!(
            json!(out.violations.iter().map(tag).collect::<Vec<_>>()),
            row[4]
        );
    }
    assert_eq!(
        PythonJsonMetadata(json!({"v":[true,1,1.0]})),
        PythonJsonMetadata(json!({"v":[1.0,true,1]}))
    );
    assert_ne!(
        PythonJsonMetadata(json!(9007199254740993u64)),
        PythonJsonMetadata(json!(9007199254740992f64))
    );
    println!("P3 construction: {rejected} invalid scalar controls rejected; metadata affects pair identity");
}
#[test]
fn strict_verdicts_every_call_form_and_aliases() {
    for v in 0..8 {
        let a = VerdictInput::Integer((v >> 2) & 1);
        let b = VerdictInput::Integer((v >> 1) & 1);
        let g = VerdictInput::Integer(v & 1);
        let t = EvaluatorVerdictTriple::new(a, b, g).unwrap();
        let want = (v & 1) - (((v >> 2) & 1) * ((v >> 1) & 1));
        assert_eq!(t.delta_eval() as i128, want);
        assert_eq!(t.defect_kind() as i8, t.delta_eval());
        assert_eq!(t.is_ngd(), want == -1);
        assert_eq!(t.is_pgd(), want == 1);
        assert_eq!(t.is_zdr(), want == 0);
        assert_eq!(t.is_lrgr(), !t.local_product() && !t.eg());
        assert_eq!(t.is_global_failure(), !t.eg());
        let forms = [
            DefectArguments {
                gamma1: Some(FirstArgument::Triple(t)),
                ..Default::default()
            },
            DefectArguments {
                gamma1: Some(FirstArgument::Verdict(a)),
                gamma2: Some(b),
                e1: Some(g),
                ..Default::default()
            },
            DefectArguments {
                e1: Some(a),
                e2: Some(b),
                eg: Some(g),
                ..Default::default()
            },
            DefectArguments {
                gamma1: Some(FirstArgument::Verdict(a)),
                gamma2: Some(b),
                eg: Some(g),
                ..Default::default()
            },
        ];
        for args in forms {
            assert_eq!(calculate_evaluator_defect(args).unwrap() as i128, want)
        }
        assert!(calculate_evaluator_defect(DefectArguments {
            gamma1: Some(FirstArgument::Triple(t)),
            eg: Some(g),
            ..Default::default()
        })
        .is_err());
    }
    for bad in [
        VerdictInput::Integer(-1),
        VerdictInput::Integer(2),
        VerdictInput::Float(0.),
        VerdictInput::Float(1.),
        VerdictInput::Float(f64::NAN),
        VerdictInput::Other,
    ] {
        assert!(EvaluatorVerdictTriple::new(
            bad,
            VerdictInput::Bool(true),
            VerdictInput::Bool(false)
        )
        .is_err());
        assert!(EvaluatorVerdictTriple::new(
            VerdictInput::Bool(true),
            bad,
            VerdictInput::Bool(false)
        )
        .is_err());
        assert!(EvaluatorVerdictTriple::new(
            VerdictInput::Bool(true),
            VerdictInput::Bool(false),
            bad
        )
        .is_err());
        assert!(product_of_experts_pass(&[VerdictInput::Integer(0), bad]).is_err());
    }
    assert!(calculate_evaluator_defect(DefectArguments::default()).is_err());
    let report: MetricsResult = EPKMetrics::compute(&make_five_trace_phone_test()).unwrap();
    assert_eq!(report.expected_gluing_defect(), -0.4);
    assert_eq!(report.ngd(), 0.4);
    assert_eq!(
        report.rke(),
        (0.4, CompatibilityWarning::DeprecatedMetricRke)
    );
}
#[test]
fn kernel_defaults_aliases_callback_order_and_validation() {
    let l = seg("a", "b", "l", 0.4, 1., 0.2, 0.25);
    let r = seg("b", "c", "r", 0.6, 1.5, 0.3, 0.25);
    let cs = [ComposedTrajectory::new(l.clone(), r).unwrap()];
    let ts = [l];
    let one = |_: &TrajectorySegment| VerdictInput::Integer(1);
    let zero = |_: &ComposedTrajectory| VerdictInput::Integer(0);
    let mut es: Evaluator<_, _, _> = EvaluatorSet {
        eval_1: one,
        eval_2: one,
        eval_g: zero,
    };
    near(calculate_epk(&ts, one).unwrap(), 0.25 * (-0.4_f64).exp());
    assert_eq!(
        calculate_epk(&ts, one),
        calculate_proposal_weighted_epk(&ts, one)
    );
    assert_eq!(
        calculate_action_epk(&ts, one, 0.7),
        EvaluatedPathKernel::compute_action_kernel(&ts, one, 0.7)
    );
    assert_eq!(
        calculate_proposal_cost_risk_epk(&ts, one, 0.2, 0.3),
        compute_proposal_cost_risk_kernel(&ts, one, 0.2, 0.3)
    );
    let action = calculate_evaluator_residual(&cs, &mut es).unwrap();
    near(action, -(-1_f64).exp());
    assert_eq!(
        Ok(action),
        calculate_action_evaluator_residual(&cs, &mut es, 1.)
    );
    assert_eq!(
        calculate_proposal_cost_risk_evaluator_residual(&cs, &mut es, 0.2, 0.3),
        compute_proposal_cost_risk_evaluator_residual(&cs, &mut es, 0.2, 0.3)
    );
    assert_eq!(
        calculate_hybrid_evaluator_residual(&cs, &mut es, 1., 0.2, 0.3),
        compute_hybrid_evaluator_residual(&cs, &mut es, 1., 0.2, 0.3)
    );
    near(
        compute_hybrid_kernel(&ts, one, 1., 0., 0.).unwrap(),
        compute_kernel(&ts, one).unwrap(),
    );
    for field in 0..3 {
        for bad in [-1., f64::NAN, f64::INFINITY] {
            let mut p = [1., 0., 0.];
            p[field] = bad;
            let o = KernelOptions {
                beta: p[0],
                lam: p[1],
                mu: p[2],
                mode: KernelMode::Action,
            };
            assert!(compute_kernel_with_options(
                &ts,
                |_| panic!("invalid coefficients called evaluator"),
                o
            )
            .is_err());
            assert!(compute_evaluator_residual_with_options(&cs, &mut es, o).is_err());
        }
    }
    assert!(KernelOptions::parse("invalid", 1., 0., 0.).is_err());
    assert!(compute_kernel(&ts, |_| VerdictInput::Float(1.)).is_err());
    assert_eq!(compute_kernel::<PythonJsonMetadata, _>(&[], one), Ok(0.));
    let order = std::cell::RefCell::new(Vec::new());
    let mut ordered = EvaluatorSet {
        eval_1: |_: &TrajectorySegment| {
            order.borrow_mut().push(1);
            VerdictInput::Float(1.)
        },
        eval_2: |_: &TrajectorySegment| {
            order.borrow_mut().push(2);
            VerdictInput::Integer(1)
        },
        eval_g: |_: &ComposedTrajectory| {
            order.borrow_mut().push(3);
            VerdictInput::Integer(0)
        },
    };
    assert!(compute_evaluator_residual(&cs, &mut ordered).is_err());
    assert_eq!(*order.borrow(), vec![1, 2, 3]);
}
#[test]
fn algebraic_helpers_reuse_existing_models_and_retain_source_limits() {
    let mut cases = 0;
    for a in 0..2 {
        for b in 0..2 {
            for delta in [-1., 0., 1.] {
                for w1 in [1., 2., 3.] {
                    for w2 in [1., 2., 4.] {
                        for dw in [-2., 0., 3.] {
                            let got = four_term_contribution(
                                VerdictInput::Integer(a),
                                VerdictInput::Integer(b),
                                w1,
                                w2,
                                delta,
                                dw,
                            )
                            .unwrap();
                            assert_eq!(got, (a as f64 * b as f64 + delta) * (w1 * w2 + dw));
                            cases += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(four_term_contribution(
        VerdictInput::Float(1.),
        VerdictInput::Integer(1),
        2.,
        3.,
        0.,
        0.
    )
    .is_err());
    assert!(four_term_contribution(
        VerdictInput::Integer(1),
        VerdictInput::Integer(1),
        2.,
        3.,
        2.,
        0.
    )
    .is_err());
    assert!(four_term_contribution(
        VerdictInput::Integer(1),
        VerdictInput::Integer(1),
        f64::NAN,
        3.,
        0.,
        0.
    )
    .is_err());
    assert_eq!(
        evaluate_composition(1., 2.).unwrap(),
        (1., 1. / (1. + 1e-12))
    );
    assert_eq!(
        evaluate_composition_with_epsilon(0., 1., 0.),
        Err(EpkError::ZeroDenominator)
    );
    assert!(evaluate_composition(f64::NAN, 1.).unwrap().0.is_nan());
    let m = MultiChannelDefect {
        delta_eval: 999,
        delta_cost: 2.,
        delta_risk: 3.,
        delta_prop: 4.,
        delta_action: 999.,
    };
    assert_eq!(m.total_effective_defect(5., 6.), 32.);
    assert!(ReliabilityModels::product_of_experts_pass(&[]).unwrap());
    assert!(
        !ReliabilityModels::mixture_of_experts_pass(&[VerdictInput::Integer(1)], &[0.], 0.)
            .unwrap()
    );
    assert!(ReliabilityModels::mixture_of_experts_pass(
        &[VerdictInput::Integer(1), VerdictInput::Integer(0)],
        &[1e308, 1e308],
        0.5
    )
    .unwrap());
    assert!(
        ReliabilityModels::normalized_product_of_experts(&[vec![1., 0.], vec![0., 1.]]).is_err()
    );
    let distribution = ReliabilityModels::normalized_product_of_experts(&[
        vec![1e-300, 1e-300],
        vec![1e-300, 2e-300],
    ])
    .unwrap();
    near(distribution.iter().sum(), 1.);
    // Log-domain aggregation at 1e-300 has cancellation error; this is not a 32-epsilon exact-ratio theorem.
    assert!((distribution[1] - 2. / 3.).abs() < 1e-12);
    assert!(ReliabilityModels::activation_density_foc(
        0.5, 2., 1., 1., 1e-4
    ));
    assert!(!activation_density_foc(0.5, 2., 1., 1., 0.));
    let par = Parameters::default();
    assert_eq!(
        ReliabilityModels::find_optimal_activation_density(par),
        find_optimal_activation_density(par)
    );
    assert_eq!(
        ReliabilityModels::activation_density_curve(&[0., 0.5, 1.], par),
        activation_density_curve(&[0., 0.5, 1.], par)
    );
    // Preserve and expose source limitations: a caller-supplied NaN tolerance skips floating discrepancies.
    let mut report = EPKMetrics::compute(&make_five_trace_phone_test()).unwrap();
    report.lpr = 0.7;
    report.gpr = 0.3;
    assert!(EPKMetrics::validate_report(&report).is_err());
    assert!(EPKMetrics::validate_report_with_tolerance(&report, f64::NAN).is_err()); // conditional bound still rejects NaN tolerance
    assert!(EPKMetrics::verify_identities_with_tolerance(&report, f64::NAN).is_ok());
    println!("P3 algebra: {cases} four-term cases; existing activation/expert APIs reused");
}

fn check_lean_row(line: &str) -> Result<(usize, usize), String> {
    let cells: Vec<_> = line.split(',').collect();
    if cells.len() != 13 || cells[0] != "P3" {
        return Err("row shape".into());
    }
    let nums = cells[1..]
        .iter()
        .map(|s| s.parse::<i64>().map_err(|_| "integer".to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    let n = nums[0];
    let ix = nums[1];
    if !(1..=4).contains(&n) || ix < 0 || ix >= 8_i64.pow(n as u32) {
        return Err("case domain".into());
    }
    let ts = traces(n as usize, ix as usize);
    let r = EPKMetrics::compute(&ts).map_err(|e| format!("{e:?}"))?;
    let (f, _, lr) = EPKMetrics::failure_partition(&ts).map_err(|e| format!("{e:?}"))?;
    let expected = [
        r.sample_size,
        r.local_pass_count,
        r.global_pass_count,
        r.delta_sum,
        r.ngd_count,
        r.pgd_count,
        r.zdr_count,
        r.ngd_count + r.pgd_count,
        f as i64,
        lr as i64,
    ];
    if nums[2..] != expected {
        return Err("Lean/Rust count difference".into());
    }
    Ok((n as usize, ix as usize))
}
fn check_lean_walk(text: &str) -> Result<(), String> {
    let mut seen = std::collections::BTreeSet::new();
    for line in text.lines().filter(|s| s.starts_with("P3,")) {
        let key = check_lean_row(line)?;
        if !seen.insert(key) {
            return Err("duplicate case".into());
        }
    }
    if seen.len() != 4680 {
        return Err("incomplete census".into());
    }
    Ok(())
}
#[test]
fn actual_lean_proofs_and_full_ordered_count_census() {
    use sha2::{Digest, Sha256};
    use std::process::Command;
    let reuse: Value =
        serde_json::from_slice(&fs::read(root().join(DIR).join("proof_reuse.json")).unwrap())
            .unwrap();
    let rows = reuse["reused"].as_array().unwrap();
    assert_eq!(rows.len(), 21);
    let mut modules = std::collections::BTreeSet::new();
    for row in rows {
        let bytes = fs::read(root().join(row["file"].as_str().unwrap())).unwrap();
        assert_eq!(
            format!("{:x}", Sha256::digest(bytes)),
            row["sha256"].as_str().unwrap()
        );
        modules.insert(row["module"].as_str().unwrap());
    }
    assert_eq!(modules.len(), 13);
    let build = Command::new("lake")
        .arg("build")
        .args(modules)
        .current_dir(root())
        .output()
        .expect("pinned Lean toolchain required");
    assert!(
        build.status.success(),
        "{}{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    println!("{}", String::from_utf8_lossy(&build.stdout));
    let output = Command::new("lake")
        .args(["env", "lean", "--run"])
        .arg(root().join(LEAN_DIR).join("P3Oracle.lean"))
        .current_dir(root())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    for row in rows {
        let name = row["theorem"].as_str().unwrap();
        assert!(
            text.lines().any(
                |line| line.strip_prefix(name).is_some_and(|rest| rest.is_empty()
                    || rest.starts_with(' ')
                    || rest.starts_with(':')
                    || rest.starts_with(".{"))
            ),
            "missing type header for {name}"
        );
        let ax = text
            .lines()
            .filter(|l| l.starts_with(&format!("'{name}' ")))
            .collect::<Vec<_>>();
        assert_eq!(ax.len(), 1, "{name}");
        if !ax[0].contains("does not depend on any axioms") {
            let suffix = ax[0]
                .split("depends on axioms: [")
                .nth(1)
                .unwrap()
                .trim_end_matches(']');
            assert!(
                suffix
                    .split(", ")
                    .all(|a| ["propext", "Quot.sound"].contains(&a)),
                "{}",
                ax[0]
            );
        }
    }
    check_lean_walk(&text).unwrap();
    let lines = text
        .lines()
        .filter(|s| s.starts_with("P3,"))
        .collect::<Vec<_>>();
    for line in &lines {
        let mut cols = line.split(',').map(str::to_string).collect::<Vec<_>>();
        cols[3] = "99".into();
        assert!(check_lean_row(&cols.join(",")).is_err());
    }
    assert!(check_lean_walk(&lines[1..].join(
        "
"
    ))
    .is_err());
    assert!(check_lean_walk(
        &(text.clone()
            + lines[0]
            + "
")
    )
    .is_err());
    println!("{text}");
    println!("P3 Lean: 21 reused declarations; 4680 exact rows matched; 4680 changed rows plus missing/duplicate census controls rejected.");
}

#[test]
fn full_composition_across_boundaries_and_metadata_hash_contract() {
    use std::hash::{Hash, Hasher};
    let hash = |s: &TrajectorySegment| {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        s.hash(&mut h);
        h.finish()
    };
    let make = |z: f64, metadata| {
        TrajectorySegment::new(
            State::new("a"),
            State::new("b"),
            vec!["l".into()],
            z,
            0.,
            1.,
            z,
            PythonJsonMetadata(metadata),
        )
        .unwrap()
    };
    let a = make(0., json!({"v":1}));
    let b = make(-0., json!({"v":true}));
    let c = make(0., json!({"v":2}));
    assert_eq!(a, b);
    assert_ne!(a, c);
    assert_eq!(hash(&a), hash(&b));
    assert_eq!(hash(&a), hash(&c));
    let r = seg("b", "c", "r", 0., 0., 0., 1.);
    let one = ComposedTrajectory::new(a.clone(), r.clone()).unwrap();
    let report = BoundarySlice::new([State::new("b")])
        .validate_unique_decomposition(
            &[one.clone()],
            Some(&[a.clone(), b]),
            Some(&[r.clone(), r.clone()]),
        )
        .unwrap();
    assert_eq!(
        report.violations,
        vec![
            BoundaryViolation::DuplicateLeft {
                declared: 2,
                unique: 1
            },
            BoundaryViolation::DuplicateRight {
                declared: 2,
                unique: 1
            }
        ]
    );
    let outside = BoundarySlice::new([])
        .validate_unique_decomposition(&[one], Some(&[a]), Some(&[r]))
        .unwrap();
    assert_eq!(
        outside.violations,
        vec![
            BoundaryViolation::OutsideSlice { trajectory: 0 },
            BoundaryViolation::OutsideProduct { trajectory: 0 }
        ]
    );
    let mut total = 0;
    for mode in VALID_KERNEL_MODES {
        let opts = KernelOptions::parse(mode, 0.7, 0.3, 0.2).unwrap();
        for mask in 0..16 {
            let mut compositions = vec![];
            let mut left_all = vec![];
            let mut right_all = vec![];
            let mut composed_sum = 0.;
            let mut direct = 0.;
            for mid in ["b", "d"] {
                let ls = vec![
                    seg("a", mid, "l0", 0.2, 0.4, 0.1, 0.8),
                    seg("a", mid, "l1", 0.6, 0.1, 0.3, 0.5),
                ];
                let rs = vec![
                    seg(mid, "c", "r0", 0.3, 0.2, 0.2, 0.7),
                    seg(mid, "c", "r1", 0.7, 0.8, 0.1, 0.4),
                ];
                let e1 = |s: &TrajectorySegment| VerdictInput::Bool(s.actions()[0] == "l0");
                let e2 = |s: &TrajectorySegment| VerdictInput::Bool(s.actions()[0] == "r1");
                composed_sum += compute_kernel_with_options(&ls, e1, opts).unwrap()
                    * compute_kernel_with_options(&rs, e2, opts).unwrap();
                for (i, l) in ls.iter().enumerate() {
                    for (j, r) in rs.iter().enumerate() {
                        let accept = mask & (1 << (2 * i + j)) != 0;
                        // Independent direct expression; production residual uses combined quantities.
                        let action = if mode == "proposal_cost_risk" {
                            0.
                        } else {
                            0.7 * (l.action() + r.action())
                        };
                        let cost = if mode == "action" {
                            0.
                        } else {
                            0.3 * (l.cost() + r.cost()) + 0.2 * (l.risk() + r.risk())
                        };
                        let proposal = if mode == "action" {
                            1.
                        } else {
                            l.proposal_prob() * r.proposal_prob()
                        };
                        if accept {
                            direct += proposal * (-action - cost).exp();
                        }
                        compositions.push(ComposedTrajectory::new(l.clone(), r.clone()).unwrap());
                    }
                }
                left_all.extend(ls);
                right_all.extend(rs);
            }
            let boundary = BoundarySlice::new([State::new("b"), State::new("d")]);
            assert!(boundary
                .validate_unique_decomposition(&compositions, Some(&left_all), Some(&right_all))
                .unwrap()
                .valid());
            let mut eval = EvaluatorSet {
                eval_1: |s: &TrajectorySegment| VerdictInput::Bool(s.actions()[0] == "l0"),
                eval_2: |s: &TrajectorySegment| VerdictInput::Bool(s.actions()[0] == "r1"),
                eval_g: |s: &ComposedTrajectory| {
                    let i = usize::from(s.segment_1().actions()[0] == "l1");
                    let j = usize::from(s.segment_2().actions()[0] == "r1");
                    VerdictInput::Bool(mask & (1 << (2 * i + j)) != 0)
                },
            };
            near(
                compute_evaluator_residual_with_options(&compositions, &mut eval, opts).unwrap(),
                direct - composed_sum,
            );
            compositions.pop();
            assert!(!boundary
                .validate_unique_decomposition(&compositions, Some(&left_all), Some(&right_all))
                .unwrap()
                .valid());
            total += 1;
        }
    }
    println!("P3 composition: {total} two-boundary cases; missing-path controls rejected; metadata hash contract retained");
}

fn bound_bytes(bytes: &[u8], row: &Value) -> bool {
    use sha2::{Digest, Sha256};
    bytes.len() as u64 == row["bytes"].as_u64().unwrap()
        && format!("{:x}", Sha256::digest(bytes)) == row["sha256"].as_str().unwrap()
}
#[test]
fn source_inventory_and_execution_inputs_have_complete_custody() {
    use sha2::{Digest, Sha256};
    let manifest: Value =
        serde_json::from_slice(&fs::read(root().join("anomalon/omega_engine_operations/operations/cicd/receipts/hypothesis_h_review/lggr_relocation/lggr_epk_source_custody.json")).unwrap())
            .unwrap();
    assert_eq!(
        manifest["source_commit"],
        "5a132051a6ca5f44eed0d3e72c964d524b04208f"
    );
    assert_eq!(manifest["lggr_deletion_eligible"], false);
    let mut names = std::collections::BTreeSet::new();
    let mut killed = 0;
    for row in manifest["files"].as_array().unwrap() {
        let p = row["path"].as_str().unwrap();
        assert!(names.insert(p));
        let b = fs::read(root().join(p)).unwrap();
        assert!(bound_bytes(&b, row), "{p}");
        let mut mutant = b.clone();
        if mutant.is_empty() {
            mutant.push(0)
        } else {
            mutant[0] ^= 1;
        }
        assert!(!bound_bytes(&mutant, row));
        killed += 1;
    }
    let inv: Value =
        serde_json::from_slice(&fs::read(root().join(DIR).join("api_inventory.json")).unwrap())
            .unwrap();
    let source = fs::read_to_string(root().join(inv["source"].as_str().unwrap())).unwrap();
    assert_eq!(
        format!("{:x}", Sha256::digest(source.as_bytes())),
        inv["source_sha256"].as_str().unwrap()
    );
    let lines = source.split(char::from(10)).collect::<Vec<_>>();
    let api = inv["api"].as_array().unwrap();
    assert_eq!(api.len(), 139);
    let mut api_names = std::collections::BTreeSet::new();
    for item in api {
        assert!(api_names.insert(item["name"].as_str().unwrap()));
        let first = item["start_line"].as_u64().unwrap() as usize - 1;
        let end = item["end_line"].as_u64().unwrap() as usize;
        assert_eq!(
            format!(
                "{:x}",
                Sha256::digest(lines[first..end].join("\n").as_bytes())
            ),
            item["source_fragment_sha256"].as_str().unwrap()
        );
        assert!(root().join(item["rust_file"].as_str().unwrap()).is_file());
        assert!(item["rust_symbol"]
            .as_str()
            .unwrap()
            .starts_with("lggr_epk::"));
    }
    assert!(api_names.contains("VALID_KERNEL_MODES"));
    assert!(api_names.contains("DetectorAdequacyGuard.check"));
    assert!(api_names.contains("TrajectorySegment.metadata"));
    let tests = inv["tests"].as_array().unwrap();
    assert_eq!(tests.len(), 130);
    let mut test_ids = std::collections::BTreeSet::new();
    let mut counts = std::collections::BTreeMap::new();
    for item in tests {
        let p = item["path"].as_str().unwrap();
        let name = item["name"].as_str().unwrap();
        assert!(test_ids.insert((p, name)));
        let b = fs::read(root().join(p)).unwrap();
        assert_eq!(
            format!("{:x}", Sha256::digest(&b)),
            item["file_sha256"].as_str().unwrap()
        );
        let text = String::from_utf8(b).unwrap();
        assert!(text.contains(&format!("def {name}(")));
        let status = item["disposition"].as_str().unwrap();
        *counts.entry(status).or_insert(0usize) += 1;
        if status == "P3_SEMANTIC_COVERAGE" {
            assert!(!item["rust_checks"].as_array().unwrap().is_empty());
        }
        for check in item["rust_checks"].as_array().unwrap() {
            let (file, fun) = check
                .as_str()
                .unwrap()
                .split_once('#')
                .map_or((check.as_str().unwrap(), None), |(f, n)| (f, Some(n)));
            let s = fs::read_to_string(root().join(file)).unwrap();
            if let Some(n) = fun {
                assert!(s.contains(&format!("fn {n}(")), "{check}");
            }
        }
    }
    assert_eq!(counts["P3_SEMANTIC_COVERAGE"], 90);
    assert_eq!(counts["EXISTING_SEPARATE_DERIVATION"], 6);
    assert_eq!(counts["P2_OR_PUBLISHED_PACKAGE"], 22);
    assert_eq!(counts["PUBLISHED_PACKAGE_PRESERVED"], 12);
    let refdata = reference();
    assert_eq!(refdata["source_sha256"], inv["source_sha256"]);
    let driver_path = format!("{DIR}/execution/capture_driver.py.txt");
    let driver_row = manifest["files"]
        .as_array().unwrap().iter()
        .find(|row| row["path"].as_str() == Some(driver_path.as_str()))
        .expect("current capture driver must remain in the custody closure");
    let driver = fs::read(root().join(&driver_path)).unwrap();
    assert!(bound_bytes(&driver, driver_row));
    // PR #350 rewrote paths in the current driver. The reference records the
    // earlier bytes: check them in retained Git history, separately from the
    // current custody check. This does not replay the foreign execution.
    let historical_driver = std::process::Command::new("git")
        .current_dir(root())
        .args(["cat-file", "blob",
            "daa9cec2eb58801d859bf38ee8b737960dd1c066:dag/derivations/09_information/lggr_i_p3_reference_engine/execution/capture_driver.py.txt"])
        .output().unwrap();
    assert!(historical_driver.status.success(), "missing pre-relocation driver snapshot");
    assert_eq!(
        format!("{:x}", Sha256::digest(&historical_driver.stdout)),
        refdata["driver_sha256"].as_str().unwrap()
    );
    println!("P3 custody: 139 declarations; 130 classified source tests; {killed} changed-file controls rejected");
}
