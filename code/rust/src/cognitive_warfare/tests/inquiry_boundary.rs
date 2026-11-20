use std::collections::{HashMap, HashSet};

use inquiry_boundary::{
    authorized, budget_stop, calibration, compare, compatible_bridges, decoder, eval_expanded,
    eval_old, terminal_contract_holds, BigInt, InquiryError, MandateFixture, Question, Verdict,
};

fn boolean_tables<const N: usize>() -> impl Iterator<Item = [bool; N]> {
    (0..1 << N).map(|bits| std::array::from_fn(|i| bits & (1 << (N - i - 1)) != 0))
}

fn comparison(
    left: i32,
    right: i32,
    tolerance: i32,
    evaluator: &str,
) -> inquiry_boundary::Evaluation {
    compare(
        Some(&BigInt::from(left)),
        Some(&BigInt::from(right)),
        &BigInt::from(tolerance),
        evaluator,
        "fixture",
        vec!["w1".into()],
        true,
    )
    .unwrap()
}

#[test]
fn test_same_inscription_different_carriers() {
    assert_eq!(decoder([("mark", false), ("mark", true)]), None);
    assert_eq!(
        decoder([("mark", true)]),
        Some(HashMap::from([("mark", true)]))
    );
}

#[test]
fn test_acceptance_blocks_interpretation_transport() {
    let transports: Vec<_> = (0..1).map(|target| [target]).collect();
    assert_eq!(transports, [[0]]);
    let source_accept = [0];
    let accepts = |target_accept: &[usize]| {
        transports.iter().any(|map| {
            source_accept
                .iter()
                .all(|&x| target_accept.contains(&map[x]))
        })
    };
    assert!(!accepts(&[]));
    assert!(accepts(&[0]));
}

#[test]
fn test_different_priors_bridge_and_failure() {
    let candidates = compatible_bridges(&[]);
    assert_eq!(candidates, [[false, true], [true, false]]);
    let survivors = compatible_bridges(&[(false, true)]);
    assert_eq!(survivors, [[true, false]]);

    // The sole survivor takes all of the retained mass for either positive prior.
    for weights in [[1, 3], [3, 1]] {
        let retained: Vec<_> = weights
            .into_iter()
            .zip(&candidates)
            .filter_map(|(w, table)| survivors.contains(table).then_some(w))
            .collect();
        assert_eq!(retained, [weights[1]]);
        assert_eq!(retained[0], retained.iter().sum::<i32>());
    }
    assert!(!survivors[0][1]);
    assert!(compatible_bridges(&[(false, true), (false, false)]).is_empty());
    assert_eq!(boolean_tables::<2>().filter(|table| table[0]).count(), 2);
}

#[test]
fn test_same_record_different_evaluators() {
    let strict = comparison(0, 3, 2, "strict");
    let loose = comparison(0, 3, 4, "loose");
    assert_eq!(strict.verdict, Verdict::Rejected);
    assert_eq!(loose.verdict, Verdict::Accepted);
    assert_ne!(strict.criterion, loose.criterion);
}

#[test]
fn test_accepted_without_mandate() {
    let result = comparison(2, 2, 0, "e");
    let mut mandate = MandateFixture {
        scope: result.scope.clone(),
        actions: HashSet::from(["use".into()]),
        valid: false,
    };
    assert!(!authorized(&result, "use", None));
    assert!(!authorized(&result, "use", Some(&mandate)));
    mandate.valid = true;
    mandate.scope = "other".into();
    assert!(!authorized(&result, "use", Some(&mandate)));
    mandate.scope = result.scope.clone();
    assert!(!authorized(&result, "different action", Some(&mandate)));
    assert!(authorized(&result, "use", Some(&mandate)));
    assert!(!authorized(
        &comparison(2, 3, 0, "e"),
        "use",
        Some(&mandate)
    ));
}

#[test]
fn test_current_question_future_question_and_postprocess() {
    let records: Vec<_> = boolean_tables::<2>().collect();
    assert!(decoder(records.iter().map(|r| (r[0], r[0]))).is_some());
    assert!(decoder(records.iter().map(|r| (r[0], r[1]))).is_none());
    for transform in boolean_tables::<2>() {
        assert!(decoder(records.iter().map(|r| (transform[usize::from(r[0])], r[1]))).is_none());
    }
    assert!(decoder(records.iter().map(|r| (*r, r[1]))).is_some());
}

#[test]
fn test_vocabulary_extension_supplied_not_discovered() {
    use Question::{Both, Const, First, Neg, Second};

    let atoms = [Const(false), Const(true), First];
    let mut formulas = atoms.to_vec();
    for left in &atoms {
        formulas.push(Neg(Box::new(left.clone())));
        for right in &atoms {
            formulas.push(Both(Box::new(left.clone()), Box::new(right.clone())));
        }
    }
    for question in formulas {
        for x in [false, true] {
            assert_eq!(
                eval_old(&question, (x, false)).unwrap(),
                eval_old(&question, (x, true)).unwrap()
            );
        }
    }
    assert_eq!(
        eval_old(&Second, (false, true)),
        Err(InquiryError::OutsideOldGrammar)
    );
    let invalid = Both(Box::new(Const(false)), Box::new(Second));
    assert_eq!(
        eval_old(&invalid, (false, true)),
        Err(InquiryError::OutsideOldGrammar)
    );
    assert_eq!(
        eval_expanded(&invalid, (false, true)),
        Err(InquiryError::OutsideOldGrammar)
    );
    assert_eq!(eval_expanded(&Second, (false, true)), Ok(true));
    assert_eq!(eval_expanded(&Second, (false, false)), Ok(false));
}

#[test]
fn test_shared_witness_is_one_root() {
    let result = compare(
        Some(&1.into()),
        Some(&1.into()),
        &0.into(),
        "e",
        "s",
        vec!["w".into(); 3],
        true,
    )
    .unwrap();
    assert_eq!(result.source_roots, ["w", "w", "w"]);
    assert_eq!(result.source_roots.iter().collect::<HashSet<_>>().len(), 1);
}

#[test]
fn test_local_global_obstruction() {
    let satisfaction: Vec<_> = boolean_tables::<3>()
        .map(|[a, b, c]| [a == b, b == c, c != a])
        .collect();
    for [first, second] in [[0, 1], [0, 2], [1, 2]] {
        assert!(satisfaction.iter().any(|r| r[first] && r[second]));
    }
    assert!(!satisfaction.iter().any(|r| r.iter().all(|&holds| holds)));
}

#[test]
fn test_negative_controls_vacuity_totality_circular_terminalizer() {
    assert_eq!(calibration(&[], &0.into()), Ok(Verdict::Insufficient));
    let partial = decoder([(0, false)]).unwrap();
    assert_eq!(partial.get(&1), None);
    assert_eq!(decoder::<i32, bool>([]), Some(HashMap::new()));
    assert!(!terminal_contract_holds(|_| true));
    assert!(terminal_contract_holds(|mask| mask.into_iter().all(|x| x)));
    assert!(terminal_contract_holds(|_| false));
    let evidence = [Some(false); 4];
    assert!(evidence.iter().all(Option::is_some));
    assert!(!evidence.iter().all(|item| *item == Some(true)));
}

#[test]
fn test_calibration_does_not_extrapolate() {
    let left = [0, 0];
    let right = [0, 1];
    let at = |context: bool| {
        let i = usize::from(context);
        [(BigInt::from(left[i]), BigInt::from(right[i]))]
    };
    assert_eq!(calibration(&at(false), &0.into()), Ok(Verdict::Accepted));
    assert_eq!(calibration(&at(true), &0.into()), Ok(Verdict::Rejected));
    assert_eq!(calibration(&at(true), &1.into()), Ok(Verdict::Accepted));
}

#[test]
fn test_stopping_is_separate_from_verdict() {
    let stopped = budget_stop("e", "s");
    assert_eq!(stopped.verdict, Verdict::Unresolved);
    assert_eq!(stopped.stop_reason, "budget_exhausted");
    let zero = BigInt::from(0);
    let missing = compare(None, Some(&zero), &zero, "e", "s", vec![], true).unwrap();
    assert_eq!(missing.verdict, Verdict::Insufficient);
    assert_eq!(missing.stop_reason, "comparison_returned");
    let no_bridge = compare(None, Some(&zero), &zero, "e", "s", vec![], false).unwrap();
    assert_eq!(no_bridge.verdict, Verdict::NoComparison);
}

#[test]
fn test_decoder_against_exhaustive_oracle() {
    let mut cases = 0;
    for reports in boolean_tables::<3>() {
        for question in boolean_tables::<3>() {
            let expected = boolean_tables::<2>()
                .any(|table| (0..3).all(|i| table[usize::from(reports[i])] == question[i]));
            assert_eq!(
                decoder(reports.into_iter().zip(question)).is_some(),
                expected
            );
            cases += 1;
        }
    }
    assert_eq!(cases, 64);
}

#[test]
fn rejects_invalid_criteria_and_empty_identifiers() {
    for (tolerance, evaluator, scope) in [(-1, "e", "s"), (0, "", "s"), (0, "e", "")] {
        assert_eq!(
            compare(
                None,
                None,
                &tolerance.into(),
                evaluator,
                scope,
                vec![],
                false
            ),
            Err(InquiryError::InvalidComparison)
        );
    }
    assert_eq!(
        calibration(&[], &(-1).into()),
        Err(InquiryError::NegativeTolerance)
    );
}

#[test]
fn integer_gap_is_exact_beyond_machine_width() {
    let left = BigInt::from(1) << 200_usize;
    let right = -&left;
    let exact_tolerance = BigInt::from(1) << 201_usize;
    let below = &exact_tolerance - 1;
    let accepted = compare(
        Some(&left),
        Some(&right),
        &exact_tolerance,
        "e",
        "s",
        vec![],
        true,
    )
    .unwrap();
    assert_eq!(accepted.verdict.as_str(), "accepted_under_criterion");
    assert_eq!(
        accepted.criterion,
        format!("absolute_gap <= {exact_tolerance}")
    );
    assert_eq!(calibration(&[(left, right)], &below), Ok(Verdict::Rejected));
}
