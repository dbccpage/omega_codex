//! Expected values come from `lean/HostFixtures.lean`, not from this engine.
use serde_json::Value;
use sg::domain::exact::Rat;
use sg::domain::game::{check_dual, defect, Game, RefusalCode};
use sg::domain::problem::Problem;

#[test]
fn rust_agrees_with_every_lean_case() {
    let text = include_str!("../fixtures/host_cases.jsonl");
    let mut verdicts = std::collections::BTreeSet::new();
    let mut count = 0;
    for line in text.lines() {
        let case: Value = serde_json::from_str(line).unwrap();
        let get = |k: &str| case[k].as_str().unwrap().to_owned();
        let problem: Problem = serde_json::from_value(case["problem"].clone()).unwrap();
        let section: Vec<Rat> = serde_json::from_value(case["section"].clone()).unwrap();
        let dual: Vec<Rat> = serde_json::from_value(case["dual"].clone()).unwrap();
        assert_eq!(defect(&problem, &section).unwrap().to_string(), get("defect"), "{line}");
        assert_eq!(Game::new(problem.clone()).defect().to_string(), get("initial_defect"), "{line}");
        let verdict = match check_dual(&problem, &section, &dual) {
            Ok(bound) => {
                assert_eq!(bound.to_string(), get("defect"));
                "OK".to_owned()
            }
            Err(r) => match r.code {
                RefusalCode::DualNotCirculation => "DUAL_NOT_CIRCULATION",
                RefusalCode::DualExceedsWeight => "DUAL_EXCEEDS_WEIGHT",
                RefusalCode::DualityGap => "DUALITY_GAP",
                other => panic!("unexpected {other:?}"),
            }
            .to_owned(),
        };
        assert_eq!(verdict, get("dual_verdict"), "{line}");
        verdicts.insert(verdict);
        count += 1;
    }
    assert_eq!((count, verdicts.len()), (160, 4));
}
