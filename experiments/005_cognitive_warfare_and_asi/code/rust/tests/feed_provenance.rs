//! One synthetic feed item with a provenance residual is never certified. AuthorityEffect: None.
use inquiry_boundary::finite_decisions::{Cost, Decision, Fixture, Target};
use serde_json::Value;

const CASE: &str = include_str!(
    "../../../dag/derivations/feed_provenance/fixtures/feed_item_provenance_residual_v1.json"
);

#[test]
fn feed_item_with_a_provenance_residual_is_never_certified() {
    let case: Value = serde_json::from_str(CASE).unwrap();
    assert_eq!(case["schema"], "omega.cogwar.feed-screen-case.v1");
    let seen: Vec<(String, &str, String)> = case["cases"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| {
            let receipt = Fixture::from_value(&c["fixture"])
                .unwrap()
                .solve(Cost::from(c["budget"].as_u64().unwrap()), Target::Action)
                .unwrap();
            let status = match receipt.decision {
                Decision::Certified { .. } => "certified",
                Decision::UnresolvedBudget { .. } => "unresolved_budget",
                Decision::Impossible { .. } => "impossible",
            };
            (
                c["case_id"].as_str().unwrap().to_owned(),
                status,
                c["expected"]["cogwar"].as_str().unwrap().to_owned(),
            )
        })
        .collect();
    assert_eq!(
        seen,
        vec![
            ("signature_absent".to_owned(), "impossible", "impossible".to_owned()),
            (
                "signature_priced_out".to_owned(),
                "unresolved_budget",
                "unresolved_budget".to_owned()
            ),
        ]
    );
}
