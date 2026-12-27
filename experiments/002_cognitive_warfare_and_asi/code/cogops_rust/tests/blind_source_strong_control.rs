use inquiry_boundary::blind_source::run_strong_comparison;

#[test]
fn full_paired_comparison_replays_the_committed_receipt() {
    let recorded: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../atlas/papers/004_cognitive_warfare_and_limits_of_knowing/institutional_darkening/receipts/ast06_strong_comparison.json"
        "../../../../atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/institutional_darkening/receipts/ast06_strong_comparison.json"
    ))
    .expect("valid AST-06 receipt");
    assert_eq!(run_strong_comparison().expect("fresh AST-06 comparison"), recorded);
}
