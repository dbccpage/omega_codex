//! Act VII status vocabulary in core_adversary. AuthorityEffect: None.

use core_adversary::specialization::{terminal_of_bout_status, BOUT_STATUSES};

#[test]
#[ignore = "BLOCKED_ON_DECISION D-wo_005-1"]
fn the_bout_statuses_use_check_passed() {
    assert!(BOUT_STATUSES.contains(&"CHECK_PASSED"));
    assert!(!BOUT_STATUSES.contains(&"AUTHORIZED"));
    assert_eq!(
        format!("{:?}", terminal_of_bout_status("CHECK_PASSED").unwrap()),
        "CheckPassed"
    );
    assert_eq!(
        terminal_of_bout_status("AUTHORIZED").unwrap_err().code,
        "LEGACY_BOUT_GATE_STATUS"
    );
}
