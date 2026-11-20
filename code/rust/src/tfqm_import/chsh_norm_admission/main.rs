//! Print the exact CHSH norm-admission replay as JSON (the `finite_replay` block of
//! dag/derivations/evidence/chsh_norm_admission/verification.json). Usage: chsh_norm_admission_replay
//! AuthorityEffect: None.

fn main() {
    let replay = tfqm_chsh_norm_admission::replay().expect("the fixed witnesses replay");
    println!("{}", serde_json::to_string_pretty(&replay).expect("a JSON value serializes"));
}
