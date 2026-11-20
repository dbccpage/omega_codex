//! Replaces `scripts/check_gamma_reconciliation.py` (`[--json]`). Exit status 0 exactly when every valid
//! control is accepted and every adversarial control is refused by its own guard.

fn main() {
    std::process::exit(checks_g04::cli::case_main(
        "check_gamma_reconciliation",
        "Exact certificate checks for Gamma reconciliation, residual splitting, the closure premium and",
        checks_g04::gamma_reconciliation::run_cases,
    ));
}
