//! Finite computation at the stated bound: selection burden over the 4^9 record laws, the host
//! readout, and the history-depth census. Prints the report as one JSON line, then PASS or
//! FAIL; exits 1 on a mismatch.

fn main() {
    let code = checks_g06::history_depth_selection::main_with(&mut std::io::stdout());
    std::process::exit(code);
}
