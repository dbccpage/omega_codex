//! Adaptive witness-acquisition minimax against brute force at the census bounds.
//! Prints the report as one JSON line, then PASS or FAIL; exits 1 on a mismatch.

fn main() {
    std::process::exit(checks_g06::acquisition_minimax::main_with(&mut std::io::stdout()));
}
