//! Rational-turn Regge deficit check: prints the report as one JSON line (sorted
//! keys) and PASS or FAIL; exits 0 exactly when every comparison agrees.

fn main() {
    let code = checks_g06::regge_rational_turn::main_with(&mut std::io::stdout());
    std::process::exit(code);
}
