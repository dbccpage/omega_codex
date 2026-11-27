//! Build or check `dag/derivations/integration/legacy_2026-11-09/claim_registry.json`.
//! See `checks_g09::build_registry` for the rules and exit codes.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(checks_g09::build_registry::main(&args));
}
