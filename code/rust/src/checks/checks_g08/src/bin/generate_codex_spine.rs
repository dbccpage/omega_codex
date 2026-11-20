//! Usage: generate_codex_spine [--check]
//!   --check  exit 1 if docs/codex_spine.md differs from what would be written.
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(checks_g08::codex_spine::main(&args));
}
