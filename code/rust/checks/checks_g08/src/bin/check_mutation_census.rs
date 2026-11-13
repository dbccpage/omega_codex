//! Usage: check_mutation_census [target name ...]   (default: every linked target)
fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(checks_g08::mutation_census::main(&args));
}
