//! Exact check of classical population shadows of finite channels (see the module
//! `checks_g06::shadow_descent` for what is and is not checked).
//!
//! Usage: check_shadow_descent [--json]
//! Exit status 0 exactly when every valid control is accepted and every adversarial
//! control is refused; 1 otherwise; 2 on bad arguments.

const USAGE: &str = "usage: check_shadow_descent [-h] [--json]";

fn main() {
    let mut json = false;
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "--json" => json = true,
            "-h" | "--help" => {
                println!("{USAGE}");
                println!();
                println!("Exact check of classical population shadows of finite channels, the measure-and-prepare");
                println!();
                println!("options:");
                println!("  -h, --help  show this help message and exit");
                println!("  --json");
                return;
            }
            other => {
                eprintln!("{USAGE}");
                eprintln!("check_shadow_descent: error: unrecognized arguments: {other}");
                std::process::exit(2);
            }
        }
    }
    let rows = checks_g06::shadow_descent::run_cases();
    let (text, code) = checks_g06::shadow_descent::render(&rows, json);
    println!("{text}");
    std::process::exit(code);
}
