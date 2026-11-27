//! Prints the Slice 6 finite-model report as JSON (indent 2); exits 1 on a failed check.

fn main() {
    match checks_g06::profile_preorder::run_all_checks() {
        Ok(report) => println!("{}", report.dumps(Some(2), false)),
        Err(e) => {
            eprintln!("ValueError: {e}");
            std::process::exit(1);
        }
    }
}
