//! Prints the classification of the four declared zero-equivalence tables as
//! indented JSON. Exit 0 on success, 1 if a declared case no longer classifies
//! as declared.

fn main() {
    match checks_g10::zero_equivalence_models::report() {
        Ok(report) => println!("{}", report.dumps_indent2()),
        Err(message) => {
            eprintln!("ValueError: {message}");
            std::process::exit(1);
        }
    }
}
