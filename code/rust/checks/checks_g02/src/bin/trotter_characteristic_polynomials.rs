//! Self-check of the Trotter response-matrix calculator: the M=1 matrix at r = 1/10
//! (dimension, kernel, Rayleigh quotient, characteristic polynomial) and the M=1, M=2
//! closed forms. Exit 0 on success, 1 on a failed check. Takes no arguments.

fn main() {
    match checks_g02::trotter::self_check() {
        Ok(()) => println!("Trotter characteristic polynomial self-check passed successfully."),
        Err(msg) => {
            eprintln!("AssertionError: {msg}");
            std::process::exit(1);
        }
    }
}
