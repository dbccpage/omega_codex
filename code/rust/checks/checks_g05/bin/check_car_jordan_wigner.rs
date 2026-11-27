//! `check_car_jordan_wigner`: see `checks_g05::car_jordan_wigner`.
#[cfg(feature = "grp_b")]
fn main() {
    std::process::exit(checks_g05::car_jordan_wigner::main(&checks_g05::cli_args()));
}

#[cfg(not(feature = "grp_b"))]
fn main() {
    eprintln!("check_car_jordan_wigner: built without feature grp_b");
    std::process::exit(2);
}
