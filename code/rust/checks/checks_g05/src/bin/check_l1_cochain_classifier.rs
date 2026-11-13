//! `check_l1_cochain_classifier`: see `checks_g05::l1_cochain_classifier`.
#[cfg(feature = "grp_c")]
fn main() {
    std::process::exit(checks_g05::l1_cochain_classifier::main(&checks_g05::cli_args()));
}

#[cfg(not(feature = "grp_c"))]
fn main() {
    eprintln!("check_l1_cochain_classifier: built without feature grp_c");
    std::process::exit(2);
}
