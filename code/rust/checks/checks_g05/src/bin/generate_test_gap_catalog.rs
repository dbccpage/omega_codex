//! `generate_test_gap_catalog`: see `checks_g05::test_gap_catalog`.
#[cfg(feature = "grp_d")]
fn main() {
    std::process::exit(checks_g05::test_gap_catalog::main(&checks_g05::cli_args()));
}

#[cfg(not(feature = "grp_d"))]
fn main() {
    eprintln!("generate_test_gap_catalog: built without feature grp_d");
    std::process::exit(2);
}
