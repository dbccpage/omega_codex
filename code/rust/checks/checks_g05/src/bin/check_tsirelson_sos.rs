//! `check_tsirelson_sos`: see `checks_g05::tsirelson_sos`.
#[cfg(feature = "grp_a")]
fn main() {
    std::process::exit(checks_g05::tsirelson_sos::main(&checks_g05::cli_args()));
}

#[cfg(not(feature = "grp_a"))]
fn main() {
    eprintln!("check_tsirelson_sos: built without feature grp_a");
    std::process::exit(2);
}
