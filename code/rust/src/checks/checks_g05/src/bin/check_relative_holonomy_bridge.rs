//! `check_relative_holonomy_bridge`: see `checks_g05::relative_holonomy_bridge`.
#[cfg(feature = "grp_c")]
fn main() {
    std::process::exit(checks_g05::relative_holonomy_bridge::main(&checks_g05::cli_args()));
}

#[cfg(not(feature = "grp_c"))]
fn main() {
    eprintln!("check_relative_holonomy_bridge: built without feature grp_c");
    std::process::exit(2);
}
