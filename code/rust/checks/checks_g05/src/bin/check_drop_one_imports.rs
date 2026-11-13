//! `check_drop_one_imports`: see `checks_g05::drop_one_imports`.
#[cfg(feature = "grp_b")]
fn main() {
    std::process::exit(checks_g05::drop_one_imports::main(&checks_g05::cli_args()));
}

#[cfg(not(feature = "grp_b"))]
fn main() {
    eprintln!("check_drop_one_imports: built without feature grp_b");
    std::process::exit(2);
}
