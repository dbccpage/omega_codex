use std::path::Path;

fn main() {
    governance::verify_crate_contracts!();
    // The library and binaries live beside the other imported TFQM packages.
    let sources = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../src/tfqm_import")
        .canonicalize()
        .expect("locate TFQM sources");
    governance::buildtime::run(sources.to_str().expect("UTF-8 source path"), env!("CARGO_PKG_NAME"));
}
