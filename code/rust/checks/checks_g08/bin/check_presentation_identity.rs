//! Spine rung 6 census (DER-700, DER-701). FINITE_COMPUTATION at the bounds listed in
//! `checks_g08::presentation_identity_census::BOUNDS`. Exit 0 on a pass, 1 on a failure.
use checks_g08::presentation_identity_census as c;

fn main() {
    match c::run(&c::EXPECTED) {
        Ok(lines) => {
            for l in lines {
                println!("{l}");
            }
            println!("verified: true (exhaustive at the listed bounds only)");
        }
        Err(e) => {
            eprintln!("FAILED: {e}");
            std::process::exit(1);
        }
    }
}
