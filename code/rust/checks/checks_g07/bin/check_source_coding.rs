//! Binary for the check of the same name; the computation is in the library module
//! `checks_g07::check_source_coding`.
//!
//! DAG ids: DER-501, DER-502. Lean mirrored: lean4/Computation/SourceCoding.lean (`kraft`,
//! `kraft_iff`, `kraft_converse`, `canon_spec`, `prefix_decode_unique` with `hnil`,
//! `source_coding_bound`, `shLen_spec`, `shLen_upper`, `shannon_lengths_cost`,
//! `shannon_code_exists`, the `fixture_*` theorems). A finite check, not a proof. Bounds: code
//! levels 0..3, canonical-code levels 0..4, sequences of at most 3 codewords, floor over 1..4
//! letters with counts 1..4 and lengths 0..3, Shannon table N <= 64, Shannon sources of 1..5
//! letters with counts 1..5. Adds the empty-word boundary of review item 77-A.
//! Ported from scripts/check_source_coding.py at c4247148381623c7006717dd558b4b81ae74f9e1.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(checks_g07::check_source_coding::main(&args));
}
