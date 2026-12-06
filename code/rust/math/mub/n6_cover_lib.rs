//! Standalone zero-float 256-bit outward-rounded interval and exact cover-tree engine
//! for complex MUB(6).
//!
//! Strictly enforces zero unsafe code and zero floating-point arithmetic.

#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]

#[path = "n6_cover_tree.rs"]
pub mod cover_tree;
#[path = "n6_dita_torus_global.rs"]
pub mod dita_torus_global;
#[path = "n6_dita_witness.rs"]
pub mod dita_witness;
#[path = "n6_hadamard.rs"]
pub mod hadamard;
#[path = "n6_interval.rs"]
pub mod interval;
#[path = "n6_fourier_quantitative.rs"]
pub mod fourier_quantitative;
#[path = "n6_tao_collar.rs"]
pub mod tao_collar;
#[path = "n6_quartet_cover.rs"]
pub mod quartet_cover;

/// Locate the checked-in Dita certificates from either published package layout.
pub fn artifact_directory(start: &std::path::Path) -> std::path::PathBuf {
    for ancestor in start.ancestors() {
        for relative in ["fm/lean/Math/MUB", "lean4/MUB"] {
            let candidate = ancestor.join(relative);
            if candidate.join("dita_torus_lean_slice.json").is_file() {
                return candidate;
            }
        }
    }
    start.join("fm/lean/Math/MUB")
}

#[cfg(test)]
mod source_audit_tests {
    use std::path::PathBuf;

    #[test]
    fn zero_float_and_zero_unix_tokens_in_crate_sources() {
        let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let src_dir = if manifest.join("n6_cover_lib.rs").is_file() {
            manifest
        } else {
            manifest.join("..")
        };
        let tok_a = concat!("f", "32");
        let tok_b = concat!("f", "64");
        let tok_c = concat!("as f", "32");
        let tok_d = concat!("as f", "64");
        let tok_e = concat!("std::os::", "unix");
        let forbidden = [tok_a, tok_b, tok_c, tok_d, tok_e];
        let mut scanned = 0usize;
        for entry in std::fs::read_dir(src_dir).expect("read cover source directory") {
            let path = entry.expect("dir entry").path();
            let name = path.file_name().unwrap().to_string_lossy();
            if !name.starts_with("n6_") || !name.ends_with(".rs") {
                continue;
            }
            scanned += 1;
            let raw = std::fs::read_to_string(&path).expect("read rs file");
            for (line_no, line) in raw.lines().enumerate() {
                for tok in &forbidden {
                    assert!(
                        !line.contains(tok),
                        "forbidden token {tok:?} found at {}:{}: {}",
                        path.display(),
                        line_no + 1,
                        line
                    );
                }
            }
        }
        assert!(scanned >= 7, "expected the library modules and CLI in the n6_ source set");
    }
}
