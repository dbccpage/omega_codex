//! Standalone zero-float 256-bit outward-rounded interval and exact cover-tree engine
//! for complex MUB(6).
//!
//! Strictly enforces zero unsafe code and zero floating-point arithmetic.

#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]

pub mod cover_tree;
pub mod dita_torus_global;
pub mod dita_witness;
pub mod hadamard;
pub mod interval;

/// Locate the checked-in Dita certificates from either published package layout.
pub fn artifact_directory(start: &std::path::Path) -> std::path::PathBuf {
    for ancestor in start.ancestors() {
        for relative in ["fm/lean/MUB", "lean4/MUB"] {
            let candidate = ancestor.join(relative);
            if candidate.join("dita_torus_lean_slice.json").is_file() {
                return candidate;
            }
        }
    }
    start.join("fm/lean/MUB")
}

#[cfg(test)]
mod source_audit_tests {
    use std::path::PathBuf;

    #[test]
    fn zero_float_and_zero_unix_tokens_in_crate_sources() {
        let src_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src");
        let tok_a = concat!("f", "32");
        let tok_b = concat!("f", "64");
        let tok_c = concat!("as f", "32");
        let tok_d = concat!("as f", "64");
        let tok_e = concat!("std::os::", "unix");
        let forbidden = [tok_a, tok_b, tok_c, tok_d, tok_e];
        let mut scanned = 0usize;
        let mut directories = vec![src_dir];
        while let Some(dir) = directories.pop() {
            for entry in std::fs::read_dir(dir).expect("read source directory") {
                let path = entry.expect("dir entry").path();
                if path.is_dir() {
                    directories.push(path);
                    continue;
                }
                if path.extension().and_then(|s| s.to_str()) != Some("rs") {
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
        }
        assert!(scanned >= 6, "expected the library modules and CLI in src/");
    }
}
