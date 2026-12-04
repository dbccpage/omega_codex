//! Inputs and expected verdict for the published compact Dirichlet GRH proof.
//!
//! The file sizes and digests identify the expanded Lean 4.35.0 exports.
//! The independent challenge fixes the types of all five declarations.
//! See <https://math.mit.edu/~drew/shortgrh/>.

use sha2::{Digest, Sha256};
use std::io::{self, BufReader, Read};

pub const KERNEL_REVISION: &str = "3f22699b8fd370f97fa9a784f7df7c5decf8e100";

#[derive(Clone, Copy, Debug)]
pub struct Artifact {
    pub name: &'static str,
    pub bytes: u64,
    pub sha256: &'static str,
    pub declarations: u64,
}

pub const CHALLENGE: Artifact = Artifact {
    name: "challenge.ndjson",
    bytes: 354_827_875,
    sha256: "20eb99a04b40f6afe1b44931e7ee82b15208542517dc588ace9634acffc41694",
    declarations: 52_173,
};

pub const SOLUTION: Artifact = Artifact {
    name: "compact-solution.ndjson",
    bytes: 5_172_274_528,
    sha256: "ab7b4223b9bd748a1aa68bdb63afb6d6264121fc834aadba7ba3d3796c32115b",
    declarations: 204_583,
};

/// Order of the theorem records in the fixed challenge.
pub const ENDPOINTS: [&str; 5] = [
    "riemannHypothesis",
    "riemannZeta_eq_zero_re",
    "LFunction_ne_zero_of_half_lt_re",
    "LFunction_eq_zero_re",
    "LFunction_eq_zero_re_of_isPrimitive",
];

/// Check the complete stream that the driver supplies to the kernel.
pub fn authenticate(reader: impl Read, artifact: &Artifact) -> Result<(), String> {
    // One extra byte suffices to detect an oversized input, including a pipe.
    let limit = artifact.bytes.saturating_add(1);
    let mut input = BufReader::with_capacity(256 * 1024, reader.take(limit));
    let mut digest = Sha256::new();
    let size = io::copy(&mut input, &mut digest)
        .map_err(|error| format!("could not read {}: {error}", artifact.name))?;
    if size != artifact.bytes {
        return Err(format!(
            "{} must contain {} bytes",
            artifact.name, artifact.bytes
        ));
    }
    let actual = format!("{:x}", digest.finalize());
    if actual != artifact.sha256 {
        return Err(format!("{} SHA-256 mismatch: {actual}", artifact.name));
    }
    Ok(())
}

/// Validate the exit status and both output streams of the driver's fresh
/// `con-ron --verified --compare` invocation on the two authenticated exports.
pub fn verify_comparison(success: bool, stdout: &[u8], stderr: &[u8]) -> Result<(), String> {
    if !success {
        return Err(format!(
            "con-ron failed: {}",
            String::from_utf8_lossy(stderr).trim_end()
        ));
    }
    if !stderr.is_empty() {
        return Err(format!(
            "unexpected con-ron diagnostic: {}",
            String::from_utf8_lossy(stderr).trim_end()
        ));
    }
    let output = std::str::from_utf8(stdout).map_err(|_| "invalid UTF-8 in con-ron output")?;
    if !output.ends_with('\n') {
        return Err("incomplete con-ron report".into());
    }
    let mut lines = output.lines();
    let summary = lines.next().ok_or("missing con-ron summary")?;
    let prefix = format!(
        "con-ron: accepted {} declarations, {} axioms justified by the solution ",
        CHALLENGE.declarations,
        ENDPOINTS.len()
    );
    let suffix = format!(
        " ({} declarations accepted) (--verified)",
        SOLUTION.declarations
    );
    let label = summary
        .strip_prefix(&prefix)
        .and_then(|rest| rest.strip_suffix(&suffix))
        .ok_or("unexpected con-ron comparison counts or mode")?;
    if label.trim().is_empty() || label.chars().any(char::is_control) {
        return Err("invalid solution label in con-ron summary".into());
    }
    for name in ENDPOINTS {
        let expected = format!("con-ron: theorem {name} justified by the solution");
        if lines.next() != Some(expected.as_str()) {
            return Err(format!("expected justification of {name}"));
        }
    }
    if lines.next().is_some() {
        return Err("unexpected additional con-ron output".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{authenticate, verify_comparison, Artifact};
    use std::io::{self, Read};

    // The six verdict records from the pinned checker's compact MIT reference run.
    const VERDICT: &str = "\
con-ron: accepted 52173 declarations, 5 axioms justified by the solution B.ndjson (204583 declarations accepted) (--verified)
con-ron: theorem riemannHypothesis justified by the solution
con-ron: theorem riemannZeta_eq_zero_re justified by the solution
con-ron: theorem LFunction_ne_zero_of_half_lt_re justified by the solution
con-ron: theorem LFunction_eq_zero_re justified by the solution
con-ron: theorem LFunction_eq_zero_re_of_isPrimitive justified by the solution
";

    #[test]
    fn the_hash_covers_the_entire_input_including_its_length() {
        let vector = Artifact {
            name: "abc",
            sha256: "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            bytes: 3,
            declarations: 0,
        };
        authenticate(&b"abc"[..], &vector).unwrap();
        for bad in [&b"abd"[..], b"ab", b"abcd", b""] {
            assert!(authenticate(bad, &vector).is_err());
        }

        struct Broken;
        impl Read for Broken {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                Err(io::Error::other("interrupted transfer"))
            }
        }
        assert!(authenticate(Broken, &vector).is_err());
    }

    #[test]
    fn comparison_requires_the_verified_mode_and_all_five_distinct_justifications() {
        verify_comparison(true, VERDICT.as_bytes(), b"").unwrap();
        assert!(verify_comparison(false, VERDICT.as_bytes(), b"").is_err());
        assert!(verify_comparison(true, VERDICT.as_bytes(), b"kernel diagnostic").is_err());
        assert!(verify_comparison(true, b"", b"").is_err());
        for altered in [
            VERDICT.replace("--verified", "--trusted"),
            VERDICT.replace("52173", "52172"),
            VERDICT.replace("204583", "204582"),
            VERDICT.replace("5 axioms", "4 axioms"),
            VERDICT.replace("B.ndjson ", ""),
            VERDICT.replace("B.ndjson", "wrong\ncon-ron: accepted"),
            VERDICT.replace(
                "LFunction_eq_zero_re_of_isPrimitive",
                "LFunction_eq_zero_re",
            ),
            VERDICT.replace("theorem riemannHypothesis", "axiom riemannHypothesis"),
            VERDICT.lines().take(5).collect::<Vec<_>>().join("\n") + "\n",
            format!("{VERDICT}con-ron: theorem extra justified by the solution\n"),
        ] {
            assert!(
                verify_comparison(true, altered.as_bytes(), b"").is_err(),
                "accepted altered verdict {altered}"
            );
        }
    }
}
