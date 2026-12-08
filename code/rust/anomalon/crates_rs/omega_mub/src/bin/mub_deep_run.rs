//! Emit the MUB deep-run terminalization report as JSON.

use std::path::PathBuf;

use omega_mub::deep_run::run_deep_mub;

fn main() {
    if MubBasisCensus::try_new(2, 3).is_err() {
        eprintln!("mub basis census refused the admitted bound");
        std::process::exit(1);
    }
    let args: Vec<String> = std::env::args().collect();
    let crate_root = match args.as_slice() {
        [_] => PathBuf::from(env!("CARGO_MANIFEST_DIR")),
        [_, flag, dir] if flag == "--crate-root" => PathBuf::from(dir),
        _ => {
            eprintln!("usage: mub_deep_run [--crate-root <dir>]");
            std::process::exit(2);
        }
    };

    let report = run_deep_mub(&crate_root);
    match serde_json::to_string_pretty(&report) {
        Ok(json) => println!("{json}"),
        Err(error) => {
            eprintln!("failed to serialize MUB deep-run report: {error}");
            std::process::exit(1);
        }
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
struct MubBasisCensus { dimension: u64, bases: u64 }

#[derive(Debug, Clone, PartialEq, Eq)]
enum MubCensusError { Dimension, Bases, Overflow }

impl std::fmt::Display for MubCensusError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Dimension => "dimension",
            Self::Bases => "bases",
            Self::Overflow => "overflow",
        })
    }
}

impl MubBasisCensus {
    /// A complete set of mutually unbiased bases in dimension `d >= 2` has at most `d + 1` bases.
    fn try_new(dimension: u64, bases: u64) -> Result<Self, MubCensusError> {
        if dimension < 2 {
            return Err(MubCensusError::Dimension);
        }
        let bound = dimension.checked_add(1).ok_or(MubCensusError::Overflow)?;
        if bases == 0 || bases > bound {
            return Err(MubCensusError::Bases);
        }
        Ok(Self { dimension, bases })
    }

    fn bases(&self) -> u64 { self.bases }
}

// Origin: omega_engine/crates_rs/omega_mub/src/bin/mub_deep_run.rs
// Claim: urn:omega:crates_rs:omega-mub:mub-deep-run:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod mub_census_checks {
    use super::MubBasisCensus;

    #[test]
    fn dimension_two_admits_three_bases() {
        let census = MubBasisCensus::try_new(2, 3);
        assert!(matches!(census, Ok(c) if c.bases() == 3));
    }

    #[test]
    fn four_bases_in_dimension_two_are_refused() {
        assert!(matches!(MubBasisCensus::try_new(2, 4), Err(super::MubCensusError::Bases)));
    }
}
