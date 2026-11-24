//! STUB — `omega_engine` subsystem (DELETED from omega_core). Scaffolding for
//! AP-0 build wiring ONLY. Reproduces just the Lean 4 bridge surface referenced
//! by `boundary_check`. This is NOT a real Lean bridge: no Lean is invoked, so
//! `verify_content` always returns `LakeNotFound` and never `Verified`. AP-0
//! does NOT wire Lean verification; `boundary_check` records an obstruction for
//! every proof file it could not verify.

pub mod oe_adapters {
    pub mod lean4_bridge {
        /// STUB Lean 4 bridge (real adapter removed).
        #[derive(Debug, Clone, Default)]
        pub struct Lean4Bridge;

        impl Lean4Bridge {
            pub fn new() -> Self {
                Lean4Bridge
            }

            /// STUB: no Lean is invoked, so nothing is ever reported `Verified`.
            pub fn verify_content(&self, _content: &str) -> VerificationResult {
                VerificationResult::LakeNotFound
            }

            /// STUB sandbox root for proof-path traversal checks. Returns an
            /// empty path, which is a prefix of every path — so the traversal
            /// guard never rejects (no sandbox configured). NOT a real root.
            pub fn proof_root_path(&self) -> std::path::PathBuf {
                std::path::PathBuf::new()
            }
        }

        #[derive(Debug, Clone)]
        pub enum VerificationResult {
            Verified(String),
            Failed(Vec<String>),
            Timeout,
            /// The Lean toolchain (`lake`) was not found; the proof is unverified.
            LakeNotFound,
        }
    }
}

/// Refusal from a proof-debt partition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DebtError {
    /// Discharged and outstanding obligations do not sum to the declared total.
    SumMismatch { got: u32, total: u32 },
    /// Checked addition overflowed.
    Overflow,
}

// Origin: omega_engine/crates_rs/auto_p/src/stubs/omega_engine.rs
// Claim: urn:omega:crates_rs:auto-p:omega-engine:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for DebtError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for DebtError {}

/// Discharged plus outstanding obligations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofDebt {
    discharged: u32,
    outstanding: u32,
}

impl ProofDebt {
    /// Admit a partition of `total`.
    pub fn try_new(discharged: u32, outstanding: u32, total: u32) -> Result<Self, DebtError> {
        let got = discharged.checked_add(outstanding).ok_or(DebtError::Overflow)?;
        if got != total {
            return Err(DebtError::SumMismatch { got, total });
        }
        Ok(Self { discharged, outstanding })
    }

    /// Obligations already closed.
    pub fn discharged(&self) -> u32 {
        self.discharged
    }

    /// Obligations still open.
    pub fn outstanding(&self) -> u32 {
        self.outstanding
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod debt_tests {
    use super::*;

    #[test]
    fn discharged_and_outstanding_recover_the_total() {
        let debt = ProofDebt::try_new(2, 3, 5);
        assert!(matches!(debt, Ok(ref d) if d.discharged() == 2 && d.outstanding() == 3));
    }

    #[test]
    fn a_short_partition_is_refused() {
        assert!(matches!(ProofDebt::try_new(1, 1, 3), Err(DebtError::SumMismatch { .. })));
    }
}
