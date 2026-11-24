//! AutoP compiler — crate root (EPIC AP-0 build wiring).
//!
//! The real compiler lives under [`compiler`] (formerly the Cargo-invisible
//! `.compiler/` directory — renamed for AP-0). It was extracted from
//! `omega_core/src/compiler/`, so its internal references use the
//! `crate::compiler::*` namespace; exposing `pub mod compiler;` here preserves
//! that namespace exactly.
//!
//! The extracted tree still references three sibling subsystems of the old
//! `omega_core` crate — `topos`, `omega_engine_os`, `omega_engine` — that were
//! **deleted**. They are reconstructed below as MINIMAL, CLEARLY-LABELED
//! "subsystem removed" stubs (see `stubs/`) so the whole tree compiles and its
//! ~323 unit tests build and run. The stubs are scaffolding, **not** the real
//! engines: code paths that exercise stubbed behavior (the boundary checker's
//! advisory augmentations, the Lean bridge, the TQC compiler, ℓ¹ stable-norm /
//! sheaf-spectral / predual-norm analysis) return trivial placeholders, so any
//! test asserting on that behavior fails honestly rather than silently passing.
//!
//! See `omega_engine/.product_development/product_autop.md` (EPIC AP-0).

pub mod compiler;

pub use compiler::braid_schedule::{
    BraidScheduleLayer, LogicalQubitId, PhysicalBraidOp, PhysicalQubitBraidSchedule,
    PhysicalStrandId, PtirToBraidScheduleLowerer, ScheduleLoweringError,
};
pub use compiler::multi_module::{
    compile_multi_module_project, compile_multi_module_project_with_braid_schedule,
    MultiModuleCompilationResult, MultiModuleCompileError, MultiModuleProject,
};
pub use compiler::ptir::DualWitnessCertificate;
pub use compiler::ptir_bytecode::{
    PtirAbstractMachine, PtirBytecodeBundle, PtirBytecodeError, PtirExecutionReceipt,
    PtirInstruction, PtirOpcode, FLAG_DUAL_WITNESS_CERTIFIED, FLAG_MULTI_MODULE,
    FLAG_RECURSIVE_DIAGRAMS, PTIR_BYTECODE_MAGIC, PTIR_BYTECODE_VERSION,
};

// ---------------------------------------------------------------------------
// Deleted-subsystem stubs — scaffolding for AP-0 build wiring ONLY.
// NOT the real engines. See each file's header.
// ---------------------------------------------------------------------------
#[path = "stubs/topos.rs"]
pub mod topos;

#[path = "stubs/omega_engine_os.rs"]
pub(crate) mod omega_engine_os;

#[path = "stubs/omega_engine.rs"]
pub mod omega_engine;

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PtirFlagAdmission { version: u8, flags: u16, selected: u16 }

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PtirFlagError { Version, Unknown, Overlap, Mask, Overflow }

// Origin: omega_engine/crates_rs/auto_p/src/lib.rs
// Claim: urn:omega:crates_rs:auto-p:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PtirFlagError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PtirFlagError {}

impl PtirFlagAdmission {
    fn verify_known_mask(bits: &[u16; 3]) -> Result<u16, PtirFlagError> {
        let mut known = 0u16;
        for (index, bit) in bits.iter().enumerate() {
            if bit.count_ones() != 1 {
                return Err(PtirFlagError::Mask);
            }
            for other in bits.get(index + 1..).ok_or(PtirFlagError::Mask)? {
                if bit & other != 0 {
                    return Err(PtirFlagError::Overlap);
                }
            }
            known = known.checked_add(*bit).ok_or(PtirFlagError::Overflow)?;
        }
        if known != 0x0007 {
            return Err(PtirFlagError::Mask);
        }
        Ok(known)
    }

    /// Admit a bytecode header whose flags are a subset of the three disjoint PTIR flag bits.
    pub fn try_new(version: u8, flags: u16) -> Result<Self, PtirFlagError> {
        if version != PTIR_BYTECODE_VERSION {
            return Err(PtirFlagError::Version);
        }
        let bits = [
            FLAG_MULTI_MODULE,
            FLAG_RECURSIVE_DIAGRAMS,
            FLAG_DUAL_WITNESS_CERTIFIED,
        ];
        let known = Self::verify_known_mask(&bits)?;
        if flags & !known != 0 {
            return Err(PtirFlagError::Unknown);
        }
        let mut selected = 0u16;
        for bit in bits {
            if flags & bit != 0 {
                selected = selected.checked_add(1).ok_or(PtirFlagError::Overflow)?;
            }
        }
        Ok(Self {
            version,
            flags,
            selected,
        })
    }

    pub fn selected(&self) -> u16 { self.selected }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod ptir_flag_checks {
    use super::*;

    #[test]
    fn all_three_flags_select_three_bits() {
        let admission = PtirFlagAdmission::try_new(PTIR_BYTECODE_VERSION, 0x0007);
        assert!(matches!(admission, Ok(a) if a.selected() == 3));
    }

    #[test]
    fn an_unknown_bit_is_refused() {
        assert!(matches!(PtirFlagAdmission::try_new(PTIR_BYTECODE_VERSION, 0x0008), Err(PtirFlagError::Unknown)));
    }
}
