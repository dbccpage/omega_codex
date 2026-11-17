//! NF-IR layers of the simplex-normal-forms port.
//!
//! Python source -> Rust module:
//! - ir_kernel.py -> [`kernel`] (layer 1, WDP / OBNF witness micro-kernel)
//! - ir_subsumption.py -> [`subsumption`] (layer 2, subsumption poset and dead-check elimination)
//! - ir_wiring.py -> [`wiring`] (layer 3, seq / par / guard wiring and loss chains)
//! - ir_lowering.py -> [`lowering`] (layer 4, guard lowering, SQLite trigger text, fixture synthesis)
//!
//! [`pyrandom`] reproduces Python's seeded `random.Random`, which
//! `synthesize_counterexample_fixtures` uses. The SQLite installation and
//! execution glue (`install_and_verify_sqlite_bundle`) is not ported.
//!
//! The Python dataclass for a refinement link of the subsumption poset is
//! [`SubsumptionArrow`] here, its canonical tuple is
//! [`canonical_subsumption_arrows`], and its keyword argument is `arrows`
//! (the Python names use a graph term this port does not use).

pub mod kernel;
pub mod lowering;
pub mod pyrandom;
pub mod subsumption;
pub mod wiring;

pub use kernel::{
    evaluate_fds_via_kernel, evaluate_nf_kernel, evaluate_nf_kernel_with, lower_coda_mur_to_kernel_spec,
    lower_fd_to_kernel_spec, CollapsedImage, ConstructiveWitnessPair, KernelEvaluationReceipt, LawMode, NFKernelSpec,
    Row,
};
pub use lowering::{
    compile_to_python_decorator, compile_to_sqlite_triggers, lower_kernel_to_python_guard,
    lower_kernel_to_sqlite_trigger, lower_to_python_guard, lower_to_sqlite_trigger, sanitize_ident,
    synthesize_counterexample_fixtures, LoweredDecoratorReceipt, LoweredGuard, SpecOrNode, SqliteLoweredBundle,
    SynthesizedCounterexampleFixture, DEFAULT_LOWERED_PRODUCER_IDENTITY, DEFAULT_TABLE_NAME,
};
pub use pyrandom::PyRandom;
pub use subsumption::{
    canonical_subsumption_arrows, run_kernel_pipeline_with_dce, subsumes_contract, subsumes_kernel_spec,
    verify_subsumption_poset_laws, ElidedCheckRecord, SubsumptionArrow, SubsumptionOptimizationReceipt,
};
pub use wiring::{
    evaluate_wiring_dag, guard_pass, is_admitted_terminal, join_canonical_terminals, leaf_pass, par_passes,
    seq_passes, terminal_severity_rank, MerkleLossChainEntry, NFWiringNode, WiringEvaluationReceipt,
    DEFAULT_PRODUCER_IDENTITY, TERMINAL_SEVERITY_ORDER,
};
