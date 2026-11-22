//! Level Engine checks moved from the Python operations package. AuthorityEffect: None.
//!
//! Data in, verdicts out: the reading-ladder lift certifier, the binding
//! layer's digests and documents, and the gate, freeze, pin, preflight,
//! injection and Lean-audit decisions. Python keeps only file reading,
//! subprocess runs and printing; every digest, comparison and verdict is
//! computed here. Nothing here creates authority.

pub mod bind;
pub mod checks;
pub mod ladder;
pub mod ladder_cert;
pub mod pyjson;
pub mod pyval;
