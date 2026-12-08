//! Recovered Authorization-Incompleteness code: the bounded SHA-256 replay packet and the
//! computability-carrier candidate validator.
//! AuthorityEffect: None.
//!
//! Origin: the PowerShell module replay_packet.psm1, verify_transition_packet.ps1 and the test
//! function Test-CarrierRecord, kept byte for byte under
//! atlas/papers/000_anomalon_cosmos/ANA-004-WDP/docs/authorization_incompleteness/evidence/original/code/ and read, never run.
//! This crate replaces the Python ports `replay_packet.py` and `carrier_candidates.py` (removed);
//! `tests/replay_packet.rs` and `tests/carrier_candidates.rs` port their test corpora.
//!
//! Scope fence: a verified replay is a bounded finite check under the manifest's own trust root.
//! It is not custody, collision resistance, evaluator soundness, a Lean-correspondence theorem or
//! authority. Passing the candidate validator selects, admits and proves nothing about
//! Turing-completeness.

pub mod carrier_candidates;
pub mod replay_packet;
pub mod strict_json;
