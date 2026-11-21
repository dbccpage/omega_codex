# DER-380 · Expired attestations remain expired as time advances

The verifier's issue window uses inclusive issuance and exclusive expiry. If the expiry has been reached, the time check refuses at every later supplied time.

Prevent an expired report from becoming usable again as the verifier clock advances. [Pinned Anomalon source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_epistemic_immune_system/src/authenticated.rs)

Lean checks `expired_attestation_stays_expired`. The finite Rust test is `expired_evidence_stays_expired`. [Assumptions and limits](../README.md) · [Lean receipt](../evidence/lean_receipts/engine_evidence.json) · [Rust receipt](../evidence/rust_verification.json)
