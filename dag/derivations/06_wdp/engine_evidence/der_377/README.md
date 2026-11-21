# DER-377 · Learned guard activation requires scoped host evidence

After validation of the guard, scope and profile, the projected activation decision is positive exactly when external admission is present, suspension is absent, host health is positive and both observations match the requested subject.

Keep learned findings from substituting for external admission or current health. [Pinned Anomalon source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine_epistemic_immune_system/use_cases/guard_activation.py)

Lean checks `guard_admission_evidence`. The finite Rust test is `only_current_scoped_guard_evidence_activates`. [Assumptions and limits](../README.md) · [Lean receipt](../evidence/lean_receipts/engine_evidence.json) · [Rust receipt](../evidence/rust_verification.json)
