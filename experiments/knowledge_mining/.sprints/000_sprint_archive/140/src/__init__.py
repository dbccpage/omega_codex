"""
Anomalon Invariant Kernel — Sprint 140: Kleisli Router & Temporal Spine.

Tier architecture:
    Tier ⟂ (Bedrock)  — Immutable byte constants, SHA-3 addressed, sealed at genesis.
    Tier 0 (Latches)   — Deterministic enforcers; profunctor readers over Bedrock.
    Tier 1 (Router)    — Kleisli composition; fuel-bounded, lens-isolated routing.
    Tier 2 (Monitors)  — LTL-lite temporal contract validators.
    Tier 3 (Witnesses) — SHA-3 pre/post hashing; Merkle DAG with write-ahead.
"""
