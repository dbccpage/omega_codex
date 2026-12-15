"""
--- yaml
title: bedrock_genesis
file_name: bedrock_genesis.py
file_location: ~/anomalon/anomalon_kernel/invariant/
status: Mature
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

from anomalon_kernel.domain.invariants.bedrock import Bedrock, GenesisLedger
from anomalon_kernel.domain.invariants.embodiment import TIER_EMBODIMENT, CognitionMode


def bootstrap_genesis() -> GenesisLedger:
    """Create, populate, and seal the canonical GenesisLedger.

    Returns the sealed ledger with all Tier ⟂ constants.
    """
    g = GenesisLedger()

    # -- Monkey constraints ---------------------------------------------
    g.register("MONKEY_LOCAL_ONLY", Bedrock.from_str("MONKEY_LOCAL_ONLY=true"))
    g.register("MONKEY_PATCH_COUNT", Bedrock.from_str("MONKEY_PATCH_COUNT=3"))
    g.register("MONKEY_MIN_PATCHES", Bedrock.from_str("MONKEY_MIN_PATCHES=1"))
    g.register("LAMBDA_RANGE", Bedrock.from_str("LAMBDA_RANGE=1..420"))

    # -- Jester constraints ---------------------------------------------
    g.register(
        "ALLOWED_TAGS",
        Bedrock.from_str("ALLOWED_TAGS=branch,attack,stabilizer"),
    )
    g.register(
        "JESTER_REPORT_MIN_FIELDS",
        Bedrock.from_str("JESTER_REPORT_MIN_FIELDS=1"),
    )

    # -- Sentinel constraints -------------------------------------------
    g.register(
        "SENTINEL_NO_GLOBAL_MUTABLE",
        Bedrock.from_str("SENTINEL_NO_GLOBAL_MUTABLE=true"),
    )
    g.register(
        "SENTINEL_FLOAT_GRID",
        Bedrock.from_str("SENTINEL_FLOAT_GRID=0.001"),
    )

    # -- ARE / Symmetry constraints -------------------------------------
    g.register("MIN_SPECIMENS", Bedrock.from_str("MIN_SPECIMENS=3"))
    g.register("EVIDENCE_REQUIRED", Bedrock.from_str("EVIDENCE_REQUIRED=true"))

    # -- System constraints ---------------------------------------------
    g.register("MAX_FUEL", Bedrock.from_str("MAX_FUEL=100"))
    g.register("FUEL_DELTA", Bedrock.from_str("FUEL_DELTA=1"))
    g.register(
        "TEMPORAL_REQUIRE_ENTRY",
        Bedrock.from_str("TEMPORAL_REQUIRE_ENTRY=true"),
    )

    # -- Witness & ledger (Sprint 141 / Project Woland) ------------------
    g.register(
        "WITNESS_REQUIRED",
        Bedrock.from_str("WITNESS_REQUIRED=true"),
    )
    g.register(
        "WITNESS_EXPLAIN_KEYS",
        Bedrock.from_str("WITNESS_EXPLAIN_KEYS=constraint,route_id,reason"),
    )
    g.register(
        "LEDGER_SEALED",
        Bedrock.from_str("LEDGER_SEALED=true"),
    )
    g.register(
        "GENESIS_EPOCH",
        Bedrock.from_str(f"GENESIS_EPOCH={g.epoch}"),
    )

    # -- 4E Embodiment constraints (Sprint 150 -- Diamond Hardening) --------
    g.register(
        "EMBODIMENT_4E_MODES",
        Bedrock.from_str(f"EMBODIMENT_4E_MODES={len(CognitionMode)}"),
    )
    g.register(
        "EMBODIMENT_ANCHOR_COUNT",
        Bedrock.from_str(f"EMBODIMENT_ANCHOR_COUNT={len(TIER_EMBODIMENT)}"),
    )

    # -- Registry seals (SHA-3 of codex/policy files; CI-preflight checks) -
    g.register(
        "LAMBDA_MANIFEST_SHA",
        Bedrock.from_str(
            "LAMBDA_MANIFEST_SHA=df4410954fa92c0b64856bbb0dd20d3afc6311dc3734c79af81557543ebb8aa5"
        ),
    )
    g.register(
        "META_LAMBDAS_SHA",
        Bedrock.from_str(
            "META_LAMBDAS_SHA=3b48e5e33806820fd6d42bc7ef557fb24e7f600a0ec9a0b4afc681b076937591"
        ),
    )
    g.register(
        "REASONING_ENC_SHA",
        Bedrock.from_str(
            "REASONING_ENC_SHA=01e936276efafd17fe1cd86a193f590ab02a9ed700296901b1de36a09fe3f47a"
        ),
    )
    g.register(
        "REASONING_CODEX_SHA",
        Bedrock.from_str(
            "REASONING_CODEX_SHA=3fce6e5d2f3070f7fd210e9b20a1536c4e2a17b0b527557e6e79d67d6f0c8e7a"
        ),
    )
    g.register(
        "DIAMOND_PATTERNS_SHA",
        Bedrock.from_str(
            "DIAMOND_PATTERNS_SHA=1f1b9600cd532fdf7acf958a19e881296758ca9ce5de9b74b15b8d25b3fa5f70"
        ),
    )

    g.seal()
    return g
