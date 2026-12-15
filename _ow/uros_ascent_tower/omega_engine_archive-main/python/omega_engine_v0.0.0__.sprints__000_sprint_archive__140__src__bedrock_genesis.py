"""
Genesis Bootstrap — registers all Bedrock constants and seals the ledger.

This is the **single source of truth** for the system's physics.
Changing any constant requires a Hard Fork (council review + new epoch).
"""
from __future__ import annotations

from anomalon_kernel.domain.invariants.bedrock import Bedrock, GenesisLedger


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

    g.seal()
    return g
