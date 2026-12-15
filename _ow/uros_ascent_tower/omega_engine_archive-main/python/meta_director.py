"""
--- yaml
title: meta_director
file_name: meta_director.py
file_location: ~/anomalon/anomalon_kernel/application/services/orchestration/meta_director.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Meta-Director (Woland): Input → Hella (Router) → Woland → [Grid] → The Master (Assembler).

Orchestrates the 20-Agent Grid. T5 is the only path to T6/T7; matter tiers (T0–T4)
are invoked via adapters. EPIC_DOC_V002 § Phase 4.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable, Optional

import structlog

from anomalon_kernel.domain.invariants.cosmology import CosmicTier
from anomalon_kernel.domain.roles import GRID_ROLES

logger = structlog.get_logger(__name__)


@dataclass(frozen=True)
class MetaDirectorInput:
    """Input to the Meta-Director pipeline."""

    prompt: str
    session_id: Optional[str] = None
    sprint: Optional[str] = None
    options: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class MetaDirectorOutput:
    """Output from the Meta-Director pipeline."""

    assembled: str
    route_tier: CosmicTier
    grid_role_ids: tuple[str, ...]
    success: bool
    error: str = ""


def meta_director_run(
    input_payload: MetaDirectorInput,
    *,
    router: Optional[Callable[[str], CosmicTier]] = None,
    assembler: Optional[Callable[[str, list[str]], str]] = None,
) -> MetaDirectorOutput:
    """Run the pipeline: route (Hella) → [Grid] → assemble (Master).

    If router is None, defaults to route_tier T2 (Behemoth). If assembler is None,
    returns the last grid output as assembled (passthrough). Real implementations
    inject hella_adapter for routing and T0 crystallize for assembly.
    """
    route_tier: CosmicTier = CosmicTier.BEHEMOTH
    if router is not None:
        try:
            route_tier = router(input_payload.prompt)
        except Exception as e:
            logger.warning(
                "meta_director_router_failed",
                prompt_preview=input_payload.prompt[:80],
                error=str(e),
                exc_info=True,
            )

    # Grid: which roles to run this pass (simplified: first 5; real impl uses router + Woland)
    grid_role_ids = tuple(r.id for r in GRID_ROLES[:5])

    # Placeholder: no actual adapter calls; assembler receives prompt + role_ids
    if assembler is not None:
        try:
            assembled = assembler(input_payload.prompt, list(grid_role_ids))
        except Exception as e:
            logger.error(
                "meta_director_assembler_failed",
                grid_role_ids=grid_role_ids,
                error=str(e),
                exc_info=True,
            )
            return MetaDirectorOutput(
                assembled="",
                route_tier=route_tier,
                grid_role_ids=grid_role_ids,
                success=False,
                error=str(e),
            )
    else:
        assembled = input_payload.prompt

    return MetaDirectorOutput(
        assembled=assembled,
        route_tier=route_tier,
        grid_role_ids=grid_role_ids,
        success=True,
    )
