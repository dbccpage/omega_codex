"""
--- yaml
title: reactor_bridge
file_name: reactor_bridge.py
file_location: ~/anomalon/anomalon_kernel/omega_py/reactor_bridge.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  Sign Problem Reactor -- Python bridge to Rust (Meta-21).
  Exposes FermionHamiltonian, Reactor, ReactorResult from anomalon_core so the
  main pipeline can run the physics engine. ReactorResult.to_verdict_str() maps
  to OmegaVerdict: Diamond (stoquastic), Coal (frustrated), Goo (no data).
  Wire this into AsyncKleisli or InvokerProtocol to call the reactor as a morphism;
  the crystallizer can harden bipartite -> Marshall when verdict is Diamond.
  Z2 Cohomology Classifier [Source 811]: H1(G, Z2) of the worldline graph.
  Class 0: Bipartite (Square, Honeycomb). Sign problem is a gauge artifact,
  solvable via Marshall sign rule.
  Class 1: Non-bipartite (Triangular, Kagome). Frustration is topological,
  intrinsic [Source 812].
  The shift: focus solving only on Class 0; Class 1 requires Negative Magic Injection.
---
"""

from __future__ import annotations

import logging
from typing import TYPE_CHECKING, Any

from anomalon_kernel.omega_py.reactor_habit import (
    ReactorCrystallizationEvent,
    ReactorHabit,
    ReactorHardenedLambda,
    topology_from_hamiltonian_label,
)

if TYPE_CHECKING:
    from anomalon_kernel.domain.invariants.catkit.core import AsyncKleisli

logger = logging.getLogger(__name__)

_RUST_AVAILABLE = False
_FermionHamiltonian = None
_Reactor = None
_ReactorConfig = None
_ReactorResult = None

try:
    from anomalon_core import (
        FermionHamiltonian as _FermionHamiltonian,
    )
    from anomalon_core import (
        Reactor as _Reactor,
    )
    from anomalon_core import (
        ReactorConfig as _ReactorConfig,
    )
    from anomalon_core import (
        ReactorResult as _ReactorResult,
    )
    _RUST_AVAILABLE = True
    logger.debug("Reactor bridge: Rust reactor loaded from anomalon_core.")
except ImportError:
    logger.debug("Reactor bridge: anomalon_core not available.")

__all__ = [
    "reactor_run",
    "reactor_run_sync",
    "reactor_kleisli",
    "is_reactor_available",
    "h1_z2_classify",
    "ReactorCrystallizationEvent",
    "ReactorHardenedLambda",
    "ReactorHabit",
    "topology_from_hamiltonian_label",
    "FermionHamiltonian",
    "Reactor",
    "ReactorConfig",
    "ReactorResult",
]


def is_reactor_available() -> bool:
    """True if Rust reactor is available via anomalon_core."""
    return _RUST_AVAILABLE


# Re-export when available
FermionHamiltonian = _FermionHamiltonian
Reactor = _Reactor
ReactorConfig = _ReactorConfig
ReactorResult = _ReactorResult


def _topology_from_ham(ham: Any) -> str:
    """Derive topology key from Hamiltonian (label or label attr)."""
    label = getattr(ham, "label", None)
    if isinstance(label, str):
        return topology_from_hamiltonian_label(label)
    return "unknown"


def h1_z2_classify(ham: Any) -> dict[str, Any]:
    """
    Z₂ Cohomology Classifier [Source 811]. H¹(G, Z₂) of the worldline graph.

    Class 0 ([σ]=0): Bipartite lattice. Sign problem is a gauge artifact →
    **Solvable** via Marshall sign rule.
    Class 1 ([σ]≠0): Non-bipartite lattice. Frustration is topological →
    **Intrinsic** [Source 812]. Do not try to solve Class 1 with unitary
    rotations; use Negative Magic Injection (Path 2) if needed.

    Returns:
        class_id: 0 (bipartite) or 1 (non-bipartite)
        is_solvable: True iff Class 0
        sublattice_b: For Class 0, modes in sublattice B (for Marshall)
        odd_cycle_witness: For Class 1, one odd cycle (vertex list)
    """
    if not _RUST_AVAILABLE or _FermionHamiltonian is None:
        return {
            "class_id": 255,
            "is_solvable": False,
            "sublattice_b": None,
            "odd_cycle_witness": None,
        }
    if not isinstance(ham, _FermionHamiltonian):
        return {
            "class_id": 255,
            "is_solvable": False,
            "sublattice_b": None,
            "odd_cycle_witness": None,
        }
    class_id, is_solvable, sublattice_b, odd_cycle_witness = ham.h1_z2_class()
    return {
        "class_id": class_id,
        "is_solvable": is_solvable,
        "sublattice_b": sublattice_b,
        "odd_cycle_witness": odd_cycle_witness,
    }


def reactor_run_sync(
    ham: Any,
    config: Any | None = None,
    habit: ReactorHabit | None = None,
) -> dict[str, Any]:
    """
    Run the sign-problem reactor on a FermionHamiltonian (Rust).

    When habit is provided and verdict_str is "Diamond", observes (topology, best_transform).
    When the same topology consistently yields the same transform (N runs), the habit
    crystallizes a HardenedLambda; future calls with the same topology short-circuit
    (return cached Diamond result without running the reactor).

    Policy (Z₂ classifier): Focus solving only on Class 0 (bipartite). For Class 1
    (non-bipartite) the sign problem is intrinsic; use h1_z2_classify(ham) to check.

    Args:
        ham: FermionHamiltonian from anomalon_core (e.g. FermionHamiltonian.chain(6, 1.0)).
        config: Optional ReactorConfig; default uses ReactorConfig().
        habit: Optional ReactorHabit to observe results and short-circuit when hardened.

    Returns:
        Dict with: verdict_str, best_is_stoquastic, best_sign_score, hamiltonian_label,
        n_modes, total_iterations, best_transform_str, negative_gap_found.
        If short-circuited, includes short_circuited=True and best_transform_str from habit.
    """
    if not _RUST_AVAILABLE:
        raise RuntimeError("Reactor bridge: anomalon_core not available. Install omega_core extension.")

    topology = _topology_from_ham(ham)

    # Short-circuit: if we have a hardened lambda for this topology, skip the reactor.
    if habit is not None and habit.is_hardened(topology):
        transform = habit.get_hardened_transform(topology) or "Marshall"
        logger.debug("reactor_short_circuit", topology=topology, transform=transform)
        return {
            "verdict_str": "Diamond",
            "best_is_stoquastic": True,
            "best_sign_score": 0.0,
            "hamiltonian_label": getattr(ham, "label", topology),
            "n_modes": getattr(ham, "n_modes", 0),
            "total_iterations": 0,
            "best_transform_str": transform,
            "negative_gap_found": True,
            "short_circuited": True,
        }

    cfg = config if config is not None else _ReactorConfig()
    reactor = _Reactor(cfg)
    result = reactor.run_py(ham)
    out = {
        "verdict_str": result.to_verdict_str(),
        "best_is_stoquastic": result.best_is_stoquastic,
        "best_sign_score": result.best_sign_score,
        "hamiltonian_label": result.hamiltonian_label,
        "n_modes": result.n_modes,
        "total_iterations": result.total_iterations,
        "best_transform_str": result.best_transform_str,
        "negative_gap_found": result.negative_gap_found,
    }

    # Observe result for habit crystallizer; harden when ready.
    if habit is not None and out["verdict_str"] == "Diamond":
        event, payload = habit.observe(
            topology,
            out["best_transform_str"],
            cost=1.0,
            source="reactor",
        )
        if event == ReactorCrystallizationEvent.READY_TO_HARDEN and payload:
            habit.mark_hardened(
                topology,
                out["best_transform_str"],
                observation_count=payload.get("count", 0),
            )

    return out


async def reactor_run(
    ham: Any,
    config: Any | None = None,
    habit: ReactorHabit | None = None,
) -> dict[str, Any]:
    """
    Async wrapper for reactor_run_sync. Use with reactor_kleisli() for pipeline wiring.
    Pass habit to observe results and short-circuit when hardened.
    """
    import asyncio
    try:
        to_thread = getattr(asyncio, "to_thread", None)
        if to_thread is not None:
            return await to_thread(reactor_run_sync, ham, config, habit)
    except AttributeError:
        pass
    loop = asyncio.get_running_loop()
    return await loop.run_in_executor(None, lambda: reactor_run_sync(ham, config, habit))


def reactor_kleisli(
    config: Any | None = None,
    habit: ReactorHabit | None = None,
) -> "AsyncKleisli[Any, dict[str, Any], BaseException]":
    """
    Return an AsyncKleisli arrow that runs the reactor on a FermionHamiltonian.

    Input: FermionHamiltonian (from anomalon_core). Output: Result[dict, BaseException]
    with verdict_str, best_is_stoquastic, etc. Wire into pipeline as a morphism.
    Pass habit to observe (topology, transform) and short-circuit when crystallized.

    Example:
        from anomalon_kernel.omega_py.reactor_bridge import reactor_kleisli, is_reactor_available
        from anomalon_kernel.omega_py.reactor_habit import ReactorHabit
        habit = ReactorHabit(convergence_threshold=5)
        if is_reactor_available():
            arrow = reactor_kleisli(habit=habit)
            result = await arrow.run(ham)
    """
    from anomalon_kernel.domain.invariants.catkit.core import AsyncKleisli
    from anomalon_kernel.domain.primitives.result import Err, Ok, Result

    cfg = config
    h = habit

    async def run(input_ham: Any) -> Result[dict[str, Any], BaseException]:
        try:
            out = await reactor_run(input_ham, cfg, h)
            return Ok(out)
        except BaseException as e:
            return Err(e)

    return AsyncKleisli(run)
