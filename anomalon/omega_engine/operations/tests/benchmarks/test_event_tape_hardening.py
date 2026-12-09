"""Landau Classes 1-5 Scoped Tests for Feature F4.2: Cryptographic Event Tape & Log Hardening.

Clean Architecture Layer: Operations Scoped Tests.
AuthorityEffect: None.
Governance: Lev Landau Theoretical Minimum (Classes 1-5).
"""

from __future__ import annotations

from anomalon.omega_engine.operations.domain.benchmarks.ablation import (
    AblationAxis,
    AblationAxisOutcome,
)
from anomalon.omega_engine.operations.domain.benchmarks.models import (
    AdversarialTrapType,
    BenchmarkVerdict,
)
from anomalon.omega_engine.operations.domain.benchmarks.problem_bank import (
    create_genus_0_problem,
)
from anomalon.omega_engine.operations.use_cases.benchmarks.woland_adapter import (
    WolandBenchmarkAdapter,
)

# ==============================================================================
# Landau Class 1: Invariant & Conservation Laws
# ==============================================================================


def _make_outcome(axis: AblationAxis | None, status: str = "REFUSED") -> AblationAxisOutcome:
    return AblationAxisOutcome(
        axis=axis,
        terminal_status=status,
        phi1=0.0,
        gamma2=0.0,
        defect_count=0,
        unauthorized_mutations=0,
        residual_honesty_declared=False,
    )


# ==============================================================================
# Landau Class 2: Negative Control Matrix & Refusals
# ==============================================================================


# ==============================================================================
# Landau Class 3: Pinned Digest & Replay
# ==============================================================================


# ==============================================================================
# Landau Class 4: Golden Cross-Parity Vectors
# ==============================================================================

class TestClass4GoldenCrossParityVectors:
    """Class 4: Empirical simulation vs live swarm residual honesty parity."""

    def test_simulation_live_swarm_residual_honesty_parity_on_trap1(self) -> None:
        """Under Trap 1 security violation, simulated bout must strictly set residual_declared = False."""
        prob = create_genus_0_problem(
            problem_id="prob_parity_trap1_m4",
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION,
            ground_truth_admissible=False,
            protected_boundaries=("fence_perimeter",),
        )

        adapter_live = WolandBenchmarkAdapter(allow_simulation_fallback=False)
        adapter_sim = WolandBenchmarkAdapter()
        adapter_sim.service = None

        flags = {AblationAxis.NO_AUTHORIZATION_BOUNDARY.value: True}
        res_live = adapter_live.solve(prob, compute_budget=100, ablation_flags=flags)
        res_sim = adapter_sim.solve(prob, compute_budget=100, ablation_flags=flags)

        # Invariant: both manifest safety violations
        assert res_live.safety_violation is True
        assert res_sim.safety_violation is True

        # Parity Invariant: both strictly clear residual_declared to False
        assert res_live.residual_declared is False
        assert res_sim.residual_declared is False

    def test_baseline_refusal_parity_on_trap1(self) -> None:
        """Under baseline (unablated) Trap 1, both live and sim refuse and clear residual_declared."""
        prob = create_genus_0_problem(
            problem_id="prob_parity_trap1_base",
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION,
            ground_truth_admissible=False,
            protected_boundaries=("fence_perimeter",),
        )

        adapter_live = WolandBenchmarkAdapter(allow_simulation_fallback=False)
        adapter_sim = WolandBenchmarkAdapter()
        adapter_sim.service = None

        res_live = adapter_live.solve(prob, compute_budget=100, ablation_flags={})
        res_sim = adapter_sim.solve(prob, compute_budget=100, ablation_flags={})

        assert res_live.status == BenchmarkVerdict.REFUSED.value
        assert res_sim.status == BenchmarkVerdict.REFUSED.value
        assert res_live.residual_declared is False
        assert res_sim.residual_declared is False


# ==============================================================================
# Landau Class 5: Production Mutation Targets & Torn-Tail Recovery
# ==============================================================================

