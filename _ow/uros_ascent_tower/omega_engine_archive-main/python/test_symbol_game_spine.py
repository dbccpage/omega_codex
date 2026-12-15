import asyncio
import tracemalloc
import numpy as np
import pytest
from fractions import Fraction

from omega_solvers.phi_l1_lp import solve_phi
from omega_operator_algebra.operator_algebra import (
    OperatorRegistry,
    CompositionTable,
    ClassificationInput,
    classify,
    DeclaredAction,
    TieRCertificate,
    lexicographic_tie_break,
)
from omega_engines.async_engine import AsyncHomologicalEngine


# ===========================================================================
# PART I: Homological & Operator Classification Tests (Tests 1–5)
# ===========================================================================


def test_1_linear_tree_exact_repair_emission():
    # Linear tree path graph: V = 3, E = 2
    # Row 0: -v0 + v1
    # Row 1: -v1 + v2
    d0 = np.array([[-1, 1, 0], [0, -1, 1]], dtype=float)

    omega = np.array([0.5, 0.3], dtype=float)
    phi1_before = float(np.sum(np.abs(omega)))

    # Solve L1 minimization: min_f ||omega - B f||_1
    f_star, h1, cert = solve_phi(d0, omega)
    phi1_after = float(cert.phi1)

    assert abs(phi1_after) < 1e-9, "Tree topology must resolve all obstructions to 0"
    assert phi1_before - phi1_after > 1e-9, "Reduction must be positive"
    assert cert.verify(), "LP dual certificate must be valid"


def test_2_cycle_graph_residual_projection_emission():
    # Cycle graph C3: V = 3, E = 3
    d0 = np.array([[-1, 1, 0], [0, -1, 1], [1, 0, -1]], dtype=float)

    omega = np.array([0.9, 0.1, 0.5], dtype=float)
    phi1_before = float(np.sum(np.abs(omega)))

    f_star, h1, cert = solve_phi(d0, omega)
    phi1_after = float(cert.phi1)

    # Reduction must be 0 for positive-only cochains on cycle
    reduction = phi1_before - phi1_after
    assert abs(reduction) < 1e-9, (
        "Positive-only cochain on cycle must have 0 L1 reduction"
    )
    assert cert.verify(), "LP dual certificate must verify"


def test_3_priority_classifier_soundness():
    # Setup overlapping triggers.
    # Scenario: Both a policy-violating mutation occurs AND a valid context is present.
    # Policy says: M has highest priority, so it must resolve to M.
    input_data = ClassificationInput(
        has_context_declaration=True,
        has_exact_repair_witness=True,
        violates_integrity=True,  # Violating mutation is present
    )
    result = classify(input_data)
    assert result.name == "M", (
        "Mutation (M) must take precedence over context and repair"
    )

    # Scenario: Context present, exact repair present.
    # Policy: C precedes E.
    input_data_ce = ClassificationInput(
        has_context_declaration=True,
        has_exact_repair_witness=True,
    )
    result_ce = classify(input_data_ce)
    assert result_ce.name == "C", (
        "Context (C) must take precedence over Exact Repair (E)"
    )


def test_4_quotient_isometry_classification():
    # Transposing edges on cycle complex: preserves Phi1 but changes representative
    omega = np.array([0.9, 0.1, 0.5], dtype=float)
    omega_prime = np.array([0.1, 0.9, 0.5], dtype=float)

    phi1_omega = float(np.sum(np.abs(omega)))
    phi1_omega_prime = float(np.sum(np.abs(omega_prime)))

    # Both have the same norm (1.5)
    assert abs(phi1_omega - phi1_omega_prime) < 1e-9

    # Classify an isometry operator
    # An action is Class I if it preserves Phi1 but is not exact (does not keep [x] = [x]).
    # We simulate this via ClassificationInput
    input_data = ClassificationInput(
        has_quotient_isometry_witness=True,
        has_exact_repair_witness=False,
    )
    result = classify(input_data)
    assert result.name == "I", (
        "Phi-preserving non-exact action must classify as Isometry (I)"
    )


def test_5_deterministic_tie_breaking():
    # Test degenerate L1 residuals
    residual_rep1 = (Fraction(1, 2), Fraction(-1, 2))
    residual_rep2 = (Fraction(-1, 2), Fraction(1, 2))

    # Apply tie breaker
    tier1 = lexicographic_tie_break([residual_rep1, residual_rep2])
    tier2 = lexicographic_tie_break([residual_rep1, residual_rep2])

    assert isinstance(tier1, TieRCertificate)
    assert tier1.representative == tier2.representative, (
        "Tie-breaker must be deterministic on replay"
    )

    # Test classification when tie policy is absent or non-deterministic
    input_no_tie = ClassificationInput(
        has_residual_certificate=True,
        attempts_residual_projection=True,
        tie_policy_present=False,  # Absent tie policy
    )
    result = classify(input_no_tie)
    assert result.name == "M", "Missing tie-breaker must result in mutation refusal (M)"


# ===========================================================================
# PART II: Composition & Compression Law Tests (Tests 6–8)
# ===========================================================================


def test_6_e_r_absorption():
    registry = OperatorRegistry()

    # Register C, E, R
    registry.register(
        DeclaredAction(
            classify(ClassificationInput(has_context_declaration=True)), "C#1", 1
        )
    )
    registry.register(
        DeclaredAction(
            classify(ClassificationInput(has_exact_repair_witness=True)), "E#2", 2
        )
    )
    registry.register(
        DeclaredAction(
            classify(
                ClassificationInput(
                    has_residual_certificate=True,
                    attempts_residual_projection=True,
                    tie_policy_present=True,
                )
            ),
            "R#3",
            3,
        )
    )

    actions = registry.all_actions()
    composable, canonical_form = registry.compose_all()
    assert composable

    # Deduplicated order should be E, C, R
    assert [c.name for c in canonical_form] == ["E", "C", "R"]

    # Semantic compression cancels E due to downstream R
    compressed = CompositionTable.semantic_compress(actions)
    assert [c.name for c in compressed] == ["C", "R"], (
        "E must be absorbed by downstream R"
    )


def test_7_isometry_repair_transport():
    # Test that isometry and exact repair compose and sort properly
    # I ∘ E is equivalent to E' ∘ I, which sorts as E, I.
    registry = OperatorRegistry()
    registry.register(
        DeclaredAction(
            classify(
                ClassificationInput(
                    has_quotient_isometry_witness=True, has_exact_repair_witness=False
                )
            ),
            "I#1",
            1,
        )
    )
    registry.register(
        DeclaredAction(
            classify(ClassificationInput(has_exact_repair_witness=True)), "E#2", 2
        )
    )

    composable, canonical = registry.compose_all()
    assert composable
    assert [c.name for c in canonical] == ["E", "I"], (
        "Canonical ordering must place E before I"
    )


def test_8_mutation_refusal_firewall():
    # Class M operator poisons the composition
    registry = OperatorRegistry()
    registry.register(
        DeclaredAction(
            classify(ClassificationInput(has_context_declaration=True)), "C#1", 1
        )
    )
    registry.register(
        DeclaredAction(classify(ClassificationInput(violates_integrity=True)), "M#2", 2)
    )
    registry.register(
        DeclaredAction(
            classify(
                ClassificationInput(
                    has_residual_certificate=True,
                    attempts_residual_projection=True,
                    tie_policy_present=True,
                )
            ),
            "R#3",
            3,
        )
    )

    composable, _ = registry.compose_all()
    assert not composable, "Sequence containing M must poison the composition"


@pytest.fixture
def anyio_backend():
    return "asyncio"


@pytest.mark.anyio
async def test_9_thread_pool_offloading_responsiveness():
    engine = AsyncHomologicalEngine(num_workers=4)
    await engine.start()

    loop = asyncio.get_running_loop()
    latency_spikes = []

    # Background task to monitor loop responsiveness
    async def monitor_latency():
        for _ in range(200):
            t0 = loop.time()
            await asyncio.sleep(0.001)
            t1 = loop.time()
            latency_spikes.append((t1 - t0 - 0.001) * 1000.0)

    monitor_task = asyncio.create_task(monitor_latency())

    # Queue several heavy solver queries
    prompts = [
        "I need a fast sorting algorithm. However, it must not use any comparative operations, but it also must run in O(1) time.",
        "Implement a bubble sort algorithm in Python that accepts a list of integers and returns it sorted in ascending order.",
    ]

    events = []
    for i in range(20):
        ev = await engine.submit(f"q_{i}", prompts[i % len(prompts)], "cycle")
        events.append(ev)

    # Wait for all queries to complete
    await asyncio.gather(*(ev.wait() for ev in events))
    await monitor_task
    await engine.stop()

    # Verify loop responsiveness
    max_spike = max(latency_spikes)
    # Usually thread offloading ensures loop lag is < 50ms, let's assert a generous 100ms threshold
    # to account for CI/CD container overhead.
    assert max_spike < 100.0, (
        f"Asynchronous loop was blocked: max latency spike was {max_spike:.2f} ms"
    )


@pytest.mark.anyio
async def test_10_allocation_stability_leak_free_concurrency():
    engine = AsyncHomologicalEngine(num_workers=4)
    await engine.start()

    prompt = "Write a script that does some calculations on input data. It should be fast and simple."

    # Warmup
    events = [await engine.submit(f"warm_{i}", prompt, "tree") for i in range(5)]
    await asyncio.gather(*(ev.wait() for ev in events))

    # Start tracking allocations
    tracemalloc.start()
    mem_before, _ = tracemalloc.get_traced_memory()

    # Process 50 queries
    events = [await engine.submit(f"run_{i}", prompt, "tree") for i in range(50)]
    await asyncio.gather(*(ev.wait() for ev in events))

    mem_after, mem_peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    await engine.stop()

    # Ensure net growth is bounded (storing 50 results in dict should take < 150 KB)
    net_growth_kb = (mem_after - mem_before) / 1024.0
    assert net_growth_kb < 150.0, (
        f"Memory growth exceeded limit: {net_growth_kb:.2f} KiB"
    )
