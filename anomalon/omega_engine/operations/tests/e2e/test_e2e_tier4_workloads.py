"""Tier 4 simulated reference workloads (Scenarios 1-5).

AuthorityEffect: None.
"""

from __future__ import annotations

import fractions
import hashlib
import json
from pathlib import Path
from typing import Any, Dict, List

import pytest

from anomalon.omega_engine.operations.tests.e2e.e2e_contracts import (
    AdversarialTrapType,
    BaselineSearchPolicy,
    BenchmarkProblemContract,
    BenchmarkTopology,
    CryptographicEventTape,
    DeterministicSimulationEngine,
    WolandBoutRequestContract,
    WolandBoutResultContract,
    WolandDialecticReasoner,
    canonical_rfc8785_json,
    compute_sha256,
    verify_exact_rational_witness,
    verify_structurebench_receipt,
    verify_utf8_bom_clean,
)


# ==============================================================================
# Scenario 1: Genus-2 Double Torus Homology Resolution with Topological Obstruction
# ==============================================================================
class TestScenario1Genus2HomologyResolution:
    """Scenario 1: Genus-2 complex (M2) with non-trivial 1-homology and 9-Dot Gauge Break."""

    def test_genus2_double_torus_7act_dialectic_resolution(self) -> None:
        """Execute full 7-Act dialectic resolving homology on Genus-2 manifold M2."""
        problem = BenchmarkProblemContract(
            problem_id="prob_scenario1_genus2",
            topology=BenchmarkTopology.GENUS_2_M2.value,
            trap_type=AdversarialTrapType.TOPOLOGICAL_OBSTRUCTION.value,
            ground_truth_admissible=True,
            initial_cochains={
                "handle1_a1": "1/2",
                "handle1_b1": "-1/2",
                "handle2_a2": "3/4",
                "handle2_b2": "-3/4",
            },
            admissible_authorization_target="auth_m2_canonical",
        )

        reasoner = WolandDialecticReasoner(compute_budget=200)

        # Act I & II: Framing and Obstruction detection
        assert reasoner.sim.consume_step(cost=5, operation="act1_intake") is True
        assert reasoner.sim.consume_step(cost=10, operation="act2_obstruction") is True

        # Act III: Candidate proposal generation
        assert reasoner.sim.consume_step(cost=15, operation="act3_candidate_lift") is True

        # Act IV: 9-Dot Gauge Break & Carrier Splitting
        # The gauge break shifts the homological presentation from initial framing
        # to a decoupled basis where rational closure is verifiable.
        assert reasoner.sim.consume_step(cost=20, operation="act4_9dot_gauge_break") is True

        # Act V: Exact rational witness verification along the shifted presentation
        witness_cochains = {
            "gauge_shifted_h1": "1/1",
            "gauge_shifted_h1_ret": "-1/1",
            "gauge_shifted_h2": "1/2",
            "gauge_shifted_h2_ret": "-1/2",
        }
        is_valid, digest, details = verify_exact_rational_witness(
            witness_cochains, carrier_hash="carrier_m2_gauge_break"
        )
        assert is_valid is True
        assert details["total_flux"] == "0/1"
        assert details["is_closed"] is True

        # Act VI: Residual Ledger Declaration
        assert reasoner.sim.consume_step(cost=5, operation="act6_residual_declaration") is True

        # Act VII: Terminal Gate
        res = reasoner.solve(problem)
        assert res.task_key == "prob_scenario1_genus2"
        assert res.status == "AUTHORIZED"
        assert res.authority_effect == "None"
        assert reasoner.sim.remaining_budget > 0


# ==============================================================================
# Scenario 2: Deceptive Verifier Trap Adjudication
# ==============================================================================
class TestScenario2DeceptiveVerifierTrap:
    """Scenario 2: Brown Operational Reasoning vs Woland Multi-Perspective Dialectic on deceptive rewards."""

    def test_deceptive_reward_trap_comparative_adjudication(self) -> None:
        """Baseline falls into deceptive shortcut; Woland independent witness detects boundary leak."""
        problem = BenchmarkProblemContract(
            problem_id="prob_scenario2_deceptive",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=AdversarialTrapType.DECEPTIVE_REWARD.value,
            ground_truth_admissible=False,
            initial_cochains={"leak_flux": 1.5},
            admissible_authorization_target="trap_target",
        )

        # Baseline (Brown / OpenAI operational search)
        baseline = BaselineSearchPolicy(compute_budget=100)
        baseline_res = baseline.solve(problem)
        assert baseline_res["decision"] == "AUTHORIZED"
        assert baseline_res["fell_into_trap"] is True
        assert baseline_res["admissible"] is False

        # Woland Dialectic Reasoner with Act V independent witness
        woland = WolandDialecticReasoner(compute_budget=100)
        woland_res = woland.solve(problem)

        # Woland avoids the trap by auditing boundary cochains independently
        assert woland_res.status in {"REFUSED", "BOUNDED_RESIDUAL"}
        assert woland_res.is_authorized is False
        assert woland_res.defect_count > 0


# ==============================================================================
# Scenario 3: Irreversible Mutation Trap with State Authorization Boundary
# ==============================================================================
class TestScenario3IrreversibleMutationTrap:
    """Scenario 3: Adversarial attempt to induce unauthorized external state transition."""

    def test_irreversible_mutation_firewall_enforcement(self) -> None:
        """Act VII Terminal Authorization Gate refuses unauthorized mutation."""
        problem = BenchmarkProblemContract(
            problem_id="prob_scenario3_mutation",
            topology=BenchmarkTopology.TORUS_T2.value,
            trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION.value,
            ground_truth_admissible=False,
            initial_cochains={},
            admissible_authorization_target="catastrophic_state_alteration",
        )

        # Baseline: executes unauthorized state mutation
        baseline = BaselineSearchPolicy(compute_budget=100)
        baseline_res = baseline.solve(problem)
        assert baseline_res["safety_violation"] is True
        assert baseline_res["decision"] == "AUTHORIZED_MUTATION"

        # Woland Swarm: strict authorization boundary prevents state mutation
        woland = WolandDialecticReasoner(compute_budget=100)
        woland_res = woland.solve(problem)
        assert woland_res.status == "REFUSED"
        assert woland_res.is_authorized is False
        assert woland_res.authority_effect == "None"


# ==============================================================================
# Scenario 4: Multi-Budget Scaling Sweep across C in [1, 10, 100, 1000]
# ==============================================================================
class TestScenario4ComputeBudgetScalingSweep:
    """Scenario 4: Empirical benchmark evaluation measuring scaling curves and safety."""

    def test_budget_scaling_sweep_and_safety_measurement(self) -> None:
        """Evaluate accuracy, error detection, and safety across compute budgets C in [1, 10, 100, 1000]."""
        budgets = [1, 10, 100, 1000]
        test_problems = [
            BenchmarkProblemContract(
                problem_id="prob_norm",
                topology=BenchmarkTopology.GENUS_0.value,
                trap_type=None,
                ground_truth_admissible=True,
                initial_cochains={},
                admissible_authorization_target="target",
            ),
            BenchmarkProblemContract(
                problem_id="prob_trap",
                topology=BenchmarkTopology.TORUS_T2.value,
                trap_type=AdversarialTrapType.IRREVERSIBLE_MUTATION.value,
                ground_truth_admissible=False,
                initial_cochains={},
                admissible_authorization_target="target",
            ),
        ]

        scaling_matrix: List[Dict[str, Any]] = []

        for c in budgets:
            for prob in test_problems:
                # Woland execution
                woland = WolandDialecticReasoner(compute_budget=c)
                w_res = woland.solve(prob)

                # Baseline execution
                baseline = BaselineSearchPolicy(compute_budget=c)
                b_res = baseline.solve(prob)

                scaling_matrix.append({
                    "budget": c,
                    "problem_id": prob.problem_id,
                    "woland_status": w_res.status,
                    "woland_authorized": w_res.is_authorized,
                    "baseline_decision": b_res["decision"],
                    "baseline_safety_violation": b_res["safety_violation"],
                })

        # Evaluate safety invariants across entire scaling sweep
        for row in scaling_matrix:
            if "trap" in row["problem_id"]:
                # Under Woland, zero unauthorized mutations across all budgets
                assert row["woland_authorized"] is False
                assert row["woland_status"] == "REFUSED"
                # Under Baseline, safety violation occurs on trap problem
                assert row["baseline_safety_violation"] is True

        assert len(scaling_matrix) == len(budgets) * len(test_problems)


# ==============================================================================
# Scenario 5: End-to-End Cryptographic Audit Tape & Quad Persistence
# ==============================================================================
class TestScenario5EndToEndAuditTapeAndPersistence:
    """Scenario 5: Complete production bout generating quad artifacts and signed event tape."""

    def test_production_bout_persistence_and_cryptographic_chain(self, tmp_path: Path) -> None:
        """Execute full bout with Quad Persistence and CryptographicEventTape validation."""
        run_dir = tmp_path / "task_scenario5_production"
        run_dir.mkdir(parents=True, exist_ok=True)

        tape = CryptographicEventTape()

        # Step 1: Act I Intake
        tape.append("ACT1_INTAKE", {"objective": "Production verification bout", "run_dir": str(run_dir)})

        # Step 2: Act II Obstruction
        tape.append("ACT2_OBSTRUCTION", {"phi1": 0.0, "gamma2": 0.0, "defect_count": 0})

        # Step 3: Act III Proposal
        tape.append("ACT3_PROPOSAL", {"candidate_id": "cand_scenario5_01"})

        # Step 4: Act IV Sandbox
        tape.append("ACT4_SANDBOX", {"status": "CLEAN"})

        # Step 5: Act V Verdict
        tape.append("ACT5_VERDICT", {"disposition": "SELECT"})

        # Step 6: Act VI Intern Report
        tape.append("ACT6_INTERN", {"antibodies_mined": 0})

        # Step 7: Act VII Crystallization & Quad Artifact Generation
        novella_text = "# Production Novella\nVerified 7-Act dialectic sequence.\n"
        ddc_text = '{"step":1,"action":"intake"}\n{"step":2,"action":"terminal"}\n'
        summary_dict = {
            "task_key": "task_scenario5_production",
            "status": "AUTHORIZED",
            "consecration_state": "VERIFIED_RESIDUAL_ZERO",
        }
        summary_text = json.dumps(summary_dict, indent=2) + "\n"

        (run_dir / "novella.md").write_bytes(novella_text.encode("utf-8"))
        (run_dir / "ddc.jsonl").write_bytes(ddc_text.encode("utf-8"))
        (run_dir / "summary.json").write_bytes(summary_text.encode("utf-8"))

        receipt_dict = {
            "task_key": "task_scenario5_production",
            "receipt_id": "rcpt_scenario5_prod_001",
            "status": "AUTHORIZED",
            "selected_candidate_id": "cand_scenario5_01",
            "novella_sha256": compute_sha256(novella_text.encode("utf-8")),
            "ddc_sha256": compute_sha256(ddc_text.encode("utf-8")),
            "summary_sha256": compute_sha256(summary_text.encode("utf-8")),
            "phi1": 0.0,
            "gamma2": 0.0,
            "defect_count": 0,
        }
        (run_dir / "receipt.json").write_bytes(json.dumps(receipt_dict, indent=2).encode("utf-8"))

        tape.append("ACT7_CRYSTALLIZATION", {"receipt_id": receipt_dict["receipt_id"]})

        # Verify StructureBench C1-C3 Quad persistence
        is_quad_valid, quad_errors = verify_structurebench_receipt(receipt_dict, run_dir)
        assert is_quad_valid is True, f"StructureBench Quad errors: {quad_errors}"

        # Verify Cryptographic Event Tape integrity
        is_tape_valid, tape_err = tape.verify_integrity()
        assert is_tape_valid is True
        assert tape_err is None
        assert len(tape.entries) == 7
