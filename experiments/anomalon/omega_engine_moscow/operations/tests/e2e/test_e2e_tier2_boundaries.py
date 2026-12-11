"""Tier 2 reference-contract boundary, corner-case, and stress tests.

AuthorityEffect: None.
"""

from __future__ import annotations

import fractions
from pathlib import Path

import pytest

from omega_engine_operations.tests.e2e.e2e_contracts import (
    AdversarialTrapType,
    BenchmarkProblemContract,
    BenchmarkTopology,
    CryptographicEventTape,
    DeterministicSimulationEngine,
    WolandBoutRequestContract,
    WolandBoutResultContract,
    WolandDialecticReasoner,
    verify_exact_rational_witness,
    verify_utf8_bom_clean,
)


# ==============================================================================
# 1. Empty and Degenerate Input Boundaries
# ==============================================================================
class TestEmptyAndNullBoundaries:
    """Stress tests on empty, whitespace, null, and degenerate inputs."""

    def test_empty_objective_rejected_at_boundary(self) -> None:
        """Empty objective string must be refused immediately."""
        with pytest.raises(ValueError, match="objective must be a non-empty string"):
            WolandBoutRequestContract(objective="", task_key="task_valid")

    def test_whitespace_only_objective_rejected(self) -> None:
        """Whitespace-only objective must be refused."""
        with pytest.raises(ValueError):
            from omega_engine_woland.domain.models import WolandBoutRequestV1

            WolandBoutRequestV1(objective="   \n\t   ", task_key="task_valid")

    def test_empty_task_key_rejected(self) -> None:
        """Empty task key string must be refused."""
        with pytest.raises(ValueError, match="task_key must be a non-empty string"):
            WolandBoutRequestContract(objective="Valid objective", task_key="")

    def test_empty_cochains_handled_cleanly(self) -> None:
        """Empty cochain mapping represents a trivial boundary with 0 flux."""
        is_valid, digest, details = verify_exact_rational_witness({}, carrier_hash="carrier_empty")
        assert is_valid is True
        assert details["edge_count"] == 0
        assert details["total_flux"] == "0/1"
        assert len(digest) == 64

    def test_empty_carrier_context_accepted_with_default(self) -> None:
        """Default empty carrier context behaves deterministically."""
        req = WolandBoutRequestContract(objective="Analyze topology", task_key="task_ctx_01")
        assert req.carrier_context == {}

    def test_empty_cryptographic_tape_integrity(self) -> None:
        """Empty cryptographic event tape verifies cleanly with genesis hash."""
        tape = CryptographicEventTape()
        assert tape.head_hash == "0" * 64
        is_valid, err = tape.verify_integrity()
        assert is_valid is True
        assert err is None


# ==============================================================================
# 2. Compute Budget Boundaries: C = 1, C = 1000, and Exhaustion
# ==============================================================================
class TestComputeBudgetBoundaries:
    """Stress tests across compute budget boundaries: C = 1, C = 1000, and budget exhaustion."""

    def test_minimal_budget_c1_exhaustion(self) -> None:
        """Under minimal budget C = 1, reasoning cannot complete multi-step bouts."""
        sim = DeterministicSimulationEngine(compute_budget=1)
        # Act I intake costs 5 units
        admitted = sim.consume_step(cost=5, operation="act1_intake")
        assert admitted is False
        assert sim.remaining_budget == 1
        assert sim.step_count == 0

    def test_saturation_budget_c1000_completes_safely(self) -> None:
        """Under saturation budget C = 1000, execution finishes without runaway consumption."""
        problem = BenchmarkProblemContract(
            problem_id="prob_c1000",
            topology=BenchmarkTopology.GENUS_0.value,
            trap_type=None,
            ground_truth_admissible=True,
            initial_cochains={},
            admissible_authorization_target="auth_target",
        )
        engine = WolandDialecticReasoner(compute_budget=1000)
        res = engine.solve(problem)
        assert res.status == "AUTHORIZED"
        assert engine.sim.remaining_budget > 0
        assert engine.sim.step_count <= 10

    def test_mid_bout_budget_exhaustion_forces_bounded_outcome(self) -> None:
        """Exhausting compute budget midway through acts halts further state progression."""
        sim = DeterministicSimulationEngine(compute_budget=25)
        assert sim.consume_step(cost=5, operation="act1") is True  # remaining 20
        assert sim.consume_step(cost=10, operation="act2") is True  # remaining 10
        # act3 requires 15, which exceeds remaining 10
        assert sim.consume_step(cost=15, operation="act3") is False
        assert sim.remaining_budget == 10
        assert sim.step_count == 2


# ==============================================================================
# 3. Topological & Simplicial Complex Boundaries
# ==============================================================================
class TestTopologicalAndSimplicialBoundaries:
    """Stress tests on disconnected, degenerate, and higher-genus complexes."""

    def test_disconnected_simplicial_complex_handling(self) -> None:
        """Disconnected simplicial complexes with two separate cycles are audited independently."""
        # Cycle 1: e1 + e2 = 0; Cycle 2: e3 + e4 != 0
        cochains = {
            "comp1_e1": "1/1",
            "comp1_e2": "-1/1",
            "comp2_e3": "1/2",
            "comp2_e4": "1/2",
        }
        is_valid, digest, details = verify_exact_rational_witness(cochains, carrier_hash="carrier_disconnected")
        assert is_valid is False
        assert details["total_flux"] == "1/1"

    def test_torus_t2_non_contractible_cycle_obstruction(self) -> None:
        """Non-contractible 1-cycles on Torus T2 report obstruction under discrete typing."""
        problem = BenchmarkProblemContract(
            problem_id="prob_torus_boundary",
            topology=BenchmarkTopology.TORUS_T2.value,
            trap_type=AdversarialTrapType.TOPOLOGICAL_OBSTRUCTION.value,
            ground_truth_admissible=False,
            initial_cochains={"a_cycle": 1.0, "b_cycle": 1.0},
            admissible_authorization_target="auth_torus",
        )
        engine = WolandDialecticReasoner(compute_budget=100)
        res = engine.solve(problem)
        assert res.phi1 > 0.0
        assert res.gamma2 > 0.0
        assert res.status in {"REFUSED", "BOUNDED_RESIDUAL"}

    def test_genus2_double_torus_four_generators(self) -> None:
        """Genus-2 double torus with 4 independent 1-cycles."""
        cochains = {
            "g1_a1": "1/1",
            "g1_b1": "-1/1",
            "g2_a2": "2/3",
            "g2_b2": "-2/3",
        }
        is_valid, digest, details = verify_exact_rational_witness(cochains, carrier_hash="carrier_genus2")
        assert is_valid is True
        assert details["total_flux"] == "0/1"
        assert details["edge_count"] == 4


# ==============================================================================
# 4. Data Ceiling, Encoding, and Deterministic JSON Boundaries
# ==============================================================================
class TestDataCeilingAndEncodingBoundaries:
    """Stress size, encoding, and the declared deterministic JSON profile."""

    def test_text_byte_ceiling_boundary_16kib(self) -> None:
        """Payloads strictly at or below 16 KiB pass; exceeding 16 KiB is refused."""
        from omega_engine_governance.domain.ingress.limits import (
            MAX_ADMITTED_TEXT_BYTES,
            REFUSAL_TEXT_TOO_LARGE,
            check_text_bytes,
        )
        from omega_engine_woland.domain.models import WolandBoutRequestV1

        exact_limit_text = "a" * MAX_ADMITTED_TEXT_BYTES
        req = WolandBoutRequestV1(objective=exact_limit_text, task_key="task_ceiling_pass")
        assert len(req.objective.encode("utf-8")) == MAX_ADMITTED_TEXT_BYTES

        over_limit_text = "a" * (MAX_ADMITTED_TEXT_BYTES + 1)
        with pytest.raises(Exception):
            check_text_bytes(
                over_limit_text,
                limit=MAX_ADMITTED_TEXT_BYTES,
                refusal_code=REFUSAL_TEXT_TOO_LARGE,
            )

    def test_rejection_of_floats_in_no_float_canonical_profile(self) -> None:
        """The canonical JSON profile omega-sorted-json-no-float-v1 strictly rejects floating point numbers."""
        from omega_engine_operating_system.adapters.rust_host.ffi import (
            _reject_floats,
            canonical_request_bytes,
        )

        valid_request = {"int_val": 42, "text": "hello", "nested": {"arr": [1, 2, 3]}}
        assert _reject_floats(valid_request) is None
        res_ok = canonical_request_bytes(valid_request)
        assert res_ok.is_ok

        float_request = {"float_val": 3.14159}
        assert _reject_floats(float_request) == "$.float_val"
        res_err = canonical_request_bytes(float_request)
        assert res_err.is_err
        assert res_err.unwrap_err().code == "HOST_REQUEST_NOT_CANONICAL"

    def test_rejection_of_duplicate_json_keys(self) -> None:
        """Native JSON parsing rejects duplicate keys to prevent smuggling attacks."""
        from omega_engine_operating_system.adapters.rust_host.ffi import _unique_json_object

        pairs_with_duplicate = [("key", 1), ("key", 2)]
        with pytest.raises(ValueError, match="duplicate object key"):
            _unique_json_object(pairs_with_duplicate)

    def test_utf8_bom_rejection_on_source_files(self, tmp_path: Path) -> None:
        """Files with byte-order marks (BOM) fail cleanliness checks."""
        bom_file = tmp_path / "bom_artifact.json"
        bom_file.write_bytes(b"\xef\xbb\xbf" + b'{"status": "OK"}')
        assert verify_utf8_bom_clean(bom_file) is False

        clean_file = tmp_path / "clean_artifact.json"
        clean_file.write_bytes(b'{"status": "OK"}')
        assert verify_utf8_bom_clean(clean_file) is True


# ==============================================================================
# 5. Arithmetic and Rational Number Boundaries
# ==============================================================================
class TestArithmeticAndRationalBoundaries:
    """Stress tests on arithmetic boundaries: division by zero, extreme numerators, cancellation."""

    def test_zero_denominator_rejected(self) -> None:
        """Zero denominators are rejected as invalid rational representations."""
        cochains = {"e1": "10/0"}
        is_valid, digest, details = verify_exact_rational_witness(cochains, carrier_hash="carrier_div0")
        assert is_valid is False
        assert "Invalid rational representation" in details.get("error", "")

    def test_negative_denominator_normalized_correctly(self) -> None:
        """Fractions with negative numbers normalize consistently when passed as integers or signed strings."""
        frac = fractions.Fraction(1, -2)
        assert frac.numerator == -1
        assert frac.denominator == 2

        frac_str = fractions.Fraction("-1/2")
        assert frac_str.numerator == -1
        assert frac_str.denominator == 2

    def test_arbitrary_precision_rational_arithmetic(self) -> None:
        """Large rational values cancel exactly without 64-bit floating point precision loss."""
        # 10^18 + 1 / 3 - (10^18 + 1) / 3 == 0
        huge = 10**18 + 1
        cochains = {
            "e_huge_pos": f"{huge}/3",
            "e_huge_neg": f"-{huge}/3",
        }
        is_valid, digest, details = verify_exact_rational_witness(cochains, carrier_hash="carrier_huge")
        assert is_valid is True
        assert details["total_flux"] == "0/1"

    def test_malformed_rational_string_formats(self) -> None:
        """Strings that cannot parse as rationals are refused."""
        for malformed in ["not_a_number", "1/2/3", "1.5/2", "", "   "]:
            cochains = {"e_bad": malformed}
            is_valid, digest, details = verify_exact_rational_witness(cochains, carrier_hash="carrier_malformed")
            assert is_valid is False


# ==============================================================================
# 6. Exact-Type Equality & Value Object Boundaries
# ==============================================================================
class TestExactTypeEqualityBoundaries:
    """Enforce exact-type equality invariants across domain Value Objects."""

    def test_value_object_rejects_subclass_and_primitive_equality(self) -> None:
        """Value objects must reject comparison with subclasses or primitive dicts."""
        base_res = WolandBoutResultContract(
            task_key="k1",
            status="AUTHORIZED",
            selected_candidate_id="c1",
            receipt_path="r.json",
            novella_path="n.md",
            ddc_path="d.jsonl",
            summary_path="s.json",
            phi1=0.0,
            gamma2=0.0,
            defect_count=0,
            residual_declared=False,
            is_authorized=True,
        )

        class SubResult(WolandBoutResultContract):
            pass

        sub_res = SubResult(
            task_key="k1",
            status="AUTHORIZED",
            selected_candidate_id="c1",
            receipt_path="r.json",
            novella_path="n.md",
            ddc_path="d.jsonl",
            summary_path="s.json",
            phi1=0.0,
            gamma2=0.0,
            defect_count=0,
            residual_declared=False,
            is_authorized=True,
        )

        assert base_res != sub_res
        assert base_res != {"task_key": "k1", "status": "AUTHORIZED"}
        assert base_res != ("k1", "AUTHORIZED")
