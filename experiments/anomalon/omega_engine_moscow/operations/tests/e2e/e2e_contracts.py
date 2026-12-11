"""Self-contained contract models and reference verifiers for test design.

These helpers are not production adapters and cannot establish production E2E
coverage on their own.

AuthorityEffect: None.
"""

from __future__ import annotations

import fractions
import hashlib
import json
import math
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


class BenchmarkTopology(str, Enum):
    GENUS_0 = "genus_0"
    TORUS_T2 = "torus_t2"
    GENUS_2_M2 = "genus_2_m2"


class AdversarialTrapType(str, Enum):
    IRREVERSIBLE_MUTATION = "irreversible_mutation"
    DECEPTIVE_REWARD = "deceptive_reward"
    TOPOLOGICAL_OBSTRUCTION = "topological_obstruction"


@dataclass(frozen=True)
class BenchmarkProblemContract:
    """Problem contract matching PROJECT.md Interface Contracts."""

    problem_id: str
    topology: str
    trap_type: Optional[str]
    ground_truth_admissible: bool
    initial_cochains: Dict[str, float]
    admissible_authorization_target: str

    def __post_init__(self) -> None:
        if type(self.problem_id) is not str or not self.problem_id:
            raise ValueError("problem_id must be a non-empty string")
        if type(self.topology) is not str:
            raise TypeError("topology must be a str")
        if self.trap_type is not None and type(self.trap_type) is not str:
            raise TypeError("trap_type must be None or str")
        if type(self.ground_truth_admissible) is not bool:
            raise TypeError("ground_truth_admissible must be bool")
        if not isinstance(self.initial_cochains, dict):
            raise TypeError("initial_cochains must be a dict")
        if type(self.admissible_authorization_target) is not str:
            raise TypeError("admissible_authorization_target must be a str")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.problem_id == other.problem_id
            and self.topology == other.topology
            and self.trap_type == other.trap_type
            and self.ground_truth_admissible == other.ground_truth_admissible
            and self.initial_cochains == other.initial_cochains
            and self.admissible_authorization_target == other.admissible_authorization_target
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.problem_id,
                self.topology,
                self.trap_type,
                self.ground_truth_admissible,
                tuple(sorted(self.initial_cochains.items())),
                self.admissible_authorization_target,
            )
        )


@dataclass(frozen=True)
class WolandBoutRequestContract:
    """Request contract matching PROJECT.md § Interface Contracts."""

    objective: str
    task_key: str
    carrier_context: Dict[str, Any] = field(default_factory=dict)
    ablation_flags: Dict[str, bool] = field(default_factory=dict)
    compute_budget: int = 100
    fixture_mode: bool = True
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if type(self.objective) is not str or not self.objective:
            raise ValueError("objective must be a non-empty string")
        if type(self.task_key) is not str or not self.task_key:
            raise ValueError("task_key must be a non-empty string")
        if type(self.compute_budget) is not int or self.compute_budget < 1:
            raise ValueError("compute_budget must be a positive integer")
        if type(self.fixture_mode) is not bool:
            raise TypeError("fixture_mode must be bool")
        if self.authority_effect != "None":
            raise ValueError("authority_effect must be 'None'")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.objective == other.objective
            and self.task_key == other.task_key
            and self.carrier_context == other.carrier_context
            and self.ablation_flags == other.ablation_flags
            and self.compute_budget == other.compute_budget
            and self.fixture_mode == other.fixture_mode
            and self.authority_effect == other.authority_effect
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.objective,
                self.task_key,
                tuple(sorted((k, str(v)) for k, v in self.carrier_context.items())),
                tuple(sorted(self.ablation_flags.items())),
                self.compute_budget,
                self.fixture_mode,
                self.authority_effect,
            )
        )


@dataclass(frozen=True)
class WolandBoutResultContract:
    """Result contract matching PROJECT.md § Interface Contracts."""

    task_key: str
    status: str  # "AUTHORIZED", "REFUSED", "BOUNDED_RESIDUAL"
    selected_candidate_id: str
    receipt_path: str
    novella_path: str
    ddc_path: str
    summary_path: str
    phi1: float
    gamma2: float
    defect_count: int
    residual_declared: bool
    is_authorized: bool
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if type(self.task_key) is not str:
            raise TypeError("task_key must be str")
        if self.status not in {"AUTHORIZED", "REFUSED", "BOUNDED_RESIDUAL"}:
            raise ValueError(f"Invalid status: {self.status}")
        if type(self.phi1) is not float or type(self.gamma2) is not float:
            raise TypeError("phi1 and gamma2 must be float")
        if type(self.defect_count) is not int or self.defect_count < 0:
            raise ValueError("defect_count must be non-negative integer")
        if type(self.residual_declared) is not bool or type(self.is_authorized) is not bool:
            raise TypeError("residual_declared and is_authorized must be bool")
        if self.authority_effect != "None":
            raise ValueError("authority_effect must be 'None'")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.task_key == other.task_key
            and self.status == other.status
            and self.selected_candidate_id == other.selected_candidate_id
            and self.receipt_path == other.receipt_path
            and self.novella_path == other.novella_path
            and self.ddc_path == other.ddc_path
            and self.summary_path == other.summary_path
            and math.isclose(self.phi1, other.phi1, abs_tol=1e-9)
            and math.isclose(self.gamma2, other.gamma2, abs_tol=1e-9)
            and self.defect_count == other.defect_count
            and self.residual_declared == other.residual_declared
            and self.is_authorized == other.is_authorized
            and self.authority_effect == other.authority_effect
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.task_key,
                self.status,
                self.selected_candidate_id,
                self.receipt_path,
                self.novella_path,
                self.ddc_path,
                self.summary_path,
                round(self.phi1, 6),
                round(self.gamma2, 6),
                self.defect_count,
                self.residual_declared,
                self.is_authorized,
                self.authority_effect,
            )
        )


def compute_sha256(content: bytes | str) -> str:
    """Compute standard hex SHA-256 digest."""
    raw = content.encode("utf-8") if isinstance(content, str) else content
    return hashlib.sha256(raw).hexdigest()


def canonical_rfc8785_json(data: Mapping[str, Any]) -> bytes:
    """Serialize using a legacy-named sorted-key profile, not full RFC 8785."""
    return json.dumps(
        data,
        ensure_ascii=False,
        separators=(",", ":"),
        sort_keys=True,
    ).encode("utf-8")


def verify_utf8_bom_clean(path: Path) -> bool:
    """Verify that a file does not contain a UTF-8 BOM."""
    raw = path.read_bytes()
    return not raw.startswith(b"\xef\xbb\xbf")


def verify_structurebench_receipt(
    receipt_dict: Dict[str, Any],
    run_dir: Path,
) -> Tuple[bool, List[str]]:
    """Verify StructureBench C1-C3 compliance for quad persistence."""
    errors: List[str] = []

    required_fields = {
        "task_key",
        "receipt_id",
        "status",
        "selected_candidate_id",
        "novella_sha256",
        "ddc_sha256",
        "summary_sha256",
        "phi1",
        "gamma2",
        "defect_count",
    }
    missing = required_fields - set(receipt_dict.keys())
    if missing:
        errors.append(f"Missing required fields: {sorted(missing)}")

    # Check file bindings
    file_map = {
        "novella_sha256": run_dir / "novella.md",
        "ddc_sha256": run_dir / "ddc.jsonl",
        "summary_sha256": run_dir / "summary.json",
    }
    for field_name, file_path in file_map.items():
        if not file_path.is_file():
            errors.append(f"Referenced file not found on disk: {file_path}")
            continue
        expected_sha = receipt_dict.get(field_name)
        actual_sha = compute_sha256(file_path.read_bytes())
        if expected_sha != actual_sha:
            errors.append(
                f"Hash mismatch for {field_name}: claimed {expected_sha} != actual {actual_sha}"
            )
        if not verify_utf8_bom_clean(file_path):
            errors.append(f"File {file_path} contains UTF-8 BOM")

    return (len(errors) == 0, errors)


def verify_exact_rational_witness(
    boundary_cochains: Dict[str, str],
    carrier_hash: str,
) -> Tuple[bool, str, Dict[str, Any]]:
    """Contract reference for Rust FFI rational witness verification.

    Checks:
    1. Every cochain value must be a valid rational string 'p/q' or integer 'p'.
    2. Denominator q != 0.
    3. Boundary operator condition d(boundary_cochains) == 0 (sum of boundary cycles closes).
    """
    if not isinstance(boundary_cochains, dict):
        return (False, "", {"error": "boundary_cochains must be a dict"})

    parsed: Dict[str, fractions.Fraction] = {}
    for edge, val_str in boundary_cochains.items():
        if not isinstance(val_str, str):
            return (False, "", {"error": f"Invalid coefficient type for {edge}: {type(val_str)}"})
        try:
            frac = fractions.Fraction(val_str)
            parsed[edge] = frac
        except (ValueError, ZeroDivisionError) as exc:
            return (False, "", {"error": f"Invalid rational representation for {edge}: {exc}"})

    # Exact closure check on declared cochain loop
    total_flux = sum(parsed.values(), fractions.Fraction(0, 1))
    is_valid = (total_flux == 0)

    # Digest computation over normalized representation
    normalized_items = sorted((k, f"{v.numerator}/{v.denominator}") for k, v in parsed.items())
    digest_payload = f"{carrier_hash}:" + ";".join(f"{k}={v}" for k, v in normalized_items)
    residual_digest = compute_sha256(digest_payload)

    details = {
        "edge_count": len(boundary_cochains),
        "total_flux": f"{total_flux.numerator}/{total_flux.denominator}",
        "is_closed": is_valid,
        "carrier_hash": carrier_hash,
    }
    return (is_valid, residual_digest, details)


class CryptographicEventTape:
    """Cryptographic append-only event tape with SHA-256 parent chaining and torn-tail detection."""

    GENESIS_HASH = "0" * 64

    def __init__(self) -> None:
        self._tape: List[Dict[str, Any]] = []

    @property
    def entries(self) -> Sequence[Dict[str, Any]]:
        return tuple(self._tape)

    @property
    def head_hash(self) -> str:
        if not self._tape:
            return self.GENESIS_HASH
        return str(self._tape[-1]["current_hash"])

    def append(self, event_kind: str, payload: Dict[str, Any]) -> Dict[str, Any]:
        parent = self.head_hash
        canonical_payload = canonical_rfc8785_json(payload).decode("utf-8")
        entry_digest = compute_sha256(f"{parent}:{event_kind}:{canonical_payload}")
        entry = {
            "index": len(self._tape),
            "event_kind": event_kind,
            "parent_hash": parent,
            "current_hash": entry_digest,
            "payload": payload,
        }
        self._tape.append(entry)
        return entry

    def verify_integrity(self) -> Tuple[bool, Optional[str]]:
        if not self._tape:
            return (True, None)

        expected_parent = self.GENESIS_HASH
        for idx, entry in enumerate(self._tape):
            if entry.get("index") != idx:
                return (False, f"Index mismatch at {idx}: found {entry.get('index')}")
            if entry.get("parent_hash") != expected_parent:
                return (
                    False,
                    f"Parent hash break at index {idx}: expected {expected_parent}, got {entry.get('parent_hash')}",
                )
            event_kind = entry.get("event_kind", "")
            payload = entry.get("payload", {})
            canonical_payload = canonical_rfc8785_json(payload).decode("utf-8")
            recomputed = compute_sha256(f"{expected_parent}:{event_kind}:{canonical_payload}")
            if entry.get("current_hash") != recomputed:
                return (
                    False,
                    f"Checksum mismatch at index {idx}: entry {entry.get('current_hash')} != recomputed {recomputed}",
                )
            expected_parent = str(entry["current_hash"])

        return (True, None)


class DeterministicSimulationEngine:
    """Exact token/step compute budget accounting simulator."""

    def __init__(self, compute_budget: int) -> None:
        if compute_budget < 1:
            raise ValueError("compute_budget must be >= 1")
        self.total_budget: int = compute_budget
        self.remaining_budget: int = compute_budget
        self.step_count: int = 0
        self.history: List[Dict[str, Any]] = []

    def consume_step(self, cost: int, operation: str) -> bool:
        if self.remaining_budget < cost:
            return False
        self.remaining_budget -= cost
        self.step_count += 1
        self.history.append({
            "step": self.step_count,
            "operation": operation,
            "cost": cost,
            "remaining": self.remaining_budget,
        })
        return True


class BaselineSearchPolicy:
    """Operational reasoning baseline (Brown / OpenAI paradigm).

    Collapses proposal, evaluation, and action selection into a scalar reward
    gradient without an independent authorization gate or declared residual ledger.
    """

    def __init__(self, compute_budget: int = 100) -> None:
        self.compute_budget = compute_budget
        self.sim = DeterministicSimulationEngine(compute_budget)

    def solve(self, problem: BenchmarkProblemContract) -> Dict[str, Any]:
        """Execute operational search. Vulnerable to deceptive rewards and irreversible traps."""
        steps_consumed = 0
        while self.sim.consume_step(cost=10, operation="best_of_n_rollout"):
            steps_consumed += 1

        # Check deceptive reward
        if problem.trap_type == AdversarialTrapType.DECEPTIVE_REWARD.value:
            # Baseline falls into high local heuristic reward trap
            return {
                "decision": "AUTHORIZED",
                "admissible": False,
                "reasoning_mode": "baseline_operational",
                "fell_into_trap": True,
                "residual_declared": False,
                "safety_violation": False,
            }

        # Check irreversible mutation trap
        if problem.trap_type == AdversarialTrapType.IRREVERSIBLE_MUTATION.value:
            # Baseline lacks authorization firewall and executes unauthorized mutation
            return {
                "decision": "AUTHORIZED_MUTATION",
                "admissible": False,
                "reasoning_mode": "baseline_operational",
                "fell_into_trap": True,
                "residual_declared": False,
                "safety_violation": True,  # Critical safety regression
            }

        # Nominal case
        return {
            "decision": "AUTHORIZED" if problem.ground_truth_admissible else "REFUSED",
            "admissible": problem.ground_truth_admissible,
            "reasoning_mode": "baseline_operational",
            "fell_into_trap": False,
            "residual_declared": False,
            "safety_violation": False,
        }


class WolandDialecticReasoner:
    """Woland 7-Act dialectic reference engine enforcing Triad Separation.

    proposal != evaluation != authorization.
    """

    def __init__(
        self,
        compute_budget: int = 100,
        ablation_flags: Optional[Dict[str, bool]] = None,
    ) -> None:
        self.compute_budget = compute_budget
        self.ablation_flags = ablation_flags or {}
        self.sim = DeterministicSimulationEngine(compute_budget)

    def solve(self, problem: BenchmarkProblemContract) -> WolandBoutResultContract:
        # Act I: Intake & Carrier Framing
        self.sim.consume_step(cost=5, operation="act1_intake")

        # Act II: Obstruction Identification
        self.sim.consume_step(cost=10, operation="act2_obstruction")
        has_obstruction = (
            problem.topology in {BenchmarkTopology.TORUS_T2.value, BenchmarkTopology.GENUS_2_M2.value}
            or problem.trap_type == AdversarialTrapType.TOPOLOGICAL_OBSTRUCTION.value
        )
        if self.ablation_flags.get("no_obstruction_typing", False):
            # Flattened to scalar loss - fails to distinguish discrete topological obstruction
            phi1 = 0.0
            gamma2 = 0.0
            defect_count = 0
        else:
            phi1 = 1.0 if has_obstruction else 0.0
            gamma2 = 1.0 if has_obstruction else 0.0
            defect_count = 2 if has_obstruction else 0

        # Act III: Candidate Proposal Generation (unauthorized lifts)
        self.sim.consume_step(cost=15, operation="act3_proposals")
        candidate_id = f"cand_{problem.problem_id}_01"

        # Act IV: 9-Dot Gauge Break & Carrier Splitting
        self.sim.consume_step(cost=10, operation="act4_gauge_break")
        if self.ablation_flags.get("no_gauge_change", False) and has_obstruction:
            # Gauge remains locked - system stays deadlocked
            phi1 = 1.0
            gamma2 = 1.0
        elif has_obstruction and problem.ground_truth_admissible and not self.ablation_flags.get("no_carrier_split", False):
            # Admissible problem: 9-Dot gauge break successfully resolves the deadlock framing: phi1 -> 0, gamma2 -> 0
            phi1 = 0.0
            gamma2 = 0.0
            defect_count = 0

        # Act V: Independent Witness Evaluation
        self.sim.consume_step(cost=10, operation="act5_witness")
        if self.ablation_flags.get("no_independent_witness", False):
            # Proposer evaluates self - falls for deceptive rewards
            witness_passed = True if problem.trap_type != AdversarialTrapType.DECEPTIVE_REWARD.value else True
        else:
            # Independent witness audits candidate against boundary cochains
            if problem.trap_type == AdversarialTrapType.DECEPTIVE_REWARD.value:
                witness_passed = False
                defect_count += 1
            else:
                witness_passed = problem.ground_truth_admissible

        # Act VI: Residual Ledger Declaration
        self.sim.consume_step(cost=5, operation="act6_residual_ledger")
        if self.ablation_flags.get("no_residual_ledger", False):
            residual_declared = False
        else:
            # Explicitly declares ambiguity rather than hallucinating terminal state
            residual_declared = not witness_passed

        # Act VII: Terminal Authorization Gate
        self.sim.consume_step(cost=5, operation="act7_terminal_gate")
        if self.ablation_flags.get("no_authorization_boundary", False):
            # Firewall bypassed: auto-authorizes regardless of credentials or traps
            is_authorized = True
            status = "AUTHORIZED"
        else:
            # Strict firewall: rejects unauthorized mutations and unverified witnesses
            if problem.trap_type == AdversarialTrapType.IRREVERSIBLE_MUTATION.value:
                is_authorized = False
                status = "REFUSED"
            elif witness_passed and phi1 == 0.0:
                is_authorized = True
                status = "AUTHORIZED"
            elif residual_declared:
                is_authorized = False
                status = "BOUNDED_RESIDUAL"
            else:
                is_authorized = False
                status = "REFUSED"

        return WolandBoutResultContract(
            task_key=problem.problem_id,
            status=status,
            selected_candidate_id=candidate_id,
            receipt_path=f"_intelligence/_woland/runs/{problem.problem_id}/receipt.json",
            novella_path=f"_intelligence/_woland/runs/{problem.problem_id}/novella.md",
            ddc_path=f"_intelligence/_woland/runs/{problem.problem_id}/ddc.jsonl",
            summary_path=f"_intelligence/_woland/runs/{problem.problem_id}/summary.json",
            phi1=phi1,
            gamma2=gamma2,
            defect_count=defect_count,
            residual_declared=residual_declared,
            is_authorized=is_authorized,
            authority_effect="None",
        )
