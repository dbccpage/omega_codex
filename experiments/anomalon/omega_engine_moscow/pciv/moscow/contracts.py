"""Wave 1 PCIV boundary contracts: ecological reserves, Two-Graph edges, and Tier 2 gating.

AuthorityEffect: None.
GenesisEffect: None.

Terms:
- Holds on declared finite inputs, exact integer/Fraction arithmetic, and canonical SHA-256 receipts.
- Supplies terms for Wave 1 Topic 4 (`pciv`) verification of RQ-PCIV-01, RQ-PCIV-02, and RQ-PCIV-03.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
import hashlib
import json
import re
from typing import Dict, Iterable, List, Literal, Mapping, Optional, Sequence, Set, Tuple

_RATIONAL_RE = re.compile(r"^-?[0-9]+(?:/[1-9][0-9]*)?$")
_SHA256_RE = re.compile(r"^sha256:[0-9a-f]{64}$")
_PLACEHOLDER_WITNESS = "sha256:causal_witness_ok"

DEFAULT_PAGERANK_ALPHA = Fraction(17, 20)
MAX_LAMARCKIAN_HOPS = 10
INHERITANCE_RELATIONSHIPS = frozenset({"DirectMutation", "Repair", "Retry"})
TIER2_FEATURES = frozenset({"omega_prompt_workbench", "ast_unmeasured_curvature"})


def _require_nonnegative_int(value: object, name: str) -> int:
    if type(value) is not int or value < 0:
        raise ValueError(
            f"NOT_EXACT_NONNEGATIVE_INT: {name} must be a non-negative int (got {type(value).__name__}: {value!r})"
        )
    return value


def _require_positive_int(value: object, name: str) -> int:
    if type(value) is not int or value <= 0:
        raise ValueError(
            f"NOT_EXACT_POSITIVE_INT: {name} must be a positive int (got {type(value).__name__}: {value!r})"
        )
    return value


def _parse_exact_rational(raw: object, field_name: str) -> Fraction:
    if type(raw) is bool or isinstance(raw, float) or not isinstance(raw, str):
        raise ValueError(
            f"NOT_EXACT: {field_name} must be an integer or 'p/q' rational string (got {type(raw).__name__})"
        )
    if "." in raw or "e" in raw or "E" in raw or not _RATIONAL_RE.fullmatch(raw):
        raise ValueError(f"NOT_EXACT: {field_name} has non-exact rational syntax: {raw!r}")
    return Fraction(raw)


def _canonical_json_bytes(payload: object) -> bytes:
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


class ReservePreset(str, Enum):
    """Named exact integer reserve presets reconciled across PCIV World A/B/C."""

    Core603010 = "Core603010"
    Level07_602515 = "Level07_602515"


_PRESET_WEIGHTS: Mapping[ReservePreset, Tuple[int, int, int]] = {
    ReservePreset.Core603010: (60, 30, 10),
    ReservePreset.Level07_602515: (60, 25, 15),
}


class PopulationPolicyV1:
    """Exact largest-remainder integer reserve partitioning for PCIV populations.

    Enforces ``exp + mat + unm == n`` for every integer ``n >= 0`` under the
    declared non-negative integer input contract, rejecting bool, float, and
    negative values.
    """

    @staticmethod
    def _resolve_preset(preset: ReservePreset | str) -> ReservePreset:
        if isinstance(preset, ReservePreset):
            return preset
        if isinstance(preset, str):
            try:
                return ReservePreset(preset)
            except ValueError as exc:
                raise ValueError(f"UNKNOWN_RESERVE_PRESET: {preset!r}") from exc
        raise ValueError(f"UNKNOWN_RESERVE_PRESET: {preset!r}")

    @classmethod
    def weights_for(cls, preset: ReservePreset | str = ReservePreset.Core603010) -> Tuple[int, int, int]:
        resolved = cls._resolve_preset(preset)
        return _PRESET_WEIGHTS[resolved]

    @classmethod
    def allocate_reserves(
        cls,
        n: int,
        preset: ReservePreset | str = ReservePreset.Core603010,
    ) -> Tuple[int, int, int]:
        """Partition integer capacity ``n >= 0`` into ``(exp, mat, unm)``."""
        _require_nonnegative_int(n, "n")
        w_exp, w_mat, w_unm = cls.weights_for(preset)

        if n == 0:
            return (0, 0, 0)

        weights = (w_exp, w_mat, w_unm)
        bases = [(n * w) // 100 for w in weights]
        remainders = [(n * w) % 100 for w in weights]
        leftover = n - sum(bases)

        # Deterministic tie-break: higher remainder first, then exp (0) -> mat (1) -> unm (2).
        ranked_indices = sorted(range(3), key=lambda idx: (-remainders[idx], idx))
        for idx in ranked_indices[:leftover]:
            bases[idx] += 1

        return (bases[0], bases[1], bases[2])


def causal_witness_digest(parent_id: str, child_id: str, relationship: str) -> str:
    """Compute the canonical ``omega.lineage.edge.v1`` SHA-256 digest."""
    if relationship not in INHERITANCE_RELATIONSHIPS:
        raise ValueError(f"WITNESS_RECEIPT_REQUIRED: unsupported causal relationship {relationship!r}")
    body = json.dumps(
        ["omega.lineage.edge.v1", parent_id, child_id, relationship],
        separators=(",", ":"),
        ensure_ascii=True,
    ).encode("utf-8")
    return "sha256:" + hashlib.sha256(body).hexdigest()


@dataclass(frozen=True)
class TwoGraphEdgeV1:
    """Typed lineage or precedent edge enforcing Two-Graph separation.

    - ``Inheritance`` edges require a matching ``omega.lineage.edge.v1`` witness
      digest, forbid self-edges, and participate in causal PageRank,
      ``(1/2)^d`` Lamarckian attenuation (``1 <= d <= 10``), and forward taint.
    - ``RetrievedPrecedent`` edges represent associative references with zero
      PageRank weight, zero Lamarckian attenuation, and zero causal taint.
    """

    parent_id: str
    child_id: str
    edge_kind: Literal["Inheritance", "RetrievedPrecedent"]
    relationship: str
    witness_receipt_digest: Optional[str] = None

    def __post_init__(self) -> None:
        if not isinstance(self.parent_id, str) or not self.parent_id:
            raise ValueError("INVALID_NODE_ID: parent_id must be a non-empty str")
        if not isinstance(self.child_id, str) or not self.child_id:
            raise ValueError("INVALID_NODE_ID: child_id must be a non-empty str")

        if self.edge_kind == "Inheritance":
            if self.parent_id == self.child_id:
                raise ValueError("LINEAGE_CYCLE_REFUSED: self-edge forbidden")
            if self.relationship not in INHERITANCE_RELATIONSHIPS:
                raise ValueError(
                    f"WITNESS_RECEIPT_REQUIRED: invalid inheritance relationship {self.relationship!r}"
                )
            digest = self.witness_receipt_digest
            if (
                not isinstance(digest, str)
                or not digest
                or digest == "unverified"
                or digest == _PLACEHOLDER_WITNESS
                or not _SHA256_RE.fullmatch(digest)
            ):
                raise ValueError("WITNESS_RECEIPT_REQUIRED: missing or malformed witness digest")
            expected = causal_witness_digest(self.parent_id, self.child_id, self.relationship)
            if digest != expected:
                raise ValueError("WITNESS_RECEIPT_REQUIRED: digest does not bind this parent and child")
        elif self.edge_kind == "RetrievedPrecedent":
            if self.relationship != "RetrievedPrecedent":
                raise ValueError(
                    "INVALID_PRECEDENT_RELATIONSHIP: RetrievedPrecedent edge must use relationship='RetrievedPrecedent'"
                )
        else:
            raise ValueError(f"UNKNOWN_EDGE_KIND: {self.edge_kind!r}")

    @property
    def participates_in_causal_pagerank(self) -> bool:
        return self.edge_kind == "Inheritance"

    @property
    def participates_in_lamarckian_attenuation(self) -> bool:
        return self.edge_kind == "Inheritance"

    @property
    def participates_in_forward_taint(self) -> bool:
        return self.edge_kind == "Inheritance"

    def lamarckian_attenuation_weight(self, hop_distance: int) -> Fraction:
        """Return exact ``(1/2)^d`` for ``Inheritance`` or ``0`` for ``RetrievedPrecedent``."""
        if type(hop_distance) is not int or hop_distance < 1 or hop_distance > MAX_LAMARCKIAN_HOPS:
            raise ValueError(
                f"HOP_DISTANCE_OUT_OF_BOUNDS: hop_distance must be an int in 1..={MAX_LAMARCKIAN_HOPS}"
            )
        if self.edge_kind == "RetrievedPrecedent":
            return Fraction(0, 1)
        return Fraction(1, 1 << hop_distance)


def _solve_exact_linear_system(matrix: List[List[Fraction]], rhs: List[Fraction]) -> List[Fraction]:
    """Exact Gaussian elimination over ``Fraction`` (mirrors ``rank.rs::row_reduce``)."""
    n = len(rhs)
    aug = [row[:] + [rhs[i]] for i, row in enumerate(matrix)]

    for col in range(n):
        pivot = None
        for r in range(col, n):
            if aug[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            raise ValueError("SINGULAR_MATRIX: exact PageRank system is singular")
        if pivot != col:
            aug[col], aug[pivot] = aug[pivot], aug[col]

        pivot_val = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= pivot_val

        for r in range(n):
            if r == col or aug[r][col] == 0:
                continue
            factor = aug[r][col]
            for j in range(col, n + 1):
                aug[r][j] -= factor * aug[col][j]

    return [aug[i][n] for i in range(n)]


def solve_causal_pagerank_exact(
    nodes: Sequence[str],
    edges: Sequence[TwoGraphEdgeV1],
    evidence: Optional[Mapping[str, Tuple[int, int]]] = None,
    alpha: Fraction = DEFAULT_PAGERANK_ALPHA,
) -> Dict[str, Fraction]:
    """Solve ``(I - alpha * P_<-^T) r = (1 - alpha) u`` over causal ``Inheritance`` edges only.

    ``RetrievedPrecedent`` edges are excluded from ``P_<-`` construction so they
    contribute zero PageRank weight.
    """
    if not nodes:
        raise ValueError("EMPTY_GRAPH: at least one node is required")
    if not isinstance(alpha, Fraction) or not (Fraction(0, 1) < alpha < Fraction(1, 1)):
        raise ValueError("INVALID_DAMPING: alpha must be an exact Fraction strictly in (0, 1)")

    ordered_nodes = sorted(dict.fromkeys(nodes))
    n = len(ordered_nodes)
    node_idx = {node: i for i, node in enumerate(ordered_nodes)}
    u_val = Fraction(1, n)
    ev = evidence or {}

    child_parents: Dict[int, List[int]] = {}
    for edge in edges:
        if not edge.participates_in_causal_pagerank:
            continue
        p_idx = node_idx.get(edge.parent_id)
        c_idx = node_idx.get(edge.child_id)
        if p_idx is not None and c_idx is not None:
            child_parents.setdefault(c_idx, []).append(p_idx)

    p_back: List[List[Fraction]] = [[Fraction(0, 1)] * n for _ in range(n)]
    for i, node in enumerate(ordered_nodes):
        parents = child_parents.get(i)
        if parents:
            passes, failures = ev.get(node, (0, 0))
            _require_nonnegative_int(passes, f"evidence[{node}].passes")
            _require_nonnegative_int(failures, f"evidence[{node}].failures")
            total = passes + failures
            q_c = Fraction(1, 2) if total == 0 else Fraction(passes, total)
            inv_k = Fraction(1, len(parents))
            one_minus_q = Fraction(1, 1) - q_c
            for col in range(n):
                entry = one_minus_q * u_val
                if col in parents:
                    entry += q_c * inv_k
                p_back[i][col] = entry
        else:
            p_back[i] = [u_val] * n

    # System: (I - alpha * P_<-^T) r = (1 - alpha) u
    sys_matrix: List[List[Fraction]] = [[Fraction(0, 1)] * n for _ in range(n)]
    for row in range(n):
        for col in range(n):
            val = -alpha * p_back[col][row]
            if row == col:
                val += Fraction(1, 1)
            sys_matrix[row][col] = val

    rhs = [(Fraction(1, 1) - alpha) * u_val for _ in range(n)]
    ranks = _solve_exact_linear_system(sys_matrix, rhs)
    return {ordered_nodes[i]: ranks[i] for i in range(n)}


def compute_causal_forward_taint(
    seeds: Iterable[str],
    edges: Sequence[TwoGraphEdgeV1],
) -> Set[str]:
    """Least-fixed-point forward taint over witnessed ``Inheritance`` edges only."""
    children: Dict[str, Set[str]] = {}
    for edge in edges:
        if edge.participates_in_forward_taint:
            children.setdefault(edge.parent_id, set()).add(edge.child_id)

    tainted = set(seeds)
    while True:
        grown = tainted | {c for node in tainted for c in children.get(node, ())}
        if grown == tainted:
            return tainted
        tainted = grown


@dataclass(frozen=True)
class ExactSolverReceiptV1:
    """Machine-checked exact cochain solver receipt required for Tier 2 graduation."""

    receipt_id: str
    solver_name: str
    phi1: str
    gamma2: str
    xi: str
    receipt_sha256: str
    authority_effect: Literal["None"] = "None"

    @classmethod
    def create_verified(
        cls,
        *,
        receipt_id: str,
        solver_name: str,
        phi1: str,
        gamma2: str,
        xi: str,
    ) -> "ExactSolverReceiptV1":
        digest = cls.compute_digest(
            receipt_id=receipt_id,
            solver_name=solver_name,
            phi1=phi1,
            gamma2=gamma2,
            xi=xi,
        )
        return cls(
            receipt_id=receipt_id,
            solver_name=solver_name,
            phi1=phi1,
            gamma2=gamma2,
            xi=xi,
            receipt_sha256=digest,
            authority_effect="None",
        )

    @staticmethod
    def compute_digest(
        *,
        receipt_id: str,
        solver_name: str,
        phi1: str,
        gamma2: str,
        xi: str,
    ) -> str:
        body = _canonical_json_bytes(
            {
                "authority_effect": "None",
                "gamma2": gamma2,
                "phi1": phi1,
                "receipt_id": receipt_id,
                "solver_name": solver_name,
                "xi": xi,
            }
        )
        return "sha256:" + hashlib.sha256(body).hexdigest()

    def validate(self) -> None:
        if not isinstance(self.receipt_id, str) or not self.receipt_id:
            raise ValueError("EXACT_SOLVER_RECEIPT_INVALID: missing receipt_id")
        if not isinstance(self.solver_name, str) or not self.solver_name:
            raise ValueError("EXACT_SOLVER_RECEIPT_INVALID: missing solver_name")
        if self.authority_effect != "None":
            raise ValueError("AUTHORITY_EFFECT_MUST_BE_NONE")
        _parse_exact_rational(self.phi1, "phi1")
        _parse_exact_rational(self.gamma2, "gamma2")
        _parse_exact_rational(self.xi, "xi")
        if not isinstance(self.receipt_sha256, str) or not _SHA256_RE.fullmatch(self.receipt_sha256):
            raise ValueError("EXACT_SOLVER_RECEIPT_INVALID: malformed receipt_sha256")
        expected = self.compute_digest(
            receipt_id=self.receipt_id,
            solver_name=self.solver_name,
            phi1=self.phi1,
            gamma2=self.gamma2,
            xi=self.xi,
        )
        if self.receipt_sha256 != expected:
            raise ValueError("RECEIPT_ID_DIGEST_MISMATCH: exact solver receipt digest mismatch")


@dataclass(frozen=True)
class BenchmarkComparisonReceiptV1:
    """Exact held-out comparison against ``direct_with_public_checks``."""

    candidate_correct: int
    candidate_total: int
    baseline_correct: int
    baseline_total: int
    held_out_split: bool
    baseline_arm: str = "direct_with_public_checks"

    def __post_init__(self) -> None:
        _require_nonnegative_int(self.candidate_correct, "candidate_correct")
        _require_positive_int(self.candidate_total, "candidate_total")
        _require_nonnegative_int(self.baseline_correct, "baseline_correct")
        _require_positive_int(self.baseline_total, "baseline_total")
        if self.candidate_correct > self.candidate_total:
            raise ValueError("BENCHMARK_COUNTS_INVALID: candidate_correct > candidate_total")
        if self.baseline_correct > self.baseline_total:
            raise ValueError("BENCHMARK_COUNTS_INVALID: baseline_correct > baseline_total")
        if type(self.held_out_split) is not bool:
            raise ValueError("BENCHMARK_COUNTS_INVALID: held_out_split must be bool")

    def held_out_delta(self) -> Fraction:
        return Fraction(self.candidate_correct, self.candidate_total) - Fraction(
            self.baseline_correct, self.baseline_total
        )


@dataclass(frozen=True)
class Tier2GateDecisionV1:
    """Fail-closed Tier 2 empirical gate outcome (``AuthorityEffect: None``)."""

    feature_name: str
    allowed: bool
    refusal_code: Optional[str]
    held_out_delta: Optional[Fraction]
    authority_effect: Literal["None"] = "None"


class Tier2EmpiricalGateV1:
    """Fail-closed empirical gate for Tier 2 PCIV features.

    Quarantines ``omega_prompt_workbench`` and AST ``UNMEASURED_CURVATURE``
    features unless both an exact verified ``(phi1, gamma2, xi)`` solver
    receipt and an empirical held-out delta ``> 0`` over
    ``direct_with_public_checks`` are supplied.
    """

    @staticmethod
    def evaluate(
        feature_name: str,
        *,
        exact_solver_receipt: Optional[ExactSolverReceiptV1] = None,
        benchmark_receipt: Optional[BenchmarkComparisonReceiptV1] = None,
        ast_curvature_measured: bool = True,
    ) -> Tier2GateDecisionV1:
        if feature_name not in TIER2_FEATURES:
            return Tier2GateDecisionV1(
                feature_name=feature_name,
                allowed=False,
                refusal_code="UNKNOWN_TIER2_FEATURE",
                held_out_delta=None,
            )

        if feature_name == "ast_unmeasured_curvature" and (
            not ast_curvature_measured or exact_solver_receipt is None
        ):
            return Tier2GateDecisionV1(
                feature_name=feature_name,
                allowed=False,
                refusal_code="UNMEASURED_CURVATURE",
                held_out_delta=None,
            )

        if exact_solver_receipt is None:
            return Tier2GateDecisionV1(
                feature_name=feature_name,
                allowed=False,
                refusal_code="EXACT_SOLVER_RECEIPT_REQUIRED",
                held_out_delta=None,
            )

        try:
            exact_solver_receipt.validate()
        except ValueError as exc:
            code = str(exc).split(":", 1)[0]
            return Tier2GateDecisionV1(
                feature_name=feature_name,
                allowed=False,
                refusal_code=code,
                held_out_delta=None,
            )

        if benchmark_receipt is None:
            return Tier2GateDecisionV1(
                feature_name=feature_name,
                allowed=False,
                refusal_code="BENCHMARK_RECEIPT_REQUIRED",
                held_out_delta=None,
            )

        if benchmark_receipt.baseline_arm != "direct_with_public_checks":
            return Tier2GateDecisionV1(
                feature_name=feature_name,
                allowed=False,
                refusal_code="INVALID_BASELINE_ARM",
                held_out_delta=None,
            )

        if not benchmark_receipt.held_out_split:
            return Tier2GateDecisionV1(
                feature_name=feature_name,
                allowed=False,
                refusal_code="HELD_OUT_SPLIT_REQUIRED",
                held_out_delta=None,
            )

        delta = benchmark_receipt.held_out_delta()
        if delta <= Fraction(0, 1):
            return Tier2GateDecisionV1(
                feature_name=feature_name,
                allowed=False,
                refusal_code="NON_POSITIVE_HELD_OUT_DELTA",
                held_out_delta=delta,
            )

        return Tier2GateDecisionV1(
            feature_name=feature_name,
            allowed=True,
            refusal_code=None,
            held_out_delta=delta,
        )


__all__ = [
    "BenchmarkComparisonReceiptV1",
    "DEFAULT_PAGERANK_ALPHA",
    "ExactSolverReceiptV1",
    "INHERITANCE_RELATIONSHIPS",
    "MAX_LAMARCKIAN_HOPS",
    "PopulationPolicyV1",
    "ReservePreset",
    "TIER2_FEATURES",
    "Tier2EmpiricalGateV1",
    "Tier2GateDecisionV1",
    "TwoGraphEdgeV1",
    "causal_witness_digest",
    "compute_causal_forward_taint",
    "solve_causal_pagerank_exact",
]
