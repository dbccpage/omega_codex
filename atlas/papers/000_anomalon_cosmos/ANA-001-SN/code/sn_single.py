"""Condensed single-file S(n) package.

Merged from:
sn_core.py, sn_realizations.py, sn_applications.py, sn_verification.py,
sn_codec.py, sn_audit.py, check_mirror_witnesses.py, and check_sn.py.

Scope retained from the supplied notes: local educational examples and
finite checks only. A passing grammar parse is not a decoder, an
evaluation, or an Aleph theorem. Passing grammar tests does not verify
semantic examples. AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import re
import sys
from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import product
from pathlib import Path
from typing import Any, Callable, Dict, FrozenSet, List, Sequence, Set, Tuple, Union

__all__ = [
    "S0Ground", "S1Supply", "S2Collapse", "S3Separation", "S4Orbit",
    "S5Continuation", "S6Descent",
    "Simplex1", "Simplicial1Skeleton", "irreflexive_cut",
    "bounded_forall", "bounded_exists", "Polygraph2", "AdjunctionCochain",
    "DaggerArrow", "debruijn_shift", "authority_filter", "RGBChannel",
    "FilteredIndObject", "DialectProjection", "DiscreteHodge",
    "HashimotoGraph", "AutopoieticAudit",
    "topological_relational_join", "SessionChannel",
    "DownstreamApplication", "ReggeMetric", "ReggeCurvature",
    "AlternationMonitor", "DDAEventRecord", "Kleene3Logic",
    "VerificationRGBFirewall",
    "SnCodecError", "Glyph", "GroundToken", "SuppliedToken",
    "RetainedPair", "DirectedCut", "SimplexCut", "RelationToken",
    "InnerBodyArrow", "InnerBodyPair", "InnerBodyGlyphs", "InnerBody",
    "SectionLift", "RetractionMap", "NonDescent", "SnNode",
    "serialize_sn", "deserialize_sn",
    "GLYPHS", "GAMMA38", "PROFILES", "SN", "Packet",
    "parse_sn", "render_sn", "parse_packet", "render_packet",
    "atom", "term", "encode_sn", "decode_sn", "wire_issue",
    "verify_wir", "minimum_tag_values", "load_yaml",
    "validate_contract", "audit_contracts", "check_fixtures",
    "audit_markdown", "digest", "audit_main",
    "run_mirror_checks",
    "SN_EBNF_PATH", "CASES_PATH", "load_grammar_class",
    "check_sn_conformance", "check_sn_main",
    "inspect_grammar", "inspect_grammar_main",
    "main",
]

# ---------------------------------------------------------------------------
# sn_core.py: S(0) through S(6) toy models
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class S0Ground:
    """Stage S(0): Ground state with empty carrier and verified inertia."""
    s_0: int = 0
    v_0: FrozenSet[str] = field(default_factory=frozenset)
    w_0_active: FrozenSet[str] = field(default_factory=frozenset)

    def verify_inertia(self) -> bool:
        return self.s_0 == 0 and len(self.v_0) == 0 and len(self.w_0_active) == 0


@dataclass(frozen=True)
class S1Supply:
    """Stage S(1): External supply operation and lone mark subsingleton collapse."""
    s_1: int = 1
    w_1_active: FrozenSet[str] = field(default_factory=lambda: frozenset({"obs_unconsumed_mark"}))

    @staticmethod
    def supply_mark(token: str) -> FrozenSet[str]:
        """Bare supply leaves this initially empty admitted carrier unchanged."""
        return frozenset()

    @staticmethod
    def admit_mark(token: str) -> FrozenSet[str]:
        """Explicitly admit one opaque token in this singleton example."""
        return frozenset({token})

    def verify_subsingleton(self, token: str) -> bool:
        return len(self.admit_mark(token)) == 1 and self.s_1 == 1


@dataclass(frozen=True)
class S2Collapse:
    """Stage S(2): Retention and S_2 permutation action on unseparated pair."""
    s_2: int = 1

    @staticmethod
    def permute_pair(pair: Tuple[str, str]) -> Tuple[str, str]:
        return (pair[1], pair[0])

    @staticmethod
    def verify_set_equivalence(a: str, b: str) -> bool:
        return {a, b} == {b, a}


@dataclass(frozen=True)
class S3Separation:
    """Stage S(3): Directed separation relation and cost-2 floor."""
    s_3: int = 1
    cost_floor: int = 2

    @staticmethod
    def directed_edge(u: str, v: str) -> Tuple[str, str]:
        return (u, v)

    @staticmethod
    def coboundary_delta(u: int, v: int) -> int:
        return v - u

    def verify_separation(self, u: str, v: str) -> bool:
        if u == v:
            return False
        edge = self.directed_edge(u, v)
        reversed_edge = self.directed_edge(v, u)
        return edge != reversed_edge and self.cost_floor == 2 and self.s_3 == 1


@dataclass(frozen=True)
class S4Orbit:
    """Stage S(4): Complete graph K_n orbit closure and terminal fixpoint."""
    s_4: int = 0

    @staticmethod
    def complete_edges(vertices: Sequence[str]) -> Set[Tuple[str, str]]:
        edges = set()
        if len(set(vertices)) != len(vertices):
            raise ValueError("Vertex labels must be distinct")
        n = len(vertices)
        for i in range(n):
            for j in range(i + 1, n):
                edges.add((vertices[i], vertices[j]))
        return edges

    def verify_orbit_closure(self, vertices: Sequence[str]) -> bool:
        n = len(vertices)
        expected_count = n * (n - 1) // 2
        edges = self.complete_edges(vertices)
        return len(edges) == expected_count and self.s_4 == 0


@dataclass(frozen=True)
class S5Continuation:
    """Stage S(5): External continuation across stages and OB-1 demand gap."""
    s_5: int = 1
    ob_1_active: bool = True

    @staticmethod
    def assert_endogenous_inertia(state: Set[str]) -> bool:
        new_state = set(state)
        return new_state == state

    def verify_continuation_demand(self) -> bool:
        return self.s_5 == 1 and self.ob_1_active is True


@dataclass(frozen=True)
class S6Descent:
    """Stage S(6): Section lift and retraction down-map with descent check."""
    s_6: int = 1
    delta_n: int = 1

    @staticmethod
    def section_lift(x: int) -> Tuple[int, int]:
        return (x, 0)

    @staticmethod
    def retraction_down(pair: Tuple[int, int]) -> int | None:
        """Recover exactly the image (x, 0); refuse a nonzero new coordinate."""
        return pair[0] if pair[1] == 0 else None

    def verify_retraction_identity(self, test_values: Sequence[int]) -> bool:
        return all(self.retraction_down(self.section_lift(x)) == x for x in test_values)

    def descent_status(self, pair: Tuple[int, int]) -> str:
        return "NON_DESCENT" if self.retraction_down(pair) is None else "DESCENT"


# ---------------------------------------------------------------------------
# sn_realizations.py: mathematical realizations for Track 010
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Simplex1:
    """Directed 1-simplex with algebraic boundary and orientation reversal."""

    u: str
    v: str

    def __post_init__(self) -> None:
        if self.u == self.v:
            raise ValueError("A nondegenerate 1-simplex needs distinct vertices")

    def boundary(self) -> Dict[str, int]:
        """Compute algebraic boundary d_1[u, v] = v - u."""
        return {self.v: 1, self.u: -1}

    def reverse(self) -> Simplex1:
        """Return simplex with reversed orientation."""
        return Simplex1(self.v, self.u)


@dataclass(frozen=True)
class Simplicial1Skeleton:
    """1-skeleton generation for complete simplicial graphs."""

    n: int

    def generate_edges(self) -> List[Tuple[int, int]]:
        """Generate ordered 1-skeleton edges for K_n."""
        return [(i, j) for i in range(self.n) for j in range(i + 1, self.n)]

    def verify_edge_count(self) -> bool:
        """Check edge count equals n*(n-1)//2 in this finite graph."""
        edges = self.generate_edges()
        expected = self.n * (self.n - 1) // 2
        return len(edges) == expected


def irreflexive_cut(a: str, b: str) -> bool:
    """Assert distinct elements for irreflexive boundary separation."""
    if a == b:
        raise ValueError("Irreflexive violation: points conflated!")
    return True


def bounded_forall(carrier: Set[Any], predicate: Callable[[Any], bool]) -> bool:
    """Evaluate Delta_0 bounded universal quantifier over a finite set."""
    return all(predicate(x) for x in carrier)


def bounded_exists(carrier: Set[Any], predicate: Callable[[Any], bool]) -> bool:
    """Evaluate Delta_0 bounded existential quantifier over a finite set."""
    return any(predicate(x) for x in carrier)


class Polygraph2:
    """2-polygraph string rewriting system with Newman confluence."""

    @staticmethod
    def reduce_step(term: str) -> str:
        """Apply single reduction step <> <> -> <>."""
        return term.replace("<><>", "<>")

    @classmethod
    def normal_form(cls, term: str) -> str:
        """Iterate reduction steps until reaching terminal normal form."""
        while "<><>" in term:
            term = cls.reduce_step(term)
        return term


class AdjunctionCochain:
    """Product section/retraction example; no categorical adjunction is supplied."""

    @staticmethod
    def f_lift(x: int) -> List[int]:
        """Lift scalar element into product space."""
        return [x, 0]

    @staticmethod
    def g_retract(pair: Sequence[int]) -> int:
        """Retract product element to base scalar."""
        return pair[0]

    @classmethod
    def verify_counit(cls, test_values: Sequence[int]) -> bool:
        """Check G(F(x)) == x (legacy name; this is not an adjunction counit)."""
        return all(cls.g_retract(cls.f_lift(val)) == val for val in test_values)


@dataclass(frozen=True)
class DaggerArrow:
    """Formal arrows with an involution; composition is not implemented."""

    src: str
    tgt: str
    label: str
    reversed: bool = False

    def dagger(self) -> DaggerArrow:
        """Return reversed arrow under dagger involution."""
        return DaggerArrow(self.tgt, self.src, self.label, not self.reversed)

    def verify_double_dagger(self) -> bool:
        """Check that applying dagger twice restores original source and target."""
        second = self.dagger().dagger()
        return second == self


def debruijn_shift(node: str, symbol: str) -> str:
    """Shift register transition operator on a de Bruijn sequence."""
    return node[1:] + symbol


def authority_filter(stage: str) -> str:
    """Map procedural pipeline stage to RGB authority quarantine color."""
    if stage == "proposal":
        return "RED"
    if stage == "verified_solver":
        return "BLUE"
    if stage == "human_signoff":
        return "GREEN"
    raise ValueError(f"Unknown stage {stage}")


class RGBChannel:
    """RGB Tripartite Authority Separation Firewall for candidate propositions."""

    def __init__(self) -> None:
        self.red: Set[str] = set()
        self.blue: Dict[str, bool] = {}
        self.green: Set[str] = set()

    def propose_red(self, prop_id: str, claim: str) -> None:
        """Register candidate proposal in uncertified Red channel."""
        self.red.add(prop_id)
        self.blue.pop(prop_id, None)
        self.green.discard(prop_id)

    def verify_blue(self, prop_id: str, verifier_fn: Callable[[], bool]) -> bool:
        """Record a strict Boolean check; verification grants no permission."""
        if prop_id not in self.red:
            raise ValueError("Proposition not in Red channel")
        self.green.discard(prop_id)
        self.blue.pop(prop_id, None)
        passed = verifier_fn()
        if type(passed) is not bool:
            raise TypeError("Verifier must return bool")
        self.blue[prop_id] = passed
        return passed

    def authorize_green(self, prop_id: str, policy_fn: Callable[[], bool]) -> bool:
        """Separate policy decision in this local example; no authentication claim."""
        self.green.discard(prop_id)
        if self.blue.get(prop_id) is not True:
            raise ValueError("A current passing check is required")
        allowed = policy_fn()
        if type(allowed) is not bool:
            raise TypeError("Policy must return bool")
        if allowed:
            self.green.add(prop_id)
        return allowed

    def is_promoted_to_genesis(self, prop_id: str) -> bool:
        """Check if proposition has authority over native Genesis (always False)."""
        return False


@dataclass(frozen=True)
class FilteredIndObject:
    """Filtered colimit sequence of finite compact carriers."""

    carriers: Sequence[Any]

    def verify_finite_filtration(self, max_cardinality: int = 100) -> bool:
        """Check compact finiteness and nested inclusions across the sequence."""
        for c in self.carriers:
            if not isinstance(c, set) or len(c) > max_cardinality:
                return False
        for i in range(len(self.carriers) - 1):
            if not self.carriers[i].issubset(self.carriers[i + 1]):
                return False
        return True


class DialectProjection:
    """Projection mapping internal house terms to classical mathematical concepts."""

    DIALECT_MAP: Dict[str, str] = {
        "Diff": "Declared distinction",
        "Carrier": "Finite Ground Set",
        "SectionLift": "Morphism Right-Inverse",
        "Retraction": "Idempotent Retraction Map",
    }

    @classmethod
    def get_projection(cls, term: str) -> str:
        """Retrieve classical counterpart for a house term."""
        return cls.DIALECT_MAP[term]

    @classmethod
    def verify_non_empty(cls) -> bool:
        """Check all declared projection mappings are non-empty strings."""
        return all(len(v) > 0 for v in cls.DIALECT_MAP.values())


class DiscreteHodge:
    """Discrete Hodge decomposition dimension balance checker."""

    @staticmethod
    def verify_dimension_sum(
        dim_exact: int, dim_coexact: int, dim_harmonic: int, dim_total: int
    ) -> bool:
        """Check nonnegative dimension arithmetic, not a Hodge decomposition."""
        values = (dim_exact, dim_coexact, dim_harmonic, dim_total)
        return all(type(v) is int and v >= 0 for v in values) and sum(values[:3]) == dim_total


@dataclass(frozen=True)
class HashimotoGraph:
    """Ihara-Hashimoto non-backtracking directed edge dimension calculator."""

    num_vertices: int
    num_undirected_edges: int

    @property
    def num_directed_edges(self) -> int:
        """Compute directed edge count 2 * |E|."""
        return 2 * self.num_undirected_edges


class AutopoieticAudit:
    """Read-only observation of metadata; no rule validation or signature."""

    @staticmethod
    def reflect_audit(engine_state: Dict[str, Any]) -> Dict[str, Any]:
        """Perform read-only audit and emit structured status receipt."""
        return {
            "status": "OBSERVED",
            "reported_rule_count": engine_state.get("rule_count", 0),
        }


# ---------------------------------------------------------------------------
# sn_applications.py
# ---------------------------------------------------------------------------

def topological_relational_join(
    table_a: Set[Tuple[str, str]],
    table_b: Set[Tuple[str, str]],
) -> Set[Tuple[str, str, str]]:
    """Join table_a (entity, department) and table_b (department, building)."""
    return {(name, dept, bldg) for (name, dept) in table_a for (d2, bldg) in table_b if dept == d2}


class SessionChannel:
    """Dual-channel linear session protocol with strict linear exhaustion."""

    def __init__(self) -> None:
        self.state: str = "INIT"

    def send(self, msg: str) -> None:
        if self.state != "INIT":
            raise ValueError(f"Linear violation: cannot send in state {self.state}")
        self.state = "SENT"

    def recv(self) -> str:
        if self.state != "SENT":
            raise ValueError(f"Linear violation: cannot recv in state {self.state}")
        self.state = "CLOSED"
        return "ACK"

    @property
    def is_closed(self) -> bool:
        return self.state == "CLOSED"


@dataclass
class DownstreamApplication:
    """Downstream application model enforcing Third Layer Law boundaries."""
    name: str
    domain: str
    layer: int = 3
    authority_effect: str = "None"
    genesis_effect: str = "None"

    def verify_fences(self) -> bool:
        return self.authority_effect == "None" and self.genesis_effect == "None" and self.layer == 3


class ReggeMetric:
    """Floating-point equilateral triangle Gram example, not interval certification."""

    @staticmethod
    def equilateral_gram_determinant(edge_squared_scale: float = 1.0) -> float:
        s = edge_squared_scale
        return (s * s) - ((s * 0.5) * (s * 0.5))

    @staticmethod
    def equilateral_gram_trace(edge_squared_scale: float = 1.0) -> float:
        return 2.0 * edge_squared_scale

    @classmethod
    def verify_positivity(cls, edge_squared_scale: float = 1.0) -> bool:
        det = cls.equilateral_gram_determinant(edge_squared_scale)
        trace = cls.equilateral_gram_trace(edge_squared_scale)
        return det > 0.0 and trace > 0.0


class ReggeCurvature:
    """Discrete Regge curvature and hinge deficit angle calculator."""

    @staticmethod
    def deficit_angle(dihedrals: Sequence[float]) -> float:
        """Calculate hinge deficit angle epsilon_h = 2*pi - sum(theta_i)."""
        return 2.0 * math.pi - sum(dihedrals)

    @classmethod
    def is_flat_hinge(cls, dihedrals: Sequence[float], tol: float = 1e-9) -> bool:
        deficit = cls.deficit_angle(dihedrals)
        return math.isclose(deficit, 0.0, abs_tol=tol)

    @classmethod
    def is_positive_curvature(cls, dihedrals: Sequence[float]) -> bool:
        return cls.deficit_angle(dihedrals) > 0.0


# ---------------------------------------------------------------------------
# sn_verification.py: Layer 4 verification machinery for Track 030
# ---------------------------------------------------------------------------

class AlternationMonitor:
    """Bounded Quantifier Alternation Monitor with terminal route classification."""

    CANONICAL_ROUTES: List[str] = [
        "ROUTE_REPAIR",
        "ROUTE_LIFT",
        "ROUTE_REFUSE",
        "ROUTE_HALT",
        "ROUTE_EXPAND",
        "ROUTE_COLLAPSE",
        "ROUTE_SEPARATE",
        "ROUTE_ORBIT",
        "ROUTE_CONTINUE",
        "ROUTE_DESCENT",
        "ROUTE_QUARANTINE",
    ]

    def __init__(self, max_depth: int = 12) -> None:
        self.max_depth = max_depth
        self.history: List[Tuple[str, int]] = []
        self.routes: List[str] = list(self.CANONICAL_ROUTES)

    def evaluate_step(self, depth: int, state: str, progress: int) -> str:
        """Evaluate an execution step against alternation depth and progress history."""
        if depth > self.max_depth:
            return "ROUTE_REFUSE"
        for prev_state, prev_progress in self.history:
            if prev_state == state and progress <= prev_progress:
                return "ROUTE_REPAIR"
        self.history.append((state, progress))
        return "ROUTE_CONTINUE"


@dataclass(frozen=True)
class DDAEventRecord:
    """Twelve-field example record; no output-budget field is supplied."""

    budget: int
    c_in: int
    s_in: int
    op: str
    cost: int
    c_out: int
    s_out: int
    d_in: int
    d_out: int
    obs_in: int
    obs_out: int
    delta: int

    def fuel_conserved(self) -> bool:
        """Check affordability and carrier delta, not a full fuel conservation law."""
        nonnegative = (self.budget, self.cost, self.c_in, self.c_out)
        return (
            all(type(value) is int and value >= 0 for value in nonnegative)
            and type(self.delta) is int
            and self.budget >= self.cost
            and self.c_out == self.c_in + self.delta
        )


class Kleene3Logic:
    """Kleene 3-valued truth logic for horizon and resource-bounded reasoning."""

    K_FALSE: int = 0
    K_TRUE: int = 1
    K_UNKNOWN: int = 2

    @classmethod
    def kleene_and(cls, a: int, b: int) -> int:
        if a == cls.K_FALSE or b == cls.K_FALSE:
            return cls.K_FALSE
        if a == cls.K_TRUE and b == cls.K_TRUE:
            return cls.K_TRUE
        return cls.K_UNKNOWN

    @classmethod
    def kleene_or(cls, a: int, b: int) -> int:
        if a == cls.K_TRUE or b == cls.K_TRUE:
            return cls.K_TRUE
        if a == cls.K_FALSE and b == cls.K_FALSE:
            return cls.K_FALSE
        return cls.K_UNKNOWN

    @classmethod
    def kleene_not(cls, a: int) -> int:
        if a == cls.K_TRUE:
            return cls.K_FALSE
        if a == cls.K_FALSE:
            return cls.K_TRUE
        return cls.K_UNKNOWN

    @classmethod
    def evaluate_fuel_status(cls, record: DDAEventRecord) -> int:
        """Route exhausted budget safely to Kleene Unknown token rather than false failure."""
        if not record.fuel_conserved():
            return cls.K_UNKNOWN
        return cls.K_TRUE


class VerificationRGBFirewall:
    """Layer 4 RGB Tripartite Authority Separation Firewall."""

    def __init__(self) -> None:
        self.red_proposals: Set[str] = set()
        self.blue_verifications: Dict[str, bool] = {}
        self.green_receipts: Set[str] = set()

    def submit_red(self, prop_id: str) -> None:
        """Submit candidate proposal into uncertified Red channel."""
        self.red_proposals.add(prop_id)
        self.blue_verifications.pop(prop_id, None)
        self.green_receipts.discard(prop_id)

    def execute_blue(self, prop_id: str, verifier_fn: Callable[[], bool]) -> bool:
        """Record a Boolean check independently of a permission decision."""
        if prop_id not in self.red_proposals:
            raise KeyError(f"Untracked proposition: {prop_id}")
        self.green_receipts.discard(prop_id)
        self.blue_verifications.pop(prop_id, None)
        verdict = verifier_fn()
        if type(verdict) is not bool:
            raise TypeError("Verifier must return bool")
        self.blue_verifications[prop_id] = verdict
        return verdict

    def authorize_green(self, prop_id: str, policy_fn: Callable[[], bool]) -> bool:
        """Separate local policy check; this is not credential verification."""
        self.green_receipts.discard(prop_id)
        if self.blue_verifications.get(prop_id) is not True:
            raise ValueError("A current passing check is required")
        allowed = policy_fn()
        if type(allowed) is not bool:
            raise TypeError("Policy must return bool")
        if allowed:
            self.green_receipts.add(prop_id)
        return allowed

    def promote_to_genesis(self, prop_id: str) -> None:
        """Block attempts by verification layer to mutate native Genesis core."""
        raise PermissionError(
            f"ERR_AUTHORITY_ESCALATION: Verification cannot mutate Genesis core for {prop_id}"
        )


# ---------------------------------------------------------------------------
# sn_codec.py: typed flat AST codec
# ---------------------------------------------------------------------------

class SnCodecError(ValueError):
    """Raised when wire deserialization or AST serialization fails."""


@dataclass(frozen=True)
class Glyph:
    char: str

    def __post_init__(self) -> None:
        if type(self.char) is not str or len(self.char) != 1:
            raise SnCodecError(f"Glyph must be single character, got {self.char!r}")
        if self.char not in "abcdefghijklmnopqrstuvwxyz0123456789":
            raise SnCodecError(f"Glyph must be lowercase ASCII or digit, got {self.char!r}")

    @property
    def is_digit(self) -> bool:
        return self.char.isdigit()

    @property
    def is_latin(self) -> bool:
        return self.char.isalpha()

    def to_wire(self) -> str:
        return self.char


@dataclass(frozen=True)
class GroundToken:
    """Stage S(0): Ground token '<>'."""

    def to_wire(self) -> str:
        return "<>"


@dataclass(frozen=True)
class SuppliedToken:
    """Stage S(1): Supplied lone mark '<glyph>'."""
    mark: Glyph

    def to_wire(self) -> str:
        return f"<{self.mark.to_wire()}>"


@dataclass(frozen=True)
class RetainedPair:
    """Stage S(2): Retained pair '<g1 g2>'."""
    first: Glyph
    second: Glyph

    def to_wire(self) -> str:
        return f"<{self.first.to_wire()}{self.second.to_wire()}>"


@dataclass(frozen=True)
class DirectedCut:
    """Stage S(3): Directed cut '<src->tgt>'."""
    src: Glyph
    tgt: Glyph

    def to_wire(self) -> str:
        return f"<{self.src.to_wire()}->{self.tgt.to_wire()}>"


@dataclass(frozen=True)
class SimplexCut:
    """Stage S(3): Simplex cut '[v0,v1]'."""
    v0: Glyph
    v1: Glyph

    def to_wire(self) -> str:
        return f"[{self.v0.to_wire()},{self.v1.to_wire()}]"


RelationToken = Union[RetainedPair, DirectedCut, SimplexCut]


@dataclass(frozen=True)
class InnerBodyArrow:
    src: Glyph
    tgt: Glyph

    def to_wire(self) -> str:
        return f"{self.src.to_wire()}->{self.tgt.to_wire()}"


@dataclass(frozen=True)
class InnerBodyPair:
    first: Glyph
    second: Glyph

    def to_wire(self) -> str:
        return f"{self.first.to_wire()},{self.second.to_wire()}"


@dataclass(frozen=True)
class InnerBodyGlyphs:
    glyphs: tuple[Glyph, ...]

    def to_wire(self) -> str:
        return "".join(g.to_wire() for g in self.glyphs)


InnerBody = Union[InnerBodyArrow, InnerBodyPair, InnerBodyGlyphs]


@dataclass(frozen=True)
class SectionLift:
    """Stage S(6): Section lift 'u_N<inner_body>'."""
    stage: int
    body: InnerBody

    def __post_init__(self) -> None:
        if type(self.stage) is not int or self.stage < 0:
            raise SnCodecError(f"Stage must be non-negative, got {self.stage}")

    def to_wire(self) -> str:
        return f"u_{self.stage}<{self.body.to_wire()}>"


@dataclass(frozen=True)
class RetractionMap:
    """Stage S(6): Retraction down-map 'r_N<inner_body>'."""
    stage: int
    body: InnerBody

    def __post_init__(self) -> None:
        if type(self.stage) is not int or self.stage < 0:
            raise SnCodecError(f"Stage must be non-negative, got {self.stage}")

    def to_wire(self) -> str:
        return f"r_{self.stage}<{self.body.to_wire()}>"


@dataclass(frozen=True)
class NonDescent:
    """Stage S(6): Typed refusal token 'NON_DESCENT'."""

    def to_wire(self) -> str:
        return "NON_DESCENT"


SnNode = Union[
    GroundToken, SuppliedToken, RetainedPair, DirectedCut, SimplexCut,
    SectionLift, RetractionMap, NonDescent,
]


def serialize_sn(node: SnNode) -> str:
    """Serialize an S(n) AST node to its exact Lean 4 wire encoding string."""
    if hasattr(node, "to_wire"):
        return node.to_wire()
    raise SnCodecError(f"Unsupported S(n) node type: {type(node)}")


_LIFT_RE = re.compile(r"^u_([0-9]+)<(.*)>$")
_RETRACT_RE = re.compile(r"^r_([0-9]+)<(.*)>$")
_ARROW_RE = re.compile(r"^([a-z0-9])->([a-z0-9])$")
_PAIR_RE = re.compile(r"^([a-z0-9]),([a-z0-9])$")
_SIMPLEX_RE = re.compile(r"^\[([a-z0-9]),([a-z0-9])\]$")
_DIRECTED_CUT_RE = re.compile(r"^<([a-z0-9])->([a-z0-9])>$")


def _parse_inner_body(text: str) -> InnerBody:
    m_arr = _ARROW_RE.fullmatch(text)
    if m_arr:
        return InnerBodyArrow(src=Glyph(m_arr.group(1)), tgt=Glyph(m_arr.group(2)))
    m_pr = _PAIR_RE.fullmatch(text)
    if m_pr:
        return InnerBodyPair(first=Glyph(m_pr.group(1)), second=Glyph(m_pr.group(2)))
    for ch in text:
        if ch not in "abcdefghijklmnopqrstuvwxyz0123456789":
            raise SnCodecError(f"Invalid glyph in inner body: {ch!r}")
    return InnerBodyGlyphs(glyphs=tuple(Glyph(ch) for ch in text))


def deserialize_sn(wire: str) -> SnNode:
    """Deserialize a wire string into its corresponding S(n) AST node."""
    if not isinstance(wire, str):
        raise SnCodecError(f"Expected str wire input, got {type(wire)}")
    if wire == "<>":
        return GroundToken()
    if wire == "NON_DESCENT":
        return NonDescent()
    m_sx = _SIMPLEX_RE.fullmatch(wire)
    if m_sx:
        return SimplexCut(v0=Glyph(m_sx.group(1)), v1=Glyph(m_sx.group(2)))
    m_dc = _DIRECTED_CUT_RE.fullmatch(wire)
    if m_dc:
        return DirectedCut(src=Glyph(m_dc.group(1)), tgt=Glyph(m_dc.group(2)))
    m_lift = _LIFT_RE.fullmatch(wire)
    if m_lift:
        stage = int(m_lift.group(1))
        body = _parse_inner_body(m_lift.group(2))
        return SectionLift(stage=stage, body=body)
    m_ret = _RETRACT_RE.fullmatch(wire)
    if m_ret:
        stage = int(m_ret.group(1))
        body = _parse_inner_body(m_ret.group(2))
        return RetractionMap(stage=stage, body=body)
    if wire.startswith("<") and wire.endswith(">"):
        inner = wire[1:-1]
        if len(inner) == 1:
            return SuppliedToken(mark=Glyph(inner))
        if len(inner) == 2:
            return RetainedPair(first=Glyph(inner[0]), second=Glyph(inner[1]))
        raise SnCodecError(f"Unsupported enclosed wire token length: {wire!r}")
    raise SnCodecError(f"Unrecognized S(n) wire token: {wire!r}")


# ---------------------------------------------------------------------------
# sn_audit.py: wire/packet codecs, finite checks, contracts, documents
# ---------------------------------------------------------------------------

GLYPHS = "abcdefghijklmnopqrstuvwxyz0123456789"
GAMMA38 = frozenset(GLYPHS + "<>")
PROFILES = ("sn-wire-v1", "sn-wire-v2", "mss-boundary-v1")


@dataclass(frozen=True)
class SN:
    kind: str
    args: tuple[Any, ...] = ()


@dataclass(frozen=True)
class Packet:
    kind: str
    value: str | tuple[Packet, ...] = ""


def parse_sn(text: str, profile: str, max_depth: int = 128) -> SN:
    if profile not in PROFILES[:2]:
        raise ValueError("Declare sn-wire-v1 or sn-wire-v2")
    if type(max_depth) is not int or max_depth < 0:
        raise ValueError("max_depth must be a nonnegative integer")

    def parse(s: str, depth: int) -> SN:
        if depth > max_depth:
            raise ValueError("Declared parse-depth budget exceeded")
        if s == "<>":
            return SN("ground")
        if s == "NON_DESCENT":
            return SN("non_descent")
        for kind, pattern in (
            ("mark", r"<([a-z0-9])>"),
            ("pair", r"<([a-z0-9])([a-z0-9])>"),
            ("cut", r"<([a-z0-9])->([a-z0-9])>"),
            ("simplex", r"\[([a-z0-9]),([a-z0-9])\]"),
        ):
            match = re.fullmatch(pattern, s)
            if match:
                return SN(kind, match.groups())
        if profile == "sn-wire-v1":
            match = re.fullmatch(
                r"([ur])_([0-9]+)<([a-z0-9]*|[a-z0-9]->[a-z0-9]|[a-z0-9],[a-z0-9])>", s
            )
            if match:
                operation, index, body = match.groups()
                return SN(operation, (index, SN("legacy_body", (body,))))
        else:
            match = re.fullmatch(r"([ur])_([0-9]+)<([\s\S]*)>", s)
            if match:
                operation, index, body = match.groups()
                return SN(operation, (index, parse(body, depth + 1)))
        raise ValueError(f"Outside {profile}: {s!r}")

    return parse(text, 0)


def render_sn(node: SN, profile: str) -> str:
    if profile not in PROFILES[:2]:
        raise ValueError("Declare sn-wire-v1 or sn-wire-v2")
    if node.kind == "ground":
        return "<>"
    if node.kind == "non_descent":
        return "NON_DESCENT"
    if node.kind == "mark":
        return "<" + node.args[0] + ">"
    if node.kind == "pair":
        return "<" + "".join(node.args) + ">"
    if node.kind == "cut":
        return "<" + node.args[0] + "->" + node.args[1] + ">"
    if node.kind == "simplex":
        return "[" + ",".join(node.args) + "]"
    if node.kind in {"u", "r"}:
        index, body = node.args
        if profile == "sn-wire-v1":
            if body.kind != "legacy_body":
                raise ValueError("v1 requires a legacy body")
            payload = body.args[0]
        else:
            payload = render_sn(body, profile)
        return node.kind + "_" + index + "<" + payload + ">"
    raise ValueError(f"Unsupported AST kind: {node.kind}")


def parse_packet(text: str, max_depth: int = 128) -> Packet:
    if type(max_depth) is not int or max_depth < 0:
        raise ValueError("max_depth must be a nonnegative integer")
    if not text or any(c not in GAMMA38 for c in text):
        raise ValueError("Outside the declared Gamma38 alphabet")

    def parse(position: int, depth: int) -> tuple[Packet, int]:
        if depth > max_depth:
            raise ValueError("Declared parse-depth budget exceeded")
        if position >= len(text) or text[position] != "<":
            raise ValueError(f"Expected '<' at {position}")
        position += 1
        if position >= len(text):
            raise ValueError("Unclosed packet")
        if text[position] == ">":
            return Packet("ground"), position + 1
        if text[position] == "<":
            children = []
            while position < len(text) and text[position] == "<":
                child, position = parse(position, depth + 1)
                children.append(child)
            if position >= len(text) or text[position] != ">":
                raise ValueError("Composite must contain packets only and close")
            return Packet("composite", tuple(children)), position + 1
        begin = position
        while position < len(text) and text[position] in GLYPHS:
            position += 1
        if position == begin or position >= len(text) or text[position] != ">":
            raise ValueError("Atom must contain one or more Sigma36 glyphs")
        return Packet("atom", text[begin:position]), position + 1

    result, end = parse(0, 0)
    if end != len(text):
        raise ValueError(f"Unconsumed bytes/characters at {end}")
    return result


def render_packet(packet: Packet) -> str:
    if packet.kind == "ground":
        return "<>"
    if packet.kind == "atom":
        return "<" + packet.value + ">"
    if packet.kind == "composite":
        return "<" + "".join(render_packet(p) for p in packet.value) + ">"
    raise ValueError("Unknown packet kind")


def atom(text: str) -> Packet:
    if not text or any(c not in GLYPHS for c in text):
        raise ValueError("Atom payload must be a nonempty Sigma36 word")
    return Packet("atom", text)


def term(head: str, *arguments: Packet) -> Packet:
    if not all(isinstance(p, Packet) for p in arguments):
        raise ValueError("Term arguments must be packets")
    return Packet("composite", (atom(head), *arguments))


def encode_sn(node: SN) -> Packet:
    """Tagged Gamma38 codec, separate from the mathematical u/r maps."""
    if node.kind == "ground":
        return Packet("ground")
    if node.kind == "non_descent":
        return atom("nondescent")
    if node.kind in {"mark", "pair", "cut", "simplex"}:
        return term(node.kind, *(atom(value) for value in node.args))
    if node.kind == "legacy_body":
        body = node.args[0]
        if "->" in body:
            return term("bodycut", *(atom(value) for value in body.split("->")))
        if "," in body:
            return term("bodypair", *(atom(value) for value in body.split(",")))
        return term("bodyword", atom(body) if body else Packet("ground"))
    if node.kind in {"u", "r"}:
        index, body = node.args
        return term(node.kind, atom(index), encode_sn(body))
    raise ValueError("Unsupported S(n) node")


def decode_sn(packet: Packet, profile: str, max_depth: int = 128) -> SN:
    def decode(p: Packet, depth: int) -> SN:
        if depth > max_depth:
            raise ValueError("Declared decode-depth budget exceeded")
        if p.kind == "ground":
            return SN("ground")
        if p.kind == "atom" and p.value == "nondescent":
            return SN("non_descent")
        if p.kind != "composite" or not p.value or p.value[0].kind != "atom":
            raise ValueError("Missing declared constructor tag")
        head = p.value[0].value
        arguments = p.value[1:]
        if head in {"mark", "pair", "cut", "simplex"}:
            count = 1 if head == "mark" else 2
            if len(arguments) != count or any(a.kind != "atom" for a in arguments):
                raise ValueError("Wrong constructor arity/type")
            return SN(head, tuple(a.value for a in arguments))
        if head == "bodyword" and len(arguments) == 1:
            value = arguments[0]
            if value.kind not in {"ground", "atom"}:
                raise ValueError("Invalid legacy word body")
            return SN("legacy_body", ("" if value.kind == "ground" else value.value,))
        if head in {"bodycut", "bodypair"} and len(arguments) == 2:
            if any(a.kind != "atom" for a in arguments):
                raise ValueError("Invalid legacy pair body")
            separator = "->" if head == "bodycut" else ","
            return SN("legacy_body", (separator.join(a.value for a in arguments),))
        if head in {"u", "r"} and len(arguments) == 2 and arguments[0].kind == "atom":
            return SN(head, (arguments[0].value, decode(arguments[1], depth + 1)))
        raise ValueError("Unknown tag or constructor arity")

    node = decode(packet, 0)
    if parse_sn(render_sn(node, profile), profile, max_depth) != node:
        raise ValueError("Decoded value is not in the selected S(n) profile")
    if encode_sn(node) != packet:
        raise ValueError("Noncanonical or undeclared codec shape")
    return node


def wire_issue(text: str, profile: str, max_depth: int = 128) -> str | None:
    if profile not in PROFILES:
        return f"Unknown explicit profile: {profile}"
    try:
        if profile == "mss-boundary-v1":
            parsed = parse_packet(text, max_depth)
            rendered = render_packet(parsed)
        else:
            parsed = parse_sn(text, profile, max_depth)
            rendered = render_sn(parsed, profile)
        if rendered != text:
            return "Exact spelling round trip failed"
    except ValueError as error:
        return str(error)
    return None


def verify_wir(
    carrier: tuple[str, ...], counts: dict[tuple[str, str], int], require_inhabited: bool = True
) -> dict[str, int]:
    if len(set(carrier)) != len(carrier):
        raise ValueError("Carrier identities must be unique")
    vertices = set(carrier)
    edges = []
    for (a, b), count in counts.items():
        if a not in vertices or b not in vertices:
            raise ValueError("Undeclared endpoint")
        if type(count) is not int or count < 0:
            raise ValueError("Multiplicity must be a nonnegative integer")
        if count > 0:
            if a == b:
                raise ValueError("Irreflexivity violated")
            edges.append((a, b))
    if require_inhabited and not edges:
        raise ValueError("No inhabited primitive distinction")
    return {
        "carrier_size": len(carrier),
        "primitive_endpoint_arity": 2,
        "asserted_pair_count": len(edges),
        "witness_occurrence_count": sum(counts.values()),
    }


def minimum_tag_values(
    vertices: tuple[str, ...], edges: tuple[tuple[str, str], ...], max_vertices: int = 6
) -> int:
    if len(set(vertices)) != len(vertices):
        raise ValueError("Repeated vertex identity")
    if len(vertices) > max_vertices:
        raise ValueError("Declared finite search budget exceeded")
    index = {v: i for i, v in enumerate(vertices)}
    indexed = []
    for a, b in edges:
        if a not in index or b not in index or a == b:
            raise ValueError("Edges must have declared distinct endpoints")
        indexed.append((index[a], index[b]))
    if not vertices:
        return 0
    for k in range(1, len(vertices) + 1):
        for tags in itertools.product(range(k), repeat=len(vertices)):
            if all(tags[a] != tags[b] for a, b in indexed):
                return k
    raise AssertionError("Unique labels always color a finite loop-free graph")


def load_yaml(path: Path) -> Any:
    try:
        import yaml
    except ImportError as error:
        raise ValueError("Install PyYAML for the YAML contract command") from error

    class UniqueLoader(yaml.SafeLoader):
        pass

    def mapping(loader: Any, node: Any, deep: bool = False) -> dict:
        result = {}
        for key_node, value_node in node.value:
            key = loader.construct_object(key_node, deep=deep)
            if key in result:
                raise ValueError(f"Duplicate YAML key: {key}")
            result[key] = loader.construct_object(value_node, deep=deep)
        return result

    UniqueLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, mapping)
    return yaml.load(path.read_text(encoding="utf-8"), Loader=UniqueLoader)


def validate_contract(contract: dict, schema: dict) -> list[str]:
    """Interpret the supplied custom meta-schema; this is not JSON Schema."""
    issues = []
    if not isinstance(contract, dict):
        return ["Contract must be a mapping"]

    def matches(value: Any, definition: Any) -> bool:
        if isinstance(definition, dict) and "enum" in definition:
            return any(type(value) is type(item) and value == item for item in definition["enum"])
        checks = {
            "string": lambda v: type(v) is str,
            "string_or_null": lambda v: v is None or type(v) is str,
            "boolean": lambda v: type(v) is bool,
            "list": lambda v: type(v) is list,
            "object": lambda v: type(v) is dict,
        }
        if definition not in checks:
            raise ValueError(f"Unsupported meta-schema type: {definition!r}")
        return checks[definition](value)

    for key in schema["required_top_level_sections"]:
        if key not in contract:
            issues.append(f"Missing {key}")
    if "contract_kind" in contract and not matches(
        contract["contract_kind"], schema["contract_kinds"]
    ):
        issues.append("Invalid contract_kind")
    for section, definition in schema["section_definitions"].items():
        if section not in contract:
            continue
        obj = contract[section]
        if "type" in definition:
            if not matches(obj, definition["type"]):
                issues.append(f"Invalid type at {section}")
            continue
        if not isinstance(obj, dict):
            issues.append(f"{section} must be a mapping")
            continue
        for key in definition.get("required_fields", []):
            if key not in obj:
                issues.append(f"Missing {section}.{key}")
        for key, kind in definition.get("field_types", {}).items():
            if key in obj and not matches(obj[key], kind):
                issues.append(f"Invalid type/value at {section}.{key}")
    routes = contract.get("terminal_routes")
    mapping = contract.get("terminal_route_map")
    if type(routes) is list and type(mapping) is dict:
        if not all(type(route) is str for route in routes):
            issues.append("Local terminal routes must be strings")
        elif len(set(routes)) != len(routes):
            issues.append("Duplicate local terminal route")
        elif set(mapping) != set(routes):
            issues.append("terminal_route_map domain differs from terminal_routes")
        if any(value not in schema["canonical_terminals"]["enum"] for value in mapping.values()):
            issues.append("Unknown canonical terminal")
    return sorted(issues)


def _resolve_local_dir(name: str) -> Path:
    """Resolve a sibling asset directory under ANA-001-SN or its education/ subtree."""
    parent = Path(__file__).resolve().parents[1]
    if name == "grammar":
        moved = parent.parent / "ANA-051-PFP-SYMGAME" / "grammar" / "ANA-001-SN"
        if moved.is_dir():
            return moved
    direct = parent / name
    if direct.is_dir():
        return direct
    return parent / "education" / name


def audit_contracts(contracts_dir: Path | None = None) -> list[str]:
    """Audit all normal form contracts in 002_s_n/normal_forms using validate_contract."""
    if contracts_dir is None:
        contracts_dir = _resolve_local_dir("normal_forms")
    schema_path = contracts_dir / "normal_form_contract_schema.yaml"
    if not schema_path.is_file():
        return [f"Schema not found: {schema_path}"]
    schema = load_yaml(schema_path)
    findings = []
    for p in sorted(contracts_dir.glob("nf.*.yaml")):
        contract = load_yaml(p)
        issues = validate_contract(contract, schema)
        for issue in issues:
            findings.append(f"{p.name}: {issue}")
    return findings


def check_fixtures(cases: list[dict], profile: str) -> list[str]:
    starts = {
        "sn_presentation": None,
        "ground_token": "ground",
        "supplied_token": "mark",
        "retained_pair": "pair",
        "directed_cut": "cut",
        "simplex_cut": "simplex",
        "relation_token": {"pair", "cut", "simplex"},
        "section_lift": "u",
        "retraction_map": "r",
        "non_descent": "non_descent",
    }
    failures = []
    ids = set()
    for case in cases:
        if case["id"] in ids:
            raise ValueError("Duplicate fixture id")
        ids.add(case["id"])
        if type(case["accept"]) is not bool:
            raise ValueError("Fixture acceptance must be boolean")
        text, start = case["text"], case["start"]
        if start == "glyph":
            actual = len(text) == 1 and text in GLYPHS
        elif start == "digits":
            actual = re.fullmatch(r"[0-9]+", text) is not None
        else:
            if start not in starts:
                raise ValueError(f"Unsupported fixture start {start}")
            try:
                node = parse_sn(text, profile)
                kind = starts[start]
                actual = (
                    kind is None or node.kind == kind or (type(kind) is set and node.kind in kind)
                )
            except ValueError:
                actual = False
        if actual != case["accept"]:
            failures.append(case["id"])
    return failures


def audit_markdown(path: Path) -> list[dict]:
    """Only explicitly tagged fences are parsed; text/ASCII/metasyntax is ignored."""
    findings = []
    lines = path.read_text(encoding="utf-8").splitlines()
    opening = re.compile(r"^( {0,3})(`{3,})([^`]*)$")
    position = 0
    while position < len(lines):
        match = opening.fullmatch(lines[position])
        if not match:
            position += 1
            continue
        begin = position
        margin, width, profile = len(match.group(1)), len(match.group(2)), match.group(3)
        closing = re.compile(r"^ {0,3}`{" + str(width) + r",}[ \t]*$")
        position += 1
        body = []
        while position < len(lines) and not closing.fullmatch(lines[position]):
            line = lines[position]
            removed = min(margin, len(line) - len(line.lstrip(" ")))
            body.append(line[removed:])
            position += 1
        closed = position < len(lines)
        position += 1
        if profile not in PROFILES:
            continue
        issue = wire_issue("\n".join(body), profile) if closed else "Unclosed tagged code fence"
        findings.append(
            {"line": begin + 2, "profile": profile, "syntax_accept": issue is None, "issue": issue}
        )
    return findings


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit_main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Read-only S(n) documentation checks. "
        "Public profiles are explicit; formation, finite relation checks, "
        "and schema checks emit separate evidence."
    )
    commands = parser.add_subparsers(dest="command", required=True)
    wire = commands.add_parser("wire")
    wire.add_argument("--profile", choices=PROFILES, required=True)
    wire.add_argument("text")
    fixtures = commands.add_parser("fixtures")
    fixtures.add_argument("--profile", choices=PROFILES[:2], required=True)
    fixtures.add_argument("path", type=Path)
    contracts = commands.add_parser("contracts")
    contracts.add_argument("--schema", type=Path, required=True)
    contracts.add_argument("paths", type=Path, nargs="+")
    documents = commands.add_parser("documents")
    documents.add_argument("paths", type=Path, nargs="+")
    args = parser.parse_args(argv)
    if args.command == "wire":
        issue = wire_issue(args.text, args.profile)
        result = {"profile": args.profile, "syntax_accept": issue is None, "issue": issue}
        failed = issue is not None
    elif args.command == "fixtures":
        cases = json.loads(args.path.read_text(encoding="utf-8"))
        failures = check_fixtures(cases, args.profile)
        result = {"profile": args.profile, "cases": len(cases), "failures": failures}
        failed = bool(failures)
    elif args.command == "contracts":
        schema = load_yaml(args.schema)
        result = {
            str(path): {
                "sha256": digest(path),
                "issues": validate_contract(load_yaml(path), schema),
            }
            for path in args.paths
        }
        failed = any(item["issues"] for item in result.values())
    else:
        result = {
            str(path): {"sha256": digest(path), "wire_fences": audit_markdown(path)}
            for path in args.paths
        }
        failed = any(
            not item["syntax_accept"]
            for document in result.values()
            for item in document["wire_fences"]
        )
    print(json.dumps(result, sort_keys=True, ensure_ascii=False, allow_nan=False, indent=2))
    return int(failed)


# ---------------------------------------------------------------------------
# check_mirror_witnesses.py: Mirror / witness-transport finite checks
# ---------------------------------------------------------------------------

UNITS = (1, 5, 7, 11)
SWAP = (1, 0, 3, 2)
REPORTS = (1, 1, 3, 3)


def descends(values):
    return all(
        REPORTS[i] != REPORTS[j] or values[i] == values[j]
        for i in range(4)
        for j in range(4)
    )


def has_uniform_law(values, coefficient):
    return all(values[SWAP[i]] == coefficient * values[i] for i in range(4))


def is_character(values):
    return values[0] == 1 and all(
        values[UNITS.index(x * y % 12)] == values[i] * values[j]
        for i, x in enumerate(UNITS)
        for j, y in enumerate(UNITS)
    )


def check_sign_tables():
    tables = list(product((1, -1), repeat=4))
    local_agreement = [values for values in tables if values[0] == values[1]]
    assert len(local_agreement) == 8
    assert sum(descends(values) for values in local_agreement) == 4
    for values in tables:
        for coefficient in (1, -1):
            if has_uniform_law(values, coefficient):
                assert (values[0] == values[1]) == (values[2] == values[3])
                assert descends(values) == (coefficient == 1)
    characters = [values for values in tables if is_character(values)]
    assert characters == [
        (1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1),
    ]
    assert all(descends(values) == (values[1] == 1) for values in characters)
    hybrid = (1, 1, 1, -1)
    assert hybrid[0] == hybrid[1]
    assert not any(has_uniform_law(hybrid, c) for c in (1, -1))


def check_implication_directions():
    verdicts = list(product((False, True), repeat=2))
    forward = [(p, q) for p, q in verdicts if not p or q]
    reverse = [(p, q) for p, q in verdicts if not q or p]
    assert (False, False) in forward and (False, True) in forward
    assert (True, True) in reverse and (True, False) in reverse
    assert all(q for p, q in forward if p)
    assert all(not q for p, q in reverse if not p)


def check_reflection_and_observations():
    seeds = (Fraction(1, 4), Fraction(3, 4))
    mean = sum(seeds) / 2
    variance = sum((value - mean) ** 2 for value in seeds) / 2
    assert variance == Fraction(1, 16)
    assert all((value + (1 - value)) / 2 == Fraction(1, 2) for value in seeds)
    assert len({(person, side) for person in (0, 1) for side in (0, 1)}) == 4


def check_unimodular_shear():
    for shear in (0, 1, 2, 10, 10**6):
        basis = ((1, shear), (0, 1))
        inverse = ((1, -shear), (0, 1))
        identity = tuple(
            tuple(sum(basis[i][k] * inverse[k][j] for k in range(2)) for j in range(2))
            for i in range(2)
        )
        assert identity == ((1, 0), (0, 1))
        second_norm_squared = shear * shear + 1
        gram_determinant = second_norm_squared - shear * shear
        assert gram_determinant == 1
        if shear >= 2:
            assert second_norm_squared > 2


def run_mirror_checks() -> None:
    check_sign_tables()
    check_implication_directions()
    check_reflection_and_observations()
    check_unimodular_shear()
    print("16 sign tables, 4 characters, implication directions, reflection and unimodular-basis checks passed.")


# ---------------------------------------------------------------------------
# check_sn.py: sn.ebnf conformance (Grammar imported lazily)
# ---------------------------------------------------------------------------

_GRAMMAR_REL = Path(
    "atlas/papers/000_anomalon_cosmos/ANA-003-GEN/code/grammar"
)
SN_EBNF_PATH = _resolve_local_dir("grammar") / "sn.ebnf"
CASES_PATH = _resolve_local_dir("grammar") / "sn_conformance_cases.json"


def _find_repo_root(start: Path) -> Path:
    for candidate in start.parents:
        if (candidate / _GRAMMAR_REL).is_dir():
            return candidate
    raise FileNotFoundError(
        f"Could not locate {_GRAMMAR_REL} above {start}"
    )


def load_grammar_class(grammar_dir: Path | None = None):
    """Load and return Grammar from ANA-003-GEN check_grammars.py."""
    if grammar_dir is None:
        grammar_dir = _find_repo_root(Path(__file__).resolve().parent) / _GRAMMAR_REL
    grammar_dir_str = str(grammar_dir)
    if grammar_dir_str not in sys.path:
        sys.path.insert(0, grammar_dir_str)
    from check_grammars import Grammar
    return Grammar


def check_sn_conformance(ebnf_path: Path, cases_path: Path, grammar_dir: Path) -> int:
    """Verify sn.ebnf and its declared public starts against test cases."""
    Grammar = load_grammar_class(grammar_dir)

    ebnf_source = ebnf_path.read_text(encoding="utf-8")
    grammar = Grammar(ebnf_source)
    cases = json.loads(cases_path.read_text(encoding="utf-8"))

    failures = []
    for c in cases:
        case_id = c["id"]
        start = c["start"]
        text = c["text"]
        expected = c["accept"]
        actual = grammar.accepts(start, text)
        if actual != expected:
            failures.append((case_id, start, text, expected, actual))

    if failures:
        print(f"FAILED: {len(failures)} cases failed:")
        for fid, start, text, exp, act in failures:
            print(f"  [{fid}] start={start} text={text!r} expected={exp} got={act}")
        return 1

    starts_covered = {c["start"] for c in cases}
    print(
        f"PASS: {len(cases)} cases accepted/refused across {len(starts_covered)} starts in sn.ebnf"
    )
    print(f"Grammar source: {ebnf_path}")
    print("AuthorityEffect: None.")
    return 0


def check_sn_main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify sn.ebnf and its declared public starts against test cases. "
        "A passing parse is not a decoder, an evaluation, or an Aleph theorem."
    )
    parser.add_argument("--ebnf", type=Path, default=None)
    parser.add_argument("--cases", type=Path, default=None)
    parser.add_argument("--grammar-dir", type=Path, default=None)
    args = parser.parse_args(argv)

    here = Path(__file__).resolve().parent
    try:
        grammar_dir = args.grammar_dir or (_find_repo_root(here) / _GRAMMAR_REL)
    except FileNotFoundError:
        grammar_dir = args.grammar_dir or (here.parent / "grammar")

    ebnf_path = args.ebnf or (
        here.parent.parent / "ANA-051-PFP-SYMGAME" / "grammar" / "ANA-001-SN" / "sn.ebnf"
    )
    if not ebnf_path.is_file() and (grammar_dir / "sn.ebnf").is_file():
        ebnf_path = grammar_dir / "sn.ebnf"
    cases_path = args.cases or (
        here.parent.parent
        / "ANA-051-PFP-SYMGAME"
        / "grammar"
        / "ANA-001-SN"
        / "sn_conformance_cases.json"
    )
    if not cases_path.is_file() and (grammar_dir / "sn_conformance_cases.json").is_file():
        cases_path = grammar_dir / "sn_conformance_cases.json"

    return check_sn_conformance(ebnf_path, cases_path, grammar_dir)


# ---------------------------------------------------------------------------
# Grammar inspection: EBNF index, cross-oracle matrix, and probes
# ---------------------------------------------------------------------------

_CODEC_START_TYPES = {
    "sn_presentation": (
        GroundToken, SuppliedToken, RetainedPair, DirectedCut, SimplexCut,
        SectionLift, RetractionMap, NonDescent,
    ),
    "ground_token": (GroundToken,),
    "supplied_token": (SuppliedToken,),
    "retained_pair": (RetainedPair,),
    "directed_cut": (DirectedCut,),
    "simplex_cut": (SimplexCut,),
    "relation_token": (RetainedPair, DirectedCut, SimplexCut),
    "section_lift": (SectionLift,),
    "retraction_map": (RetractionMap,),
    "non_descent": (NonDescent,),
    "glyph": None,
    "digits": None,
}


def _audit_actual(start: str, text: str, profile: str) -> bool:
    probe_case = {"id": "_inspect", "start": start, "text": text, "accept": True}
    return not check_fixtures([probe_case], profile)


def _codec_actual(start: str, text: str):
    if start not in _CODEC_START_TYPES:
        return None
    expected_types = _CODEC_START_TYPES[start]
    if expected_types is None:
        return None
    try:
        node = deserialize_sn(text)
    except SnCodecError:
        return False
    return isinstance(node, expected_types)


def _inspection_flags(text: str) -> list[str]:
    flags: list[str] = []
    if any(ch.isspace() for ch in text):
        flags.append("whitespace")
    if any(ord(ch) > 127 for ch in text):
        flags.append("non_ascii")
    if re.search(r"(?:^|[^0-9])[ur]_0\d", text):
        flags.append("leading_zero_stage")
    if re.fullmatch(r"[ur]_\d+<>", text):
        flags.append("empty_inner_body")
    if "<<" in text or re.search(r"<[ur]_\d+<", text):
        flags.append("nested_presentation")
    for match in re.finditer(r"([a-z0-9])->([a-z0-9])", text):
        if match.group(1) == match.group(2):
            flags.append("reflexive_directed_cut")
            break
    for match in re.finditer(r"\[([a-z0-9]),([a-z0-9])\]", text):
        if match.group(1) == match.group(2):
            flags.append("reflexive_simplex_cut")
            break
    if re.search(r"<([a-z0-9])\1>", text):
        flags.append("repeated_glyph_pair")
    return flags


def _parse_ebnf_index(source: str) -> tuple[dict[str, dict[str, list[str]]], list[str]]:
    cleaned = re.sub(r"\(\*.*?\*\)", "", source, flags=re.S)
    productions: dict[str, dict[str, list[str]]] = {}
    duplicates: list[str] = []
    for chunk in cleaned.split(";"):
        if "=" not in chunk:
            continue
        lhs, rhs = chunk.split("=", 1)
        name = lhs.strip()
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
            continue
        if name in productions:
            duplicates.append(name)
        terminals = re.findall(r'"([^"]*)"', rhs)
        rhs_unquoted = re.sub(r'"[^"]*"', '""', rhs)
        references = sorted(set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", rhs_unquoted)))
        productions[name] = {
            "references": references,
            "terminals": sorted(set(terminals)),
        }
    return productions, duplicates


def _reachable_rules(
    productions: dict[str, dict[str, list[str]]], root: str = "sn_presentation"
) -> set[str]:
    seen: set[str] = set()
    stack = [root] if root in productions else []
    while stack:
        name = stack.pop()
        if name in seen:
            continue
        seen.add(name)
        for ref in productions.get(name, {}).get("references", []):
            if ref in productions and ref not in seen:
                stack.append(ref)
    return seen


def _evaluate_wire(grammar, start: str, text: str) -> dict[str, Any]:
    return {
        "start": start,
        "text": text,
        "flags": _inspection_flags(text),
        "ebnf": bool(grammar.accepts(start, text)),
        "audit_sn_wire_v1": _audit_actual(start, text, "sn-wire-v1"),
        "audit_sn_wire_v2": _audit_actual(start, text, "sn-wire-v2"),
        "codec": _codec_actual(start, text),
        "semantic_status": "syntax_only_not_admitted",
    }


def _evaluate_case(grammar, case: dict) -> dict[str, Any]:
    if not isinstance(case, dict) or not {"id", "start", "text", "accept"}.issubset(case):
        raise ValueError(f"Conformance case is missing required fields: {case!r}")
    if type(case["accept"]) is not bool:
        raise ValueError(f"Conformance case accept must be bool: {case!r}")
    row = _evaluate_wire(grammar, case["start"], case["text"])
    return {
        "id": case["id"],
        "expected": case["accept"],
        "ebnf_matches_expected": row["ebnf"] == case["accept"],
        **row,
    }


def _grammar_probes() -> list[dict[str, Any]]:
    return [
        {"name": "leading_zero_stage", "start": "sn_presentation", "text": "u_006<a>", "expected_ebnf": True, "note": "Digits admit leading zeroes; codec normalizes the stage numeral."},
        {"name": "nested_ground_lift", "start": "sn_presentation", "text": "u_0<<>>", "expected_ebnf": False, "note": "Flat EBNF rejects nested presentations; audit v2 accepts."},
        {"name": "nested_retraction_of_lift", "start": "sn_presentation", "text": "r_6<u_6<<ab>>>", "expected_ebnf": False, "note": "Flat EBNF rejects nesting; audit v2 accepts."},
        {"name": "reflexive_directed_cut", "start": "sn_presentation", "text": "<a->a>", "expected_ebnf": True, "note": "Syntax accepts; irreflexive semantics would refuse as a WIR cut."},
        {"name": "reflexive_simplex_cut", "start": "sn_presentation", "text": "[a,a]", "expected_ebnf": True, "note": "Syntax accepts; distinct-endpoint semantics are separate."},
        {"name": "repeated_glyph_pair", "start": "sn_presentation", "text": "<aa>", "expected_ebnf": True, "note": "Syntax accepts repeated glyphs."},
        {"name": "whitespace_inside_token", "start": "supplied_token", "text": "< a>", "expected_ebnf": False, "note": "Exact flat grammar has no whitespace terminal."},
        {"name": "trailing_space", "start": "ground_token", "text": "<> ", "expected_ebnf": False, "note": "Detects trimming behavior in the EBNF engine."},
        {"name": "non_ascii_glyph", "start": "supplied_token", "text": "<é>", "expected_ebnf": False, "note": "Glyph is lowercase ASCII letters or ASCII digits only."},
        {"name": "non_ascii_digit", "start": "supplied_token", "text": "<١>", "expected_ebnf": False, "note": "Non-ASCII digits are outside Sigma36."},
        {"name": "long_inner_glyphs", "start": "section_lift", "text": "u_1<abcdef>", "expected_ebnf": True, "note": "Zero-or-more glyphs permits arbitrary finite length."},
        {"name": "extra_close", "start": "section_lift", "text": "u_1<a>>", "expected_ebnf": False, "note": "Exact enclosure."},
        {"name": "unclosed_lift", "start": "section_lift", "text": "u_1<a", "expected_ebnf": False, "note": "Exact enclosure."},
        {"name": "huge_stage", "start": "section_lift", "text": "u_999999999999999999999<a>", "expected_ebnf": True, "note": "Grammar places no bound on digits."},
        {"name": "newline_inside_lift", "start": "section_lift", "text": "u_1<a\n>", "expected_ebnf": False, "note": "No whitespace or newline terminal in flat grammar."},
    ]


def _evaluate_probe(grammar, probe: dict) -> dict[str, Any]:
    row = _evaluate_wire(grammar, probe["start"], probe["text"])
    return {
        "name": probe["name"],
        "note": probe["note"],
        "expected_ebnf": bool(probe["expected_ebnf"]),
        "ebnf_matches_expected": row["ebnf"] == bool(probe["expected_ebnf"]),
        **row,
    }


def _summarize_inspection(rows: list[dict], probes: list[dict]) -> dict[str, Any]:
    def disagreements(items: list[dict], key_name: str) -> list:
        return [
            item.get("id", item.get("name"))
            for item in items
            if item.get(key_name) is not None and item[key_name] != item["ebnf"]
        ]

    return {
        "cases_total": len(rows),
        "cases_by_start": dict(sorted(Counter(r["start"] for r in rows).items())),
        "expected_accept": sum(1 for r in rows if r["expected"]),
        "expected_refuse": sum(1 for r in rows if not r["expected"]),
        "ebnf_mismatch_ids": [r["id"] for r in rows if not r["ebnf_matches_expected"]],
        "audit_v1_vs_ebnf_case_ids": disagreements(rows, "audit_sn_wire_v1"),
        "audit_v2_vs_ebnf_case_ids": disagreements(rows, "audit_sn_wire_v2"),
        "codec_vs_ebnf_case_ids": disagreements(rows, "codec"),
        "probe_total": len(probes),
        "probe_ebnf_mismatch_names": [p["name"] for p in probes if not p["ebnf_matches_expected"]],
        "probe_audit_v1_vs_ebnf_names": disagreements(probes, "audit_sn_wire_v1"),
        "probe_audit_v2_vs_ebnf_names": disagreements(probes, "audit_sn_wire_v2"),
        "probe_codec_vs_ebnf_names": disagreements(probes, "codec"),
        "case_flag_counts": dict(sorted(Counter(f for r in rows for f in r["flags"]).items())),
        "probe_flag_counts": dict(sorted(Counter(f for p in probes for f in p["flags"]).items())),
    }


def inspect_grammar(
    ebnf_path: Path,
    cases_path: Path,
    grammar_dir: Path | None = None,
    include_probes: bool = True,
) -> dict[str, Any]:
    Grammar = load_grammar_class(grammar_dir)
    source = ebnf_path.read_text(encoding="utf-8")
    grammar = Grammar(source)

    productions, duplicates = _parse_ebnf_index(source)
    reachable = _reachable_rules(productions)
    referenced = {ref for prod in productions.values() for ref in prod["references"]}
    undefined = sorted(referenced - set(productions))
    unreachable = sorted(set(productions) - reachable)

    engine_rules = getattr(grammar, "rules", None)
    engine_rule_names = None
    if engine_rules is not None:
        try:
            engine_rule_names = sorted(engine_rules)
        except TypeError:
            engine_rule_names = None

    cases = json.loads(cases_path.read_text(encoding="utf-8"))
    if not isinstance(cases, list):
        raise ValueError("Conformance cases must be a JSON list")

    rows = [_evaluate_case(grammar, case) for case in cases]
    probe_rows = [_evaluate_probe(grammar, p) for p in _grammar_probes()] if include_probes else []

    return {
        "ebnf_path": str(ebnf_path),
        "cases_path": str(cases_path),
        "ebnf_sha256": digest(ebnf_path),
        "cases_sha256": digest(cases_path),
        "productions": productions,
        "duplicate_productions": duplicates,
        "undefined_references": undefined,
        "unreachable_rules": unreachable,
        "reachable_from_sn_presentation": sorted(reachable),
        "engine_rules": engine_rule_names,
        "rows": rows,
        "probes": probe_rows,
        "summary": _summarize_inspection(rows, probe_rows),
    }


def inspect_grammar_main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Inspect sn.ebnf against conformance cases and cross-profile probes. "
        "Syntax acceptance is not admission or a Lean theorem."
    )
    parser.add_argument("--ebnf", type=Path, default=SN_EBNF_PATH)
    parser.add_argument("--cases", type=Path, default=CASES_PATH)
    parser.add_argument("--grammar-dir", type=Path, default=None)
    parser.add_argument("--no-probes", action="store_true")
    args = parser.parse_args(argv)

    if args.grammar_dir is None:
        here = Path(__file__).resolve().parent
        try:
            args.grammar_dir = _find_repo_root(here) / _GRAMMAR_REL
        except FileNotFoundError:
            args.grammar_dir = here.parent / "grammar"

    try:
        report = inspect_grammar(
            args.ebnf,
            args.cases,
            grammar_dir=args.grammar_dir,
            include_probes=not args.no_probes,
        )
    except (OSError, ValueError, KeyError, ImportError) as exc:
        print(f"inspect-grammar failed: {exc}", file=sys.stderr)
        return 2

    print(json.dumps(report, sort_keys=True, ensure_ascii=False, allow_nan=False, indent=2))
    summary = report["summary"]
    failed = bool(
        summary["ebnf_mismatch_ids"]
        or summary["probe_ebnf_mismatch_names"]
        or report["undefined_references"]
        or report["unreachable_rules"]
        or report["duplicate_productions"]
    )
    return 1 if failed else 0


# ---------------------------------------------------------------------------
# Unified entry point
# ---------------------------------------------------------------------------

def main(argv: Sequence[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in {"-h", "--help"}:
        print(
            "Usage:\n"
            "  python sn_single.py mirror\n"
            "  python sn_single.py audit wire --profile sn-wire-v1 <text>\n"
            "  python sn_single.py audit fixtures --profile sn-wire-v1 <path>\n"
            "  python sn_single.py audit contracts --schema <schema.yaml> <paths...>\n"
            "  python sn_single.py audit documents <paths...>\n"
            "  python sn_single.py check-sn [--ebnf <path>] [--cases <path>] "
            "[--grammar-dir <path>]\n"
            "  python sn_single.py inspect-grammar [--ebnf <path>] [--cases <path>] "
            "[--grammar-dir <path>] [--no-probes]"
        )
        return 2
    command, rest = args[0], args[1:]
    if command == "mirror":
        run_mirror_checks()
        return 0
    if command == "audit":
        return audit_main(rest)
    if command == "check-sn":
        return check_sn_main(rest)
    if command == "inspect-grammar":
        return inspect_grammar_main(rest)
    print(f"Unknown command: {command}", file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())

