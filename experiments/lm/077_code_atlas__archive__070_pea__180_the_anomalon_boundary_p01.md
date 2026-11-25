# code bundle for atlas/archive/070_pea/180_the_anomalon_boundary

Part 1. Unique sources: 6.

## `atlas/archive/070_pea/180_the_anomalon_boundary/code/mod_anomalon_boundary_core.py.md`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/code/mod_anomalon_boundary_core.py`
- sha256: `de8a5324801d2e8fec558c37d4a8644ede24dfe2e55c2f92b3d8917509eb8cf0`
- words: 1552

```python
"""Reference implementation for The Anomalon Boundary.

Formalizes:
1. Finite Cochain Complex and Surviving Primitive Difference trichotomy:
   - Validates boundary operator composition d^1 d^0 = 0 over Q.
   - Exact discrepancies vanish as gauge (VanishesAsGauge, [h] = 0 in H^1).
   - Unclosed discrepancies represent active closure failures (ActiveIncoherence, Gamma_2 > 0).
   - Closed non-exact discrepancies survive local-to-global descent (SurvivingPrimitiveDifference, Gamma_2 = 0, [h] != 0).
   - Rejects mathematically inconsistent cochain defects fail-closed.
2. The Anomalon Boundary as an active recursion/restart firewall:
   - Positive residual mass and exhausted repairs required.
   - Three lawful continuations: TypedRefusal (recorded), RestartSeed (scheduled), LiftRequest (requested).
   - Lift authorization strictly gated by a validated LiftPreservationWitness (Delta_Lambda > 0).
   - Non-Promotion rule: Anomalon boundary cannot be promoted to authority.
3. Minimal Knowable System (MKS) role completeness:
   - Proposed interface specification for systems terminalizable under this calculus.
   - Scope fence: Boolean completeness verifies interface slot occupancy; it does not prove
     these roles necessary for knowability in general.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Sequence


class DefectStatus(str, Enum):
    VANISHES_AS_GAUGE = "VanishesAsGauge"
    ACTIVE_INCOHERENCE = "ActiveIncoherence"
    SURVIVING_PRIMITIVE_DIFFERENCE = "SurvivingPrimitiveDifference"


class ContinuationType(str, Enum):
    TYPED_REFUSAL = "TypedRefusal"
    LIFT_REQUEST = "LiftRequest"
    RESTART_SEED = "RestartSeed"


class FirewallViolationError(TypeError):
    """Raised when an illegal promotion of an Anomalon boundary object into authority is attempted."""
    pass


def _solve_linear_system_exact(
    A: Sequence[Sequence[Fraction | int]],
    b: Sequence[Fraction | int],
) -> bool:
    """Determine whether b in im(A) over Q using exact Gaussian elimination."""
    m = len(A)
    if m == 0:
        return len(b) == 0
    n = len(A[0])
    if len(b) != m:
        raise ValueError(f"Dimension mismatch: A has {m} rows, b has length {len(b)}")

    # Build augmented matrix [A | b]
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(m)]

    lead = 0
    for col in range(n):
        if lead >= m:
            break
        # Find pivot
        pivot_row = None
        for r in range(lead, m):
            if M[r][col] != 0:
                pivot_row = r
                break
        if pivot_row is None:
            continue

        # Swap rows
        M[lead], M[pivot_row] = M[pivot_row], M[lead]

        # Normalize pivot row
        pivot_val = M[lead][col]
        for c in range(col, n + 1):
            M[lead][c] /= pivot_val

        # Eliminate other rows
        for r in range(m):
            if r != lead and M[r][col] != 0:
                factor = M[r][col]
                for c in range(col, n + 1):
                    M[r][c] -= factor * M[lead][c]

        lead += 1

    # Check consistency: no row [0 ... 0 | non-zero]
    for r in range(m):
        all_zero = all(M[r][c] == 0 for c in range(n))
        if all_zero and M[r][n] != 0:
            return False

    return True


@dataclass(frozen=True)
class CochainDefect:
    """A 1-cochain discrepancy in a finite complex with verified consistency invariants."""
    defect_id: str
    mass: Fraction
    is_closed: bool           # d^1 h == 0 (Gamma_2 == 0)
    is_exact: bool            # h in im(d^0) (removable by gauge)
    closure_defect: Fraction = Fraction(0)  # Gamma_2 = ||d_1 h||_1

    def __post_init__(self) -> None:
        """Fail-closed validation of cochain mathematical consistency."""
        if self.mass < 0:
            raise ValueError(f"CochainDefect mass cannot be negative, got {self.mass}")
        if self.closure_defect < 0:
            raise ValueError(f"CochainDefect closure_defect cannot be negative, got {self.closure_defect}")

        # Mathematical consistency invariants under d^1 d^0 = 0:
        # 1. An exact discrepancy h = d^0 alpha implies d^1 h = d^1 d^0 alpha = 0,
        #    so closure_defect (Gamma_2) must be 0 and is_closed must be True.
        if self.is_exact and (not self.is_closed or self.closure_defect > 0):
            raise ValueError(
                f"Inconsistent cochain defect: an exact discrepancy must be closed with zero closure defect "
                f"(d^1 d^0 = 0). Got is_closed={self.is_closed}, closure_defect={self.closure_defect}."
            )

        # 2. A closed cochain has Gamma_2 = 0.
        if self.is_closed and self.closure_defect > 0:
            raise ValueError(
                f"Inconsistent cochain defect: closed cochain must have closure_defect == 0, "
                f"got {self.closure_defect}."
            )

        # 3. An unclosed cochain has Gamma_2 > 0.
        if not self.is_closed and self.closure_defect == 0:
            raise ValueError(
                "Inconsistent cochain defect: unclosed cochain must have strictly positive closure defect."
            )

    def classify(self) -> DefectStatus:
        """Classify defect per Section 2.6 Surviving Primitive Difference trichotomy."""
        if self.is_exact:
            if not self.is_closed or self.closure_defect > 0:
                raise ValueError("Inconsistent exact defect with non-zero curvature.")
            return DefectStatus.VANISHES_AS_GAUGE
        if not self.is_closed or self.closure_defect > 0:
            return DefectStatus.ACTIVE_INCOHERENCE
        return DefectStatus.SURVIVING_PRIMITIVE_DIFFERENCE


@dataclass(frozen=True)
class CochainComplex:
    """A finite cochain complex C^0 -> C^1 -> C^2 with verified d^1 d^0 = 0."""
    d0: tuple[tuple[Fraction, ...], ...]  # shape (n1, n0)
    d1: tuple[tuple[Fraction, ...], ...]  # shape (n2, n1)

    def __init__(
        self,
        d0: Sequence[Sequence[Fraction | int]],
        d1: Sequence[Sequence[Fraction | int]],
    ) -> None:
        converted_d0 = tuple(tuple(Fraction(x) for x in row) for row in d0)
        converted_d1 = tuple(tuple(Fraction(x) for x in row) for row in d1)
        object.__setattr__(self, "d0", converted_d0)
        object.__setattr__(self, "d1", converted_d1)

        n1 = len(converted_d0)
        if n1 == 0:
            raise ValueError("d0 cannot have zero rows (C^1 cannot be empty).")
        n0 = len(converted_d0[0])
        for row in converted_d0:
            if len(row) != n0:
                raise ValueError("All rows of d0 must have the same length.")

        n2 = len(converted_d1)
        if n2 == 0:
            raise ValueError("d1 cannot have zero rows (C^2 cannot be empty).")
        for row in converted_d1:
            if len(row) != n1:
                raise ValueError(f"d1 row length ({len(row)}) must match d0 row count ({n1}).")

        # Verify d^1 d^0 = 0
        for i in range(n2):
            for k in range(n0):
                val = sum(converted_d1[i][j] * converted_d0[j][k] for j in range(n1))
                if val != 0:
                    raise ValueError(
                        f"Invalid cochain complex: (d1 * d0)[{i},{k}] = {val} != 0. "
                        f"Coboundary condition d^1 d^0 = 0 fails."
                    )

    @property
    def dim_c0(self) -> int:
        return len(self.d0[0])

    @property
    def dim_c1(self) -> int:
        return len(self.d0)

    @property
    def dim_c2(self) -> int:
        return len(self.d1)

    def analyze_defect(
        self,
        cochain: Sequence[Fraction | int],
        defect_id: str = "defect-1",
    ) -> CochainDefect:
        """Compute exact curvature, closure defect, and exactness from explicit boundary matrices."""
        if len(cochain) != self.dim_c1:
            raise ValueError(
                f"Cochain length {len(cochain)} does not match 1-cochain dimension {self.dim_c1}."
            )

        h = [Fraction(x) for x in cochain]
        mass = sum(abs(x) for x in h)

        # Curvature d^1 h
        curvature = [
            sum(self.d1[i][j] * h[j] for j in range(self.dim_c1))
            for i in range(self.dim_c2)
        ]
        closure_defect = sum(abs(c) for c in curvature)
        is_closed = (closure_defect == 0)

        # Exactness: does there exist alpha in C^0 such that d0 alpha = h?
        is_exact = _solve_linear_system_exact(self.d0, h)

        return CochainDefect(
            defect_id=defect_id,
            mass=mass,
            is_closed=is_closed,
            is_exact=is_exact,
            closure_defect=closure_defect,
        )


@dataclass(frozen=True)
class LiftPreservationWitness:
    """Witness certifying carrier extension with strictly positive preservation metric Delta_Lambda > 0."""
    contract_id: str
    target_dimension: int
    preservation_metric: Fraction  # Delta_Lambda > 0

    def __post_init__(self) -> None:
        if not self.contract_id or not self.contract_id.strip():
            raise ValueError("LiftPreservationWitness requires non-empty contract_id.")
        if self.target_dimension <= 0:
            raise ValueError(f"Target dimension must be positive, got {self.target_dimension}")
        if self.preservation_metric <= 0:
            raise ValueError(
                f"Preservation metric Delta_Lambda must be strictly positive, got {self.preservation_metric}"
            )


@dataclass(frozen=True)
class AnomalonBoundary:
    """The boundary object produced when a finite system exhausts admitted repairs and retains obstruction."""
    residual_id: str
    residual_mass: Fraction
    exhausted_repairs_count: int

    def __post_init__(self) -> None:
        if not self.residual_id or not self.residual_id.strip():
            raise ValueError("AnomalonBoundary requires non-empty residual_id.")
        if self.residual_mass <= 0:
            raise ValueError(
                f"AnomalonBoundary requires strictly positive residual mass (retained obstruction), "
                f"got {self.residual_mass}."
            )
        if self.exhausted_repairs_count <= 0:
            raise ValueError(
                f"AnomalonBoundary requires exhausted_repairs_count > 0, "
                f"got {self.exhausted_repairs_count}."
            )

    def request_continuation(
        self,
        continuation_type: ContinuationType,
        witness_or_reason: str,
    ) -> dict[str, str | ContinuationType | Fraction]:
        """Execute one of the three lawful continuations from an Anomalon boundary.
        
        Distinguishes requested lift (LIFT_REQUESTED) from an authorized lift (LIFT_AUTHORIZED).
        """
        if not isinstance(continuation_type, ContinuationType):
            raise TypeError(
                f"continuation_type must be a ContinuationType enum instance, "
                f"got {type(continuation_type).__name__}: {continuation_type!r}"
            )
        if not isinstance(witness_or_reason, str) or not witness_or_reason.strip():
            raise ValueError("Continuation requires non-empty witness or reason string.")

        if continuation_type == ContinuationType.TYPED_REFUSAL:
            status = "REFUSAL_RECORDED"
        elif continuation_type == ContinuationType.RESTART_SEED:
            status = "RESTART_SCHEDULED"
        elif continuation_type == ContinuationType.LIFT_REQUEST:
            status = "LIFT_REQUESTED"
        else:
            raise ValueError(f"Unknown continuation type: {continuation_type}")

        return {
            "residual_id": self.residual_id,
            "residual_mass": self.residual_mass,
            "continuation": continuation_type,
            "witness_or_reason": witness_or_reason.strip(),
            "status": status,
        }

    def authorize_lift(
        self,
        witness: LiftPreservationWitness,
    ) -> dict[str, str | ContinuationType | Fraction | int]:
        """Authorize a lift transition guarded by an explicit preservation witness."""
        if not isinstance(witness, LiftPreservationWitness):
            raise FirewallViolationError(
                f"Firewall Refusal: Authorizing a lift requires a valid LiftPreservationWitness, "
                f"got {type(witness).__name__}."
            )
        if witness.preservation_metric <= 0:
            raise FirewallViolationError(
                f"Firewall Refusal: Preservation metric Delta_Lambda must be strictly positive, "
                f"got {witness.preservation_metric}."
            )
        return {
            "residual_id": self.residual_id,
            "residual_mass": self.residual_mass,
            "continuation": ContinuationType.LIFT_REQUEST,
            "witness_or_reason": f"Contract {witness.contract_id}: dim {witness.target_dimension}",
            "status": "LIFT_AUTHORIZED",
            "target_dimension": witness.target_dimension,
            "preservation_metric": witness.preservation_metric,
        }

    def assert_no_authority_promotion(self) -> None:
        """Firewall rule: An Anomalon boundary object cannot be promoted to authority."""
        raise FirewallViolationError(
            f"Firewall Refusal: Anomalon boundary on residual {self.residual_id} "
            f"is a restart boundary, not an authority certificate."
        )


@dataclass(frozen=True)
class MinimalKnowableSystem:
    """Proposed interface schema for systems terminalizable under this finite obstruction calculus.
    
    The 10 essential roles define the minimal structural slots required for gauge, difference,
    local/global comparison, and terminal judgment to be jointly definable.
    
    Scope fence: The Boolean completeness check verifies whether a candidate system populates
    all 10 declared interface slots within this calculus; it does not prove these roles
    ontologically necessary for knowability in general.
    """
    carrier_support: bool = True
    local_state: bool = True
    gauge: bool = True
    coboundary: bool = True
    local_global_comparison: bool = True
    quotient_residual: bool = True
    closure_defect: bool = True
    observer_norm: bool = True
    terminal_rule: bool = True
    continuation_rule: bool = True

    def check_completeness(self) -> tuple[bool, list[str]]:
        """Verify role completeness per Section 2.5 table."""
        missing = []
        if not self.carrier_support:
            missing.append("Carrier/support")
        if not self.local_state:
            missing.append("Local state")
        if not self.gauge:
            missing.append("Gauge")
        if not self.coboundary:
            missing.append("Coboundary / primitive difference")
        if not self.local_global_comparison:
            missing.append("Local/global comparison")
        if not self.quotient_residual:
            missing.append("Quotient residual")
        if not self.closure_defect:
            missing.append("Closure defect")
        if not self.observer_norm:
            missing.append("Observer norm / cost")
        if not self.terminal_rule:
            missing.append("Terminal rule")
        if not self.continuation_rule:
            missing.append("Continuation rule")

        return len(missing) == 0, missing

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/code/tests/test_anomalon_boundary.py.md`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/code/tests/test_anomalon_boundary.py`
- sha256: `46f0b5e55e0bac98c15dc8139efbe38cc8065bf695c370f3d165e28c6bbacc48`
- words: 809

```python
"""Unit tests for The Anomalon Boundary reference implementation."""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from mod_anomalon_boundary_core import (
    AnomalonBoundary,
    CochainComplex,
    CochainDefect,
    ContinuationType,
    DefectStatus,
    FirewallViolationError,
    LiftPreservationWitness,
    MinimalKnowableSystem,
)


def test_defect_classification_trichotomy():
    # 1. Exact discrepancy (in im(d^0), closed, zero curvature)
    d_exact = CochainDefect(
        defect_id="d1",
        mass=Fraction(1, 4),
        is_closed=True,
        is_exact=True,
        closure_defect=Fraction(0),
    )
    assert d_exact.classify() == DefectStatus.VANISHES_AS_GAUGE

    # 2. Active closure failure (d^1 h != 0, Gamma_2 > 0)
    d_unclosed = CochainDefect(
        defect_id="d2",
        mass=Fraction(1, 2),
        is_closed=False,
        is_exact=False,
        closure_defect=Fraction(1, 8),
    )
    assert d_unclosed.classify() == DefectStatus.ACTIVE_INCOHERENCE

    # 3. Closed non-exact discrepancy (d^1 h == 0, h not in im(d^0))
    d_survivor = CochainDefect(
        defect_id="d3",
        mass=Fraction(3, 8),
        is_closed=True,
        is_exact=False,
        closure_defect=Fraction(0),
    )
    assert d_survivor.classify() == DefectStatus.SURVIVING_PRIMITIVE_DIFFERENCE


def test_cochain_complex_explicit_matrix_computation():
    # Cycle graph C_3: 3 vertices, 3 directed edges, no 2-cells (C^2 = 1 with zero coboundary)
    # d0 maps vertices to edges (e01 = v1 - v0, e12 = v2 - v1, e20 = v0 - v2)
    d0 = [
        [-1, 1, 0],   # e01
        [0, -1, 1],   # e12
        [1, 0, -1],   # e20
    ]
    # d1: 1-row zero coboundary (closed 1-chain cycle complex)
    d1 = [
        [0, 0, 0]
    ]

    complex_c3 = CochainComplex(d0=d0, d1=d1)

    # 1. Exact cochain: h = d0 * [2, 0, 1] = [-2, 1, 1]
    h_exact = [-2, 1, 1]
    defect_exact = complex_c3.analyze_defect(h_exact, defect_id="exact-1")
    assert defect_exact.is_closed is True
    assert defect_exact.is_exact is True
    assert defect_exact.closure_defect == Fraction(0)
    assert defect_exact.classify() == DefectStatus.VANISHES_AS_GAUGE

    # 2. Closed non-exact cochain: cycle h = [1, 1, 1] (generates H^1(C_3) != 0)
    h_cycle = [1, 1, 1]
    defect_cycle = complex_c3.analyze_defect(h_cycle, defect_id="cycle-1")
    assert defect_cycle.is_closed is True
    assert defect_cycle.is_exact is False
    assert defect_cycle.closure_defect == Fraction(0)
    assert defect_cycle.classify() == DefectStatus.SURVIVING_PRIMITIVE_DIFFERENCE

    # 3. Complex with non-trivial curvature d1: triangle with face f012 (d1 = [1, 1, 1])
    d1_face = [[1, 1, 1]]
    complex_filled = CochainComplex(d0=d0, d1=d1_face)

    # Non-closed cochain on filled triangle: h = [1, 0, 0] -> d1 h = 1 != 0
    defect_unclosed = complex_filled.analyze_defect([1, 0, 0], defect_id="unclosed-1")
    assert defect_unclosed.is_closed is False
    assert defect_unclosed.is_exact is False
    assert defect_unclosed.closure_defect == Fraction(1)
    assert defect_unclosed.classify() == DefectStatus.ACTIVE_INCOHERENCE


def test_cochain_defect_rejects_inconsistent_input():
    # Direct probe 1: exact defect with positive closure defect must fail
    with pytest.raises(ValueError, match="Inconsistent cochain defect: an exact discrepancy must be closed"):
        CochainDefect(
            defect_id="inconsistent-1",
            mass=Fraction(1),
            is_closed=True,
            is_exact=True,
            closure_defect=Fraction(1, 2),
        )

    # Direct probe 2: exact defect with is_closed=False must fail
    with pytest.raises(ValueError, match="Inconsistent cochain defect: an exact discrepancy must be closed"):
        CochainDefect(
            defect_id="inconsistent-2",
            mass=Fraction(1),
            is_closed=False,
            is_exact=True,
            closure_defect=Fraction(0),
        )

    # Direct probe 3: negative closure defect must fail
    with pytest.raises(ValueError, match="closure_defect cannot be negative"):
        CochainDefect(
            defect_id="inconsistent-3",
            mass=Fraction(1),
            is_closed=True,
            is_exact=False,
            closure_defect=Fraction(-1, 2),
        )

    # Direct probe 4: negative mass must fail
    with pytest.raises(ValueError, match="mass cannot be negative"):
        CochainDefect(
            defect_id="inconsistent-4",
            mass=Fraction(-1),
            is_closed=True,
            is_exact=False,
            closure_defect=Fraction(0),
        )

    # Direct probe 5: invalid complex where d1 * d0 != 0 must fail
    d0_bad = [[1, 0], [0, 1]]
    d1_bad = [[1, 1]]  # d1 * d0 = [1, 1] != [0, 0]
    with pytest.raises(ValueError, match="Invalid cochain complex:.*Coboundary condition d\\^1 d\\^0 = 0 fails"):
        CochainComplex(d0=d0_bad, d1=d1_bad)


def test_anomalon_boundary_validation():
    # Reject non-positive residual mass
    with pytest.raises(ValueError, match="strictly positive residual mass"):
        AnomalonBoundary(residual_id="R1", residual_mass=Fraction(0), exhausted_repairs_count=3)

    with pytest.raises(ValueError, match="strictly positive residual mass"):
        AnomalonBoundary(residual_id="R1", residual_mass=Fraction(-1, 2), exhausted_repairs_count=3)

    # Reject non-positive exhausted repairs count
    with pytest.raises(ValueError, match="exhausted_repairs_count > 0"):
        AnomalonBoundary(residual_id="R1", residual_mass=Fraction(1), exhausted_repairs_count=0)

    # Reject empty residual ID
    with pytest.raises(ValueError, match="non-empty residual_id"):
        AnomalonBoundary(residual_id="  ", residual_mass=Fraction(1), exhausted_repairs_count=1)


def test_anomalon_boundary_continuations():
    boundary = AnomalonBoundary(
        residual_id="RESIDUAL-S42",
        residual_mass=Fraction(7, 10),
        exhausted_repairs_count=5,
    )

    # 1. Typed refusal
    res_refusal = boundary.request_continuation(
        ContinuationType.TYPED_REFUSAL,
        witness_or_reason="Current 1-complex lacks degree of freedom to repair S42",
    )
    assert res_refusal["continuation"] == ContinuationType.TYPED_REFUSAL
    assert res_refusal["status"] == "REFUSAL_RECORDED"

    # 2. Lift request (requested, not yet authorized)
    res_lift = boundary.request_continuation(
        ContinuationType.LIFT_REQUEST,
        witness_or_reason="Extend 1-skeleton with 2-cell boundary sigma_2",
    )
    assert res_lift["continuation"] == ContinuationType.LIFT_REQUEST
    assert res_lift["status"] == "LIFT_REQUESTED"

    # 3. Restart seed
    res_restart = boundary.request_continuation(
        ContinuationType.RESTART_SEED,
        witness_or_reason="Seed next cycle with residual mass 7/10",
    )
    assert res_restart["continuation"] == ContinuationType.RESTART_SEED
    assert res_restart["status"] == "RESTART_SCHEDULED"

    # Reject arbitrary string instead of ContinuationType enum
    with pytest.raises(TypeError, match="continuation_type must be a ContinuationType enum instance"):
        boundary.request_continuation("ArbitraryString", witness_or_reason="reason")  # type: ignore

    # Reject empty witness or reason
    with pytest.raises(ValueError, match="requires non-empty witness or reason string"):
        boundary.request_continuation(ContinuationType.TYPED_REFUSAL, witness_or_reason="")


def test_anomalon_boundary_lift_authorization():
    boundary = AnomalonBoundary(
        residual_id="RESIDUAL-S42",
        residual_mass=Fraction(7, 10),
        exhausted_repairs_count=5,
    )

    # Valid preservation witness Delta_Lambda > 0
    valid_witness = LiftPreservationWitness(
        contract_id="CONTRACT-PRESERVE-2D",
        target_dimension=2,
        preservation_metric=Fraction(1, 4),
    )
    auth_result = boundary.authorize_lift(valid_witness)
    assert auth_result["status"] == "LIFT_AUTHORIZED"
    assert auth_result["target_dimension"] == 2
    assert auth_result["preservation_metric"] == Fraction(1, 4)

    # Reject invalid preservation metric (Delta_Lambda <= 0)
    with pytest.raises(ValueError, match="Preservation metric Delta_Lambda must be strictly positive"):
        LiftPreservationWitness(
            contract_id="CONTRACT-BAD",
            target_dimension=2,
            preservation_metric=Fraction(0),
        )

    # Reject non-witness object in authorize_lift
    with pytest.raises(FirewallViolationError, match="requires a valid LiftPreservationWitness"):
        boundary.authorize_lift("not a witness")  # type: ignore


def test_anomalon_non_promotion_rule():
    boundary = AnomalonBoundary(
        residual_id="RESIDUAL-UNRESOLVED",
        residual_mass=Fraction(1),
        exhausted_repairs_count=10,
    )

    with pytest.raises(FirewallViolationError, match="Firewall Refusal: Anomalon boundary"):
        boundary.assert_no_authority_promotion()


def test_minimal_knowable_system_completeness():
    mks_complete = MinimalKnowableSystem()
    is_ok, missing = mks_complete.check_completeness()
    assert is_ok is True
    assert missing == []

    mks_broken = MinimalKnowableSystem(
        gauge=False,
        closure_defect=False,
    )
    is_ok2, missing2 = mks_broken.check_completeness()
    assert is_ok2 is False
    assert "Gauge" in missing2
    assert "Closure defect" in missing2

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/lean4/Census.lean.md`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/lean4/Census.lean`
- sha256: `d7c3674a947f00819439f2ff50ee9813b8acc9bc414968d08e55b096077f8635`
- words: 88

```lean
import OntologyBasic
import FiniteBoundary

#print axioms OmegaCosmology.Ontology.no_authority_without_descent
#print axioms OmegaCosmology.Ontology.authoritative_status_is_not_enough
#print axioms OmegaCosmology.Ontology.terminalized_without_descent_is_refusal
#print axioms OmegaCosmology.Ontology.truth_packet_has_authority
#print axioms OmegaCosmology.Ontology.truth_packet_descends_to_structure
#print axioms OmegaCosmology.Ontology.truth_packet_descends_to_real0
#print axioms OmegaCosmology.Ontology.typed_refusal_is_terminalized
#print axioms OmegaCosmology.Ontology.primitive_difference_descent_terminalized
#print axioms OmegaCosmology.Ontology.structure_descent_terminalized
#print axioms OmegaCosmology.Ontology.defaultAnomalonAxioms
#print axioms AnomalonBoundary.exact_closed_vanishes
#print axioms AnomalonBoundary.unclosed_is_active
#print axioms AnomalonBoundary.closed_nonexact_survives
#print axioms AnomalonBoundary.c3_zero_coboundary
#print axioms AnomalonBoundary.c3_exact_witness
#print axioms AnomalonBoundary.c3_cycle_closed
#print axioms AnomalonBoundary.c3_cycle_not_exact
#print axioms AnomalonBoundary.filled_triangle_comp
#print axioms AnomalonBoundary.filled_triangle_curvature
#print axioms AnomalonBoundary.bad_square_not_complex
#print axioms AnomalonBoundary.request_refusal
#print axioms AnomalonBoundary.request_lift
#print axioms AnomalonBoundary.request_restart
#print axioms AnomalonBoundary.authorize_positive
#print axioms AnomalonBoundary.authorize_zero
#print axioms AnomalonBoundary.anomalon_does_not_promote
#print axioms AnomalonBoundary.full_roles_complete
#print axioms AnomalonBoundary.broken_roles_incomplete

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/lean4/FiniteBoundary.lean.md`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/lean4/FiniteBoundary.lean`
- sha256: `e551549e69bbf2609b8ab7f764792adfccf980e94b12959874bb0d2b1ac61911`
- words: 633

```lean
namespace AnomalonBoundary

inductive DefectStatus where
  | vanishesAsGauge
  | activeIncoherence
  | survivingPrimitiveDifference
  deriving DecidableEq, Repr

def classify (isExact isClosed : Bool) (closureDefect : Int) : Option DefectStatus :=
  if closureDefect < 0 then
    none
  else if isExact then
    if !isClosed || closureDefect > 0 then none else some DefectStatus.vanishesAsGauge
  else if !isClosed || closureDefect > 0 then
    some DefectStatus.activeIncoherence
  else
    some DefectStatus.survivingPrimitiveDifference

theorem exact_closed_vanishes :
    classify true true 0 = some DefectStatus.vanishesAsGauge := rfl

theorem unclosed_is_active :
    classify false false 1 = some DefectStatus.activeIncoherence := rfl

theorem closed_nonexact_survives :
    classify false true 0 = some DefectStatus.survivingPrimitiveDifference := rfl

def applyD0 (a b c : Int) : Int × Int × Int :=
  (-a + b, -b + c, a - c)

def d1Zero (_h : Int × Int × Int) : Int :=
  0

def d1Face (h : Int × Int × Int) : Int :=
  h.1 + h.2.1 + h.2.2

theorem c3_zero_coboundary (a b c : Int) : d1Zero (applyD0 a b c) = 0 := rfl

theorem c3_exact_witness : applyD0 2 0 1 = (-2, 1, 1) := by
  decide

theorem c3_cycle_closed : d1Zero (1, 1, 1) = 0 := rfl

theorem c3_cycle_not_exact (a b c : Int) : applyD0 a b c ≠ (1, 1, 1) := by
  intro h
  have h1 : -a + b = 1 := congrArg (fun p : Int × Int × Int => p.1) h
  have h2 : -b + c = 1 := congrArg (fun p : Int × Int × Int => p.2.1) h
  have h3 : a - c = 1 := congrArg (fun p : Int × Int × Int => p.2.2) h
  have hsum : (-a + b) + (-b + c) + (a - c) = 3 := by
    rw [h1, h2, h3]
    decide
  have hzero : (-a + b) + (-b + c) + (a - c) = 0 := by
    omega
  omega

theorem filled_triangle_comp (a b c : Int) : d1Face (applyD0 a b c) = 0 := by
  simp [d1Face, applyD0]
  omega

theorem filled_triangle_curvature : d1Face (1, 0, 0) = 1 := by
  decide

theorem bad_square_not_complex :
    ((1 * 1 + 1 * 0), (1 * 0 + 1 * 1)) ≠ ((0 : Int), 0) := by
  decide

inductive Continuation where
  | typedRefusal
  | liftRequest
  | restartSeed
  deriving DecidableEq, Repr

inductive ContinuationStatus where
  | refusalRecorded
  | liftRequested
  | restartScheduled
  | liftAuthorized
  deriving DecidableEq, Repr

def requestStatus : Continuation → ContinuationStatus
  | Continuation.typedRefusal => ContinuationStatus.refusalRecorded
  | Continuation.liftRequest => ContinuationStatus.liftRequested
  | Continuation.restartSeed => ContinuationStatus.restartScheduled

theorem request_refusal : requestStatus Continuation.typedRefusal = ContinuationStatus.refusalRecorded := rfl

theorem request_lift : requestStatus Continuation.liftRequest = ContinuationStatus.liftRequested := rfl

theorem request_restart : requestStatus Continuation.restartSeed = ContinuationStatus.restartScheduled := rfl

def authorizeLift (metric : Int) : Option ContinuationStatus :=
  if metric > 0 then some ContinuationStatus.liftAuthorized else none

theorem authorize_positive : authorizeLift 1 = some ContinuationStatus.liftAuthorized := by
  decide

theorem authorize_zero : authorizeLift 0 = none := by
  decide

def promotesAuthority : Bool :=
  false

theorem anomalon_does_not_promote : promotesAuthority = false := rfl

structure KnowableRoles where
  carrier : Bool
  localState : Bool
  gauge : Bool
  coboundary : Bool
  comparison : Bool
  residual : Bool
  closure : Bool
  observer : Bool
  terminal : Bool
  continuation : Bool
  deriving DecidableEq, Repr

def rolesComplete (r : KnowableRoles) : Bool :=
  r.carrier && r.localState && r.gauge && r.coboundary && r.comparison &&
    r.residual && r.closure && r.observer && r.terminal && r.continuation

def fullRoles : KnowableRoles where
  carrier := true
  localState := true
  gauge := true
  coboundary := true
  comparison := true
  residual := true
  closure := true
  observer := true
  terminal := true
  continuation := true

def brokenRoles : KnowableRoles :=
  { fullRoles with gauge := false, closure := false }

theorem full_roles_complete : rolesComplete fullRoles = true := rfl

theorem broken_roles_incomplete : rolesComplete brokenRoles = false := rfl

end AnomalonBoundary

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/lean4/lakefile.lean.md`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/lean4/lakefile.lean`
- sha256: `aa8f5a8bf5c9c2c8afdcc3f30d8fca8d779c00058eacd4fd1930251b23b3171d`
- words: 25

```lean
import Lake
open Lake DSL

package «anomalon_boundary» where
  version := v!"0.1.0"

@[default_target]
lean_lib «AnomalonBoundary» where
  srcDir := "."
  roots := #[
    `OntologyBasic,
    `FiniteBoundary,
    `Census
  ]

```

## `atlas/archive/070_pea/180_the_anomalon_boundary/lean4/OntologyBasic.lean.md`

- original: `atlas/archive/070_pea/180_the_anomalon_boundary/lean4/OntologyBasic.lean`
- sha256: `1758a99dfa72fba91d01d0dfa5fc4fa5aced126b77ab906cd01118b497793533`
- words: 1229

```lean
/-!
Current authority boundary for the Omega Engine.

This module is intentionally prior to time, space, coordinates, Hilbert
spaces, probability, computation, triangles, infinity, and finiteness.  Those
are representation layers, typed structures, lifts, observers, or residual
packets.  They do not have authority solely by being expressible.

The current authority boundary used here is:

  Real₀ = PrimitiveDifference ∪ Structure

The declarations below do not add Lean kernel axioms.  They package the
Anomalon axiom set as explicit data so later files must carry the relevant
witnesses instead of silently promoting representation-layer language.

This file does not identify the most primitive cosmological object.  Carrier,
Primitive Difference, and Structure are typed authority/descent interfaces for
the current engine layer, not an origin theorem about the lower primitive layer.
-/

namespace OmegaCosmology
namespace Ontology

universe u v

/-- A primitive difference is a declared distinction with a measurement target. -/
structure PrimitiveDifference where
  Source : Sort u
  Target : Sort v
  delta : Source → Source → Target

/--
Structure carries two typed senses that must not be conflated (see PaperFOC000c §2.1
and `Ontology.Anomalon`):

* the `Carrier` field is CARRIER-Structure — a declared precondition that a
  `PrimitiveDifference` presupposes (its `Source`).  It does NOT result from
  obstruction;
* `resultsFromObstruction` marks RESIDUAL-Structure — what a primitive difference
  produces.

The remaining fields (`persists`, `composes`, `stabilizes`, `records`) may hold in
either sense.  All fields are deliberately propositional: specific domains must
instantiate them with their own certificates.  The carrier/residual order is a
definability order, never an authority order.
-/
structure Structure where
  /-- CARRIER-Structure: a declared precondition (the `Source` of a difference); it
  does not result from obstruction. -/
  Carrier : Sort u
  persists : Prop
  composes : Prop
  stabilizes : Prop
  records : Prop
  /-- RESIDUAL-Structure marker: this sense is what a primitive difference produces. -/
  resultsFromObstruction : Prop

/-- The two current authority-descent channels allowed by the ontology boundary. -/
inductive Real0 where
  | primitiveDifference : PrimitiveDifference → Real0
  | structure : Structure → Real0

/--
Terminal status for a claim after descent.  This is an authority status, not a
truth-value shortcut.
-/
inductive TerminalStatus where
  | certified
  | repaired
  | lifted
  | stabilized
  | refused
  | noRule
  | budgetUnknown
deriving DecidableEq

/-- A terminal status that grants positive authority. -/
def TerminalStatus.Authoritative : TerminalStatus → Prop
  | .certified => True
  | .repaired => True
  | .lifted => True
  | .stabilized => True
  | .refused => False
  | .noRule => False
  | .budgetUnknown => False

/-- A terminal status that is an explicit typed refusal rather than authority. -/
def TerminalStatus.TypedRefusal : TerminalStatus → Prop
  | .refused => True
  | .noRule => True
  | .budgetUnknown => True
  | .certified => False
  | .repaired => False
  | .lifted => False
  | .stabilized => False

/--
A claim packet starts as representation-layer material.  It earns authority only
by descending to primitive difference or structure; otherwise it must carry a
typed refusal.

Note: This is an authority boundary schema, not a complete descent verifier.
Future hardening should replace raw Prop fields with explicit witness structures.
-/
structure ClaimPacket where
  Representation : Sort u
  descendsToPrimitiveDifference : Prop
  descendsToStructure : Prop
  typedRefusal : Prop
  terminalStatus : TerminalStatus

/-- A claim has current-boundary descent when it reaches one of the two authority channels. -/
def ClaimPacket.DescendsToReal0 (packet : ClaimPacket) : Prop :=
  packet.descendsToPrimitiveDifference ∨ packet.descendsToStructure

/-- A claim is admissibly terminalized when it descends or is explicitly refused. -/
def ClaimPacket.Terminalized (packet : ClaimPacket) : Prop :=
  packet.DescendsToReal0 ∨ packet.typedRefusal

/--
Positive claim authority requires both descent and an authoritative status.
Note that this is a policy invariant by construction: it defines what it means
for a packet to possess authority within the boundary specification, rather than
executing an algorithmic verification of descent.
-/
def ClaimPacket.HasAuthority (packet : ClaimPacket) : Prop :=
  packet.DescendsToReal0 ∧ packet.terminalStatus.Authoritative

/--
A validated claim packet is a claim packet that has satisfied the boundary policy:
1. It is terminalized (either descends to Real0 or carries an explicit refusal witness).
2. Any authoritative status requires witnessed descent to Real0 (authority cannot be declared without descent).
-/
structure ValidatedClaimPacket extends ClaimPacket.{u} where
  terminalized : toClaimPacket.Terminalized
  authority_descent : toClaimPacket.terminalStatus.Authoritative → toClaimPacket.DescendsToReal0

/--
Truth is terminalized structure under declared witness conditions.
A TruthPacket packages an already-authorized claim; it does not derive authority
from witnessConditions alone.
-/
structure TruthPacket extends ClaimPacket where
  witnessConditions : Prop
  terminalizedStructure : descendsToStructure
  witnessed : witnessConditions
  authority : toClaimPacket.HasAuthority

/--
Convert a TruthPacket to a ValidatedClaimPacket.
-/
def TruthPacket.toValidatedClaimPacket (truth : TruthPacket.{u}) : ValidatedClaimPacket.{u} where
  toClaimPacket := truth.toClaimPacket
  terminalized := Or.inl (Or.inr truth.terminalizedStructure)
  authority_descent := fun _ => Or.inr truth.terminalizedStructure

/--
The compact axiom set is represented as data, not as global Lean axioms.
Instantiating it for a domain records the exact authority policy being used.
Quantifiers are restricted to validated claim packets.
-/
structure AnomalonAxiomSet where
  primitiveDifferenceIsReal :
    ∀ _D : PrimitiveDifference.{0, 0}, Real0
  structureIsReal :
    ∀ _S : Structure.{0}, Real0
  claimsDescendOrRefuse :
    ∀ packet : ValidatedClaimPacket.{u}, packet.toClaimPacket.Terminalized
  noRepresentationAuthorityByDefault :
    ∀ packet : ValidatedClaimPacket.{u},
      packet.toClaimPacket.terminalStatus.Authoritative → packet.toClaimPacket.DescendsToReal0
  truthIsTerminalizedStructure :
    ∀ truth : TruthPacket.{u}, truth.toClaimPacket.HasAuthority

/-- Canonical packaging of Primitive Difference at the current authority boundary. -/
def primitiveDifferenceReal (D : PrimitiveDifference) : Real0 :=
  Real0.primitiveDifference D

/-- Canonical packaging of Structure at the current authority boundary. -/
def structureReal (S : Structure) : Real0 :=
  Real0.structure S

/--
Concrete exhibited inhabitant of AnomalonAxiomSet, demonstrating consistency
of the policy specification.
-/
def defaultAnomalonAxioms : AnomalonAxiomSet.{u} where
  primitiveDifferenceIsReal := fun D => Real0.primitiveDifference D
  structureIsReal := fun S => Real0.structure S
  claimsDescendOrRefuse := fun p => p.terminalized
  noRepresentationAuthorityByDefault := fun p => p.authority_descent
  truthIsTerminalizedStructure := fun t => t.authority

/--
Construct a ValidatedClaimPacket carrying a typed refusal.
-/
def ValidatedClaimPacket.ofRefusal (Representation : Sort u) : ValidatedClaimPacket.{u} where
  Representation := Representation
  descendsToPrimitiveDifference := False
  descendsToStructure := False
  typedRefusal := True
  terminalStatus := TerminalStatus.refused
  terminalized := Or.inr True.intro
  authority_descent := by
    intro hAuth
    cases hAuth

/--
Construct a ValidatedClaimPacket carrying witnessed primitive difference descent.
-/
def ValidatedClaimPacket.ofPrimitiveDifference (Representation : Sort u) : ValidatedClaimPacket.{u} where
  Representation := Representation
  descendsToPrimitiveDifference := True
  descendsToStructure := False
  typedRefusal := False
  terminalStatus := TerminalStatus.certified
  terminalized := Or.inl (Or.inl True.intro)
  authority_descent := fun _ => Or.inl True.intro

/--
Construct a ValidatedClaimPacket carrying witnessed structure descent.
-/
def ValidatedClaimPacket.ofStructure (Representation : Sort u) : ValidatedClaimPacket.{u} where
  Representation := Representation
  descendsToPrimitiveDifference := False
  descendsToStructure := True
  typedRefusal := False
  terminalStatus := TerminalStatus.certified
  terminalized := Or.inl (Or.inr True.intro)
  authority_descent := fun _ => Or.inr True.intro

/--
Policy invariant by construction: an authoritative packet must descend to Real0.
This is definitional from `HasAuthority`: it ensures representation alone cannot
possess authority, reserving 'verified descent' for concrete certificate checkers.
-/
theorem no_authority_without_descent
    (packet : ClaimPacket)
    (h : packet.HasAuthority) :
    packet.DescendsToReal0 :=
  h.1

theorem authoritative_status_is_not_enough
    (A : AnomalonAxiomSet.{u})
    (packet : ValidatedClaimPacket.{u})
    (hStatus : packet.toClaimPacket.terminalStatus.Authoritative) :
    packet.toClaimPacket.DescendsToReal0 :=
  A.noRepresentationAuthorityByDefault packet hStatus

theorem terminalized_without_descent_is_refusal
    (packet : ClaimPacket)
    (hTerminal : packet.Terminalized)
    (hNoDescent : ¬ packet.DescendsToReal0) :
    packet.typedRefusal := by
  cases hTerminal with
  | inl hDescent => exact False.elim (hNoDescent hDescent)
  | inr hRefusal => exact hRefusal

theorem truth_packet_has_authority
    (truth : TruthPacket) :
    truth.toClaimPacket.HasAuthority :=
  truth.authority

theorem truth_packet_descends_to_structure
    (truth : TruthPacket) :
    truth.toClaimPacket.descendsToStructure :=
  truth.terminalizedStructure

theorem truth_packet_descends_to_real0
    (truth : TruthPacket) :
    truth.toClaimPacket.DescendsToReal0 :=
  Or.inr truth.terminalizedStructure

theorem typed_refusal_is_terminalized
    (packet : ClaimPacket)
    (hRefusal : packet.typedRefusal) :
    packet.Terminalized :=
  Or.inr hRefusal

theorem primitive_difference_descent_terminalized
    (packet : ClaimPacket)
    (hPD : packet.descendsToPrimitiveDifference) :
    packet.Terminalized :=
  Or.inl (Or.inl hPD)

theorem structure_descent_terminalized
    (packet : ClaimPacket)
    (hStructure : packet.descendsToStructure) :
    packet.Terminalized :=
  Or.inl (Or.inr hStructure)

end Ontology
end OmegaCosmology

```
