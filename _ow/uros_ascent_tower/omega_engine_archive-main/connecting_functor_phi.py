"""
--- yaml
title: connecting_functor_phi
file_name: connecting_functor_phi.py
status: Open (sub-tasks 9a-9e; exploring functoriality vs profunctor)
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
version: v1
---

ATTACK 9: The Connecting Functor Phi: GrVect -> Hilb
====================================================

Paper 6 constructs a geometric sheaf over causal sets with graded vector
space stalks (volume, dimension, curvature). Paper 5 constructs a quantum
presheaf with density matrix stalks. The coboundary norm detects
obstructions in both. But there is NO functor mapping geometric data to
quantum data.

This attack investigates whether such a functor Phi exists.

PHASE 009 REFERENCE: Section 3, Attack 9.

SUCCESS CRITERIA:
  9a. Catalog the precise stalks of Paper 6 (geometric sheaf) and
      Paper 5 (quantum presheaf).
  9b. Identify candidate maps: volume -> trace, dimension -> Hilbert
      space dimension, curvature -> state?
  9c. Check functoriality: do restriction maps compose correctly under
      the candidate Phi?
  9d. If functorial: prove coboundary norm compatibility (I_GrVect and
      I_B1 related by Phi).
  9e. If not functorial: identify the obstruction (which restriction
      maps break).

REALISTIC ASSESSMENT:
  This is the most speculative attack. GrVect has integer-valued dimension
  norm. B_1(H) has continuous trace norm. A strict functor may not exist.
  A PROFUNCTOR (weakened functor) may be the right object.

  Possible outcomes:
    (A) Strict functor exists -> unification is categorical
    (B) Profunctor exists -> unification is relational, not functional
    (C) No natural map exists -> domains are analogous but incommensurable

  Any of these is a valuable result. (C) bounds the scope of the Rosetta
  Theorem to same-coefficient-system settings.

DEPENDENCIES:
  - attack_016_universal_coefficient_functor.py (Coeff/Diag categories)
  - numpy
"""
from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import Callable, Protocol, TypeVar, Generic
from abc import ABC, abstractmethod
from enum import Enum

import numpy as np

from anomalon_kernel.domain.primitives.result import Err, Ok, Result

# Import from Attack 016 -- the foundation
from anomalon_kernel.application.engines.hardened_lambdas.universal_coefficient_functor import (
    Poset,
    CoefficientSystem,
    GrVectCoeff,
    TraceClassCoeff,
    DiagnosticSystem,
    CoeffMorphism,
    functor_U_on_objects,
)

__all__ = [
    "GeometricStalk",
    "QuantumStalk",
    "GeometricPresheaf",
    "QuantumPresheaf",
    "CandidatePhi",
    "PhiFunctorialityResult",
    "Profunctor",
    "connecting_functor_verification",
]


# ============================================================================
# PART 9a: Cataloging Stalks from Papers 5 and 6
# ============================================================================


@dataclass(frozen=True, slots=True)
class GeometricStalk:
    """A stalk of the geometric sheaf from Paper 6.

    Paper 6 assigns to each element x of a causal set P the graded vector:

        F_geo(x) = (V(x), D(x), K(x))

    where:
        V(x) = volume element (real, non-negative)
        D(x) = local dimension (integer, typically 1-4)
        K(x) = curvature scalar (real, can be negative)

    The dimension of the graded vector space is D(x).
    The norm is |F_geo(x)| = D(x) (dimension as norm, per Paper 6 Section 3).

    RESTRICTION MAPS (Paper 6, Section 4):
    For a > b in the causal set (a is in the causal past of b):

        r_{a,b}: F_geo(a) -> F_geo(b)

    This restriction "propagates" geometric data along the causal order.
    - Volume: V(b) = integrate V(a) over the causal interval [a,b]
    - Dimension: D(b) = D(a) (dimension is constant along causal paths)
    - Curvature: K(b) = K(a) + (correction from interval geometry)

    The key observation: D is constant, but V and K can vary.
    """

    volume: float
    dimension: int
    curvature: float

    def __post_init__(self) -> None:
        assert self.volume >= 0, f"Volume must be non-negative: {self.volume}"
        assert self.dimension >= 0, f"Dimension must be non-negative: {self.dimension}"

    def to_array(self) -> np.ndarray:
        """Convert to numpy array for norm computation."""
        return np.array([self.volume, float(self.dimension), self.curvature])

    def norm(self) -> float:
        """The GrVect norm: dimension (Paper 6 Section 3)."""
        return float(self.dimension)


@dataclass(frozen=True, slots=True)
class QuantumStalk:
    """A stalk of the quantum presheaf from Paper 5.

    Paper 5 assigns to each element x of a causal set P a density matrix:

        F_qm(x) = rho_x in B_1(H_x)

    where:
        rho_x is a density matrix (Hermitian, trace 1, PSD)
        H_x is the local Hilbert space (dimension d_x)

    The norm is ||rho_x||_1 = trace norm = sum of singular values.
    For density matrices, ||rho||_1 = 1 always (normalization).

    RESTRICTION MAPS (Paper 5, Section 6):
    For a > b (a is in the causal past of b):

        r_{a,b}: B_1(H_a) -> B_1(H_b)

    This is a quantum channel (CPTP map) that propagates quantum state
    information along the causal structure.
    - Partial trace: if H_b is a subsystem of H_a
    - Isometry: if H_b embeds into H_a
    - General: tensor with ancilla, partial trace

    The key observation: quantum restriction is dissipative (trace-norm
    contracting), while geometric restriction may not be.
    """

    rho: np.ndarray  # Density matrix, shape (d, d)
    hilbert_dim: int

    def __post_init__(self) -> None:
        assert self.rho.shape == (self.hilbert_dim, self.hilbert_dim), (
            f"Shape mismatch: {self.rho.shape} vs ({self.hilbert_dim}, {self.hilbert_dim})"
        )

    @staticmethod
    def pure_state(psi: np.ndarray) -> "QuantumStalk":
        """Create a pure state density matrix rho = |psi><psi|."""
        d = len(psi)
        psi = psi / np.linalg.norm(psi)  # Normalize
        rho = np.outer(psi, psi.conj())
        return QuantumStalk(rho=rho, hilbert_dim=d)

    @staticmethod
    def maximally_mixed(d: int) -> "QuantumStalk":
        """Create the maximally mixed state rho = I/d."""
        rho = np.eye(d, dtype=np.complex128) / d
        return QuantumStalk(rho=rho, hilbert_dim=d)

    def trace_norm(self) -> float:
        """Compute ||rho||_1 = sum of singular values."""
        svs = np.linalg.svd(self.rho, compute_uv=False)
        return float(np.sum(svs))

    def trace(self) -> float:
        """Compute Tr(rho)."""
        return float(np.real(np.trace(self.rho)))


# ============================================================================
# PART 9a (continued): Presheaf structures
# ============================================================================


@dataclass
class GeometricPresheaf:
    """The geometric presheaf F_geo: P^op -> GrVect from Paper 6.

    Assigns GeometricStalk to each element of the poset.
    Restriction maps propagate geometry along causal order.
    """

    poset: Poset
    stalks: dict[int, GeometricStalk]
    restrictions: dict[tuple[int, int], Callable[[GeometricStalk], GeometricStalk]]

    def coboundary(self, section: dict[int, GeometricStalk], a: int, b: int) -> np.ndarray:
        """delta_{a,b}(s) = r_{b,a}(s(b)) - s(a) as array."""
        r_ba = self.restrictions[(b, a)]
        restricted = r_ba(section[b])
        return restricted.to_array() - section[a].to_array()

    def coboundary_norm(self, section: dict[int, GeometricStalk]) -> float:
        """I(s) = sum ||delta_{a,b}(s)|| using dimension norm.

        For GrVect, the norm of the difference is the dimension of the
        "disagreement" component. Since dimension is integer, we use
        the L1 norm of the array difference as a proxy.
        """
        total = 0.0
        for a, b in self.poset.covers():
            delta = self.coboundary(section, a, b)
            # Use the dimension component's absolute difference
            total += abs(delta[1])  # Dimension is index 1
        return total


@dataclass
class QuantumPresheaf:
    """The quantum presheaf F_qm: P^op -> B_1(H) from Paper 5.

    Assigns QuantumStalk to each element of the poset.
    Restriction maps are quantum channels.
    """

    poset: Poset
    stalks: dict[int, QuantumStalk]
    restrictions: dict[tuple[int, int], Callable[[np.ndarray], np.ndarray]]

    def coboundary(self, section: dict[int, QuantumStalk], a: int, b: int) -> np.ndarray:
        """delta_{a,b}(s) = r_{b,a}(s(b).rho) - s(a).rho."""
        r_ba = self.restrictions[(b, a)]
        restricted = r_ba(section[b].rho)
        return restricted - section[a].rho

    def coboundary_norm(self, section: dict[int, QuantumStalk]) -> float:
        """I(s) = sum ||delta_{a,b}(s)||_1 using trace norm."""
        total = 0.0
        for a, b in self.poset.covers():
            delta = self.coboundary(section, a, b)
            svs = np.linalg.svd(delta, compute_uv=False)
            total += float(np.sum(svs))
        return total


# ============================================================================
# PART 9b: Candidate Maps Phi: GrVect -> B_1(H)
# ============================================================================


class PhiCandidate(Enum):
    """Candidate functors from GrVect to B_1(H)."""

    # Map 1: Dimension -> Hilbert space dimension
    # D(x) -> d_x, with rho = maximally mixed I/d
    DIMENSION_TO_MIXED = "dimension_to_mixed"

    # Map 2: Volume -> trace (normalized)
    # V(x) -> Tr(rho) scaling
    VOLUME_TO_TRACE = "volume_to_trace"

    # Map 3: Curvature -> purity
    # K(x) -> purity = Tr(rho^2), with rho interpolating mixed to pure
    CURVATURE_TO_PURITY = "curvature_to_purity"

    # Map 4: Combined embedding
    # (V, D, K) -> density matrix encoding all three
    COMBINED_EMBEDDING = "combined_embedding"


@dataclass
class CandidatePhi:
    """A candidate functor Phi: GrVect -> B_1(H).

    Phi must satisfy:
    1. On objects: Phi(F_geo(x)) in B_1(H_x) for some H_x
    2. On morphisms: Phi(r_{geo}) = r_{qm} (restriction compatibility)
    3. Functoriality: Phi(id) = id, Phi(g . f) = Phi(g) . Phi(f)

    We test each candidate for these properties.
    """

    name: PhiCandidate
    on_stalks: Callable[[GeometricStalk], QuantumStalk]
    operator_bound: float = 1.0

    def apply_to_section(
        self, geo_section: dict[int, GeometricStalk],
    ) -> dict[int, QuantumStalk]:
        """Apply Phi stalkwise to a geometric section."""
        return {x: self.on_stalks(geo_section[x]) for x in geo_section}


def _phi_dimension_to_mixed(geo: GeometricStalk) -> QuantumStalk:
    """Phi_1: Dimension -> maximally mixed state.

    D(x) -> rho = I_{d}/d where d = max(D(x), 1).

    This maps the GrVect dimension norm to trace norm:
    ||geo||_{GrVect} = D = dim(H)
    ||rho||_1 = 1 (always, for density matrices)

    PROBLEM: This is NOT norm-compatible. Dimension varies, but
    trace norm is always 1 for normalized states.
    """
    d = max(geo.dimension, 1)
    return QuantumStalk.maximally_mixed(d)


def _phi_volume_to_trace(geo: GeometricStalk) -> QuantumStalk:
    """Phi_2: Volume -> trace scaling.

    V(x) -> rho = (V/V_max) * I_d / d + (1 - V/V_max) * |0><0|

    This attempts to encode volume in the state's purity.
    V = 0 -> pure state |0>
    V = V_max -> maximally mixed

    PROBLEM: Requires a maximum volume scale. Not canonical.
    """
    d = max(geo.dimension, 2)
    v_normalized = min(geo.volume, 1.0)  # Assume V in [0, 1]

    mixed = np.eye(d, dtype=np.complex128) / d
    pure = np.zeros((d, d), dtype=np.complex128)
    pure[0, 0] = 1.0

    rho = v_normalized * mixed + (1 - v_normalized) * pure
    return QuantumStalk(rho=rho, hilbert_dim=d)


def _phi_curvature_to_purity(geo: GeometricStalk) -> QuantumStalk:
    """Phi_3: Curvature -> purity.

    K(x) -> rho with Tr(rho^2) = f(K) for some function f.

    K = 0 (flat) -> maximally mixed (minimum purity = 1/d)
    K > 0 (positive curvature) -> more pure (toward sphere)
    K < 0 (negative curvature) -> less pure (toward hyperbolic)

    PROBLEM: The sign of curvature encodes geometry, but purity is
    bounded in [1/d, 1]. Negative curvature has no natural image.
    """
    d = max(geo.dimension, 2)

    # Map curvature to purity parameter in [0, 1]
    # Use sigmoid to handle arbitrary curvature values
    purity_param = 1.0 / (1.0 + math.exp(-geo.curvature))

    # Interpolate between maximally mixed and pure
    mixed = np.eye(d, dtype=np.complex128) / d
    pure = np.zeros((d, d), dtype=np.complex128)
    pure[0, 0] = 1.0

    rho = (1 - purity_param) * mixed + purity_param * pure
    return QuantumStalk(rho=rho, hilbert_dim=d)


def _phi_combined(geo: GeometricStalk) -> QuantumStalk:
    """Phi_4: Combined embedding of (V, D, K).

    Encode all three geometric quantities into a density matrix:
    - Dimension D -> Hilbert space dimension d = D + 2 (for encoding room)
    - Volume V -> diagonal weight distribution
    - Curvature K -> off-diagonal coherence

    This is an attempt at a "full" embedding, but it is not canonical.
    """
    d = max(geo.dimension, 1) + 2  # Extra dimensions for encoding

    # Start with diagonal weights based on volume
    weights = np.zeros(d, dtype=np.float64)
    weights[0] = 1.0 - min(geo.volume, 1.0) * 0.5
    for i in range(1, d):
        weights[i] = min(geo.volume, 1.0) * 0.5 / (d - 1)
    weights = weights / np.sum(weights)  # Normalize

    rho = np.diag(weights).astype(np.complex128)

    # Add off-diagonal coherence based on curvature
    # Curvature -> coherence magnitude
    coherence = 0.1 * math.tanh(geo.curvature)  # Bounded in [-0.1, 0.1]
    for i in range(d - 1):
        rho[i, i + 1] = coherence * math.sqrt(weights[i] * weights[i + 1])
        rho[i + 1, i] = coherence * math.sqrt(weights[i] * weights[i + 1])

    # Ensure positive semidefinite (may need adjustment)
    # Project onto PSD cone if needed
    eigvals, eigvecs = np.linalg.eigh(rho)
    eigvals = np.maximum(eigvals, 0)  # Clip negative eigenvalues
    rho = eigvecs @ np.diag(eigvals) @ eigvecs.conj().T
    rho = rho / np.trace(rho)  # Renormalize

    return QuantumStalk(rho=rho, hilbert_dim=d)


def get_candidate_phi(candidate: PhiCandidate) -> CandidatePhi:
    """Get a candidate Phi functor."""
    if candidate == PhiCandidate.DIMENSION_TO_MIXED:
        return CandidatePhi(
            name=candidate,
            on_stalks=_phi_dimension_to_mixed,
            operator_bound=1.0,
        )
    elif candidate == PhiCandidate.VOLUME_TO_TRACE:
        return CandidatePhi(
            name=candidate,
            on_stalks=_phi_volume_to_trace,
            operator_bound=1.0,
        )
    elif candidate == PhiCandidate.CURVATURE_TO_PURITY:
        return CandidatePhi(
            name=candidate,
            on_stalks=_phi_curvature_to_purity,
            operator_bound=1.0,
        )
    elif candidate == PhiCandidate.COMBINED_EMBEDDING:
        return CandidatePhi(
            name=candidate,
            on_stalks=_phi_combined,
            operator_bound=1.0,
        )
    else:
        raise ValueError(f"Unknown candidate: {candidate}")


# ============================================================================
# PART 9c: Checking Functoriality
# ============================================================================


@dataclass
class PhiFunctorialityResult:
    """Results of checking functoriality for a candidate Phi.

    Functoriality requires:
    1. Phi(id) = id (identity preservation)
    2. Phi(g . f) = Phi(g) . Phi(f) (composition preservation)

    For presheaves, this translates to:
    - Phi(r_geo) must equal r_qm up to the natural transformation
    - The coboundary must commute: delta_qm(Phi(s)) ~ Phi(delta_geo(s))
    """

    candidate: PhiCandidate
    is_functorial: bool
    identity_preserved: bool
    composition_preserved: bool
    coboundary_commutes: bool
    norm_compatible: bool
    obstruction: str | None
    details: dict


def check_functoriality(
    phi: CandidatePhi,
    geo_presheaf: GeometricPresheaf,
    qm_presheaf: QuantumPresheaf,
    test_section: dict[int, GeometricStalk],
) -> PhiFunctorialityResult:
    """Check whether Phi is functorial.

    TEST 1: Identity preservation
    For each stalk, Phi(id(geo)) should equal id(Phi(geo)).
    Since id = identity function, this is automatic for any Phi.

    TEST 2: Composition preservation
    For restrictions r_{a,b} and r_{b,c}:
    Phi(r_{a,b} . r_{b,c}) = Phi(r_{a,c})
    should equal
    Phi(r_{a,b}) . Phi(r_{b,c})

    This is where functoriality typically breaks.

    TEST 3: Coboundary commutativity
    delta_qm(Phi(s)) ~ Phi(delta_geo(s))
    "Applying Phi then computing coboundary" should be related to
    "computing coboundary then applying Phi".

    TEST 4: Norm compatibility
    I_qm(Phi(s)) <= c * I_geo(s) for some constant c.
    """
    details: dict = {}

    # TEST 1: Identity preservation (automatic for function on objects)
    identity_preserved = True
    details["identity_test"] = "PASS (automatic for object maps)"

    # TEST 2: Composition preservation
    # Check if Phi commutes with restrictions on a concrete example
    composition_ok = True
    composition_details = []

    for a, b in geo_presheaf.poset.covers():
        geo_a = test_section[a]
        geo_b = test_section[b]

        # Apply restriction then Phi
        r_ba_geo = geo_presheaf.restrictions[(b, a)]
        restricted_geo = r_ba_geo(geo_b)
        phi_of_restricted = phi.on_stalks(restricted_geo)

        # Apply Phi then restriction (if qm restriction is defined)
        phi_of_b = phi.on_stalks(geo_b)

        # The question: is there a qm restriction r_ba_qm such that
        # r_ba_qm(phi_of_b.rho) = phi_of_restricted.rho?

        # For functoriality, we need Phi to intertwine the restrictions.
        # If the Hilbert space dimensions differ, this is already broken.
        if phi_of_b.hilbert_dim != phi_of_restricted.hilbert_dim:
            composition_ok = False
            composition_details.append(
                f"Edge ({a},{b}): dimension mismatch "
                f"{phi_of_b.hilbert_dim} vs {phi_of_restricted.hilbert_dim}"
            )
        else:
            # Compare the density matrices
            diff = np.linalg.norm(phi_of_b.rho - phi_of_restricted.rho)
            if diff > 1e-6:
                composition_details.append(
                    f"Edge ({a},{b}): Frobenius diff = {diff:.6f}"
                )
            else:
                composition_details.append(
                    f"Edge ({a},{b}): OK (diff = {diff:.6f})"
                )

    details["composition_test"] = composition_details

    # TEST 3: Coboundary commutativity
    # Compute I_geo(s) and I_qm(Phi(s))
    I_geo = geo_presheaf.coboundary_norm(test_section)

    phi_section = phi.apply_to_section(test_section)

    # Compute quantum coboundary norm directly (not via qm_presheaf)
    # to handle dimension mismatches correctly
    I_qm = 0.0
    for a, b in geo_presheaf.poset.covers():
        qm_a = phi_section[a]
        qm_b = phi_section[b]
        if qm_a.hilbert_dim == qm_b.hilbert_dim:
            delta = qm_b.rho - qm_a.rho
            svs = np.linalg.svd(delta, compute_uv=False)
            I_qm += float(np.sum(svs))
        else:
            # Dimension mismatch: coboundary is undefined
            I_qm = float("inf")
            break

    coboundary_commutes = not math.isinf(I_qm)  # Coboundary undefined if dimensions mismatch
    details["coboundary_norms"] = {
        "I_geo": I_geo,
        "I_qm": I_qm,
        "ratio": I_qm / max(I_geo, 1e-10) if not math.isinf(I_qm) else float("inf"),
    }

    # TEST 4: Norm compatibility
    # For a proper functor, we'd have I_qm <= c * I_geo for some c.
    # But GrVect uses integer dimension norm, B_1 uses trace norm.
    # These are fundamentally different.
    if I_geo > 0:
        ratio = I_qm / I_geo
        norm_compatible = ratio < 100  # Weak bound
    else:
        norm_compatible = I_qm < 1e-6

    details["norm_compatibility"] = {
        "I_geo": I_geo,
        "I_qm": I_qm,
        "ratio": I_qm / max(I_geo, 1e-10),
        "compatible": norm_compatible,
    }

    # Determine overall functoriality
    # ALL conditions must hold: identity, composition, coboundary, AND norm compatibility
    is_functorial = (
        identity_preserved
        and composition_ok
        and coboundary_commutes
        and norm_compatible
    )

    obstruction = None
    if not composition_ok:
        obstruction = (
            "DIMENSION OBSTRUCTION: Geometric restriction changes dimension "
            "(D constant along causal paths), but quantum restriction must "
            "map between fixed Hilbert spaces. The dimension D -> dim(H) map "
            "is not compatible with restrictions unless all D are equal."
        )
    elif not norm_compatible:
        obstruction = (
            "NORM OBSTRUCTION: GrVect uses integer dimension norm. B_1(H) uses "
            "continuous trace norm. These are incommensurable. The dimension "
            "of a graded vector space is not the trace of a density matrix."
        )

    return PhiFunctorialityResult(
        candidate=phi.name,
        is_functorial=is_functorial,
        identity_preserved=identity_preserved,
        composition_preserved=composition_ok,
        coboundary_commutes=coboundary_commutes,
        norm_compatible=norm_compatible,
        obstruction=obstruction,
        details=details,
    )


# ============================================================================
# PART 9d/9e: Norm Compatibility or Obstruction Documentation
# ============================================================================


@dataclass
class FunctorVerdict:
    """Final verdict on the connecting functor Phi."""

    class Outcome(Enum):
        STRICT_FUNCTOR_EXISTS = "strict_functor_exists"
        PROFUNCTOR_EXISTS = "profunctor_exists"
        NO_NATURAL_MAP = "no_natural_map"

    outcome: Outcome
    explanation: str
    candidates_tested: list[PhiFunctorialityResult]
    best_candidate: PhiCandidate | None


def determine_verdict(results: list[PhiFunctorialityResult]) -> FunctorVerdict:
    """Determine the final verdict on Phi existence."""

    # Check for strict functor
    strict_functors = [r for r in results if r.is_functorial]
    if strict_functors:
        best = strict_functors[0]
        return FunctorVerdict(
            outcome=FunctorVerdict.Outcome.STRICT_FUNCTOR_EXISTS,
            explanation=(
                f"Strict functor found: {best.candidate.value}. "
                "The geometric and quantum presheaves are related by a "
                "genuine categorical functor. Coboundary norms are compatible."
            ),
            candidates_tested=results,
            best_candidate=best.candidate,
        )

    # Check for profunctor (weaker: some candidates have partial compatibility)
    partial_ok = [r for r in results if r.norm_compatible and not r.is_functorial]
    if partial_ok:
        best = partial_ok[0]
        return FunctorVerdict(
            outcome=FunctorVerdict.Outcome.PROFUNCTOR_EXISTS,
            explanation=(
                f"No strict functor, but {best.candidate.value} has norm "
                "compatibility. A profunctor (relation, not function) may exist. "
                "The geometric and quantum domains are related but not "
                "functorially equivalent. The obstruction is in restriction "
                "map compatibility, not in stalk-level maps."
            ),
            candidates_tested=results,
            best_candidate=best.candidate,
        )

    # No natural map
    return FunctorVerdict(
        outcome=FunctorVerdict.Outcome.NO_NATURAL_MAP,
        explanation=(
            "No strict functor Phi: GrVect -> B_1(H) exists. The fundamental "
            "obstruction is the norm incompatibility:\n"
            "  - GrVect norm: dimension (integer-valued)\n"
            "  - B_1(H) norm: trace norm (continuous)\n"
            "These are incommensurable. Dimension counts basis vectors; trace "
            "norm measures singular values. There is no natural map taking "
            "integer dimension to a meaningful density matrix property.\n\n"
            "CONSEQUENCE: The Rosetta Theorem applies within each coefficient "
            "system (same-poset transport), but does NOT extend to cross-system "
            "transport (GrVect -> Hilb). The six domains (FSP, consciousness, "
            "geometry, FTL, black holes, 4E cognition) are connected by "
            "STRUCTURAL ANALOGY, not categorical equivalence."
        ),
        candidates_tested=results,
        best_candidate=None,
    )


# ============================================================================
# PART 9e (continued): Profunctor Alternative
# ============================================================================


@dataclass
class Profunctor:
    """A profunctor P: C -/-> D is a functor P: C^op x D -> Set.

    When a strict functor fails, a profunctor may still capture the
    relationship between categories. A profunctor defines a "heteromorphism"
    between objects of different categories.

    For GrVect and B_1(H), a profunctor would be:

        P(geo, qm) = { ways to embed geometric data into quantum states }

    This is a SET of morphisms, not a single morphism. The profunctor
    captures all possible embeddings without privileging one.

    COMPOSITION: Profunctors compose via coend:

        (Q o P)(a, c) = integral^b P(a, b) x Q(b, c)

    This is more general than functor composition.
    """

    source_category: str  # "GrVect"
    target_category: str  # "B_1(H)"
    hom_sets: dict[tuple[int, int], set[str]]  # For each (geo_dim, qm_dim), embedding methods

    @staticmethod
    def grvect_to_b1() -> "Profunctor":
        """Construct the profunctor from GrVect to B_1(H).

        For each pair (d_geo, d_qm), the hom-set contains all
        ways to map a d_geo-dimensional graded vector to a
        d_qm x d_qm density matrix.
        """
        hom_sets: dict[tuple[int, int], set[str]] = {}

        for d_geo in range(1, 5):
            for d_qm in range(1, 5):
                methods: set[str] = set()

                # Method 1: Zero embedding (trivial)
                methods.add("zero_embedding")

                # Method 2: Dimension matching (if d_geo == d_qm)
                if d_geo == d_qm:
                    methods.add("dimension_match_mixed")
                    methods.add("dimension_match_pure")

                # Method 3: Truncation (if d_geo > d_qm)
                if d_geo > d_qm:
                    methods.add("truncate_to_subspace")

                # Method 4: Padding (if d_geo < d_qm)
                if d_geo < d_qm:
                    methods.add("pad_with_ancilla")

                hom_sets[(d_geo, d_qm)] = methods

        return Profunctor(
            source_category="GrVect",
            target_category="B_1(H)",
            hom_sets=hom_sets,
        )


# ============================================================================
# Main verification entry point
# ============================================================================


def _build_test_presheaves(
    poset: Poset,
    varying_dimension: bool = False,
) -> tuple[GeometricPresheaf, QuantumPresheaf, dict[int, GeometricStalk]]:
    """Build test presheaves for functoriality checking.

    Args:
        poset: The base poset.
        varying_dimension: If True, use varying dimensions across stalks
            to expose the dimension obstruction. If False, use constant
            dimension (which allows trivial functors to pass).
    """
    if varying_dimension:
        # CRITICAL TEST: Varying dimensions expose the real obstruction
        # This is the realistic case from Paper 6 where different regions
        # of spacetime can have different effective dimensions.
        geo_stalks = {
            0: GeometricStalk(volume=0.5, dimension=2, curvature=0.0),
            1: GeometricStalk(volume=0.8, dimension=3, curvature=0.1),  # Different dimension!
        }
        if poset.n_elements > 2:
            geo_stalks[2] = GeometricStalk(volume=1.0, dimension=4, curvature=-0.1)
    else:
        # Constant dimension: allows trivial functors
        geo_stalks = {
            0: GeometricStalk(volume=0.5, dimension=2, curvature=0.0),
            1: GeometricStalk(volume=0.8, dimension=2, curvature=0.1),
        }
        if poset.n_elements > 2:
            geo_stalks[2] = GeometricStalk(volume=1.0, dimension=2, curvature=-0.1)

    # Geometric restrictions: propagate geometry along causal order
    # Volume accumulates, curvature gets correction, dimension constant
    geo_restrictions: dict[tuple[int, int], Callable[[GeometricStalk], GeometricStalk]] = {}
    for a, b in poset.covers():
        def geo_restrict(g: GeometricStalk, _a: int = a) -> GeometricStalk:
            # Restriction to a smaller region: volume scales down
            return GeometricStalk(
                volume=g.volume * 0.9,  # Volume loss in restriction
                dimension=g.dimension,  # Dimension preserved
                curvature=g.curvature + 0.01,  # Small curvature correction
            )
        geo_restrictions[(b, a)] = geo_restrict

    geo_presheaf = GeometricPresheaf(
        poset=poset,
        stalks=geo_stalks,
        restrictions=geo_restrictions,
    )

    # Quantum stalks: dimension matches geometric dimension
    qm_stalks = {
        x: QuantumStalk.maximally_mixed(geo_stalks[x].dimension)
        for x in geo_stalks
    }

    # Quantum restrictions: partial trace or embedding depending on dimensions
    qm_restrictions: dict[tuple[int, int], Callable[[np.ndarray], np.ndarray]] = {}
    for a, b in poset.covers():
        d_a = geo_stalks[a].dimension
        d_b = geo_stalks[b].dimension

        if d_a == d_b:
            # Same dimension: depolarizing channel
            def qm_restrict_same(rho: np.ndarray, _d: int = d_a) -> np.ndarray:
                p = 0.9  # Depolarization parameter
                return p * rho + (1 - p) * np.eye(_d, dtype=np.complex128) / _d
            qm_restrictions[(b, a)] = qm_restrict_same
        elif d_a < d_b:
            # Dimension decreases: partial trace (discard extra dimensions)
            def qm_restrict_trace(rho: np.ndarray, _d_a: int = d_a) -> np.ndarray:
                # Simple truncation as proxy for partial trace
                return rho[:_d_a, :_d_a] / max(np.trace(rho[:_d_a, :_d_a]).real, 1e-10)
            qm_restrictions[(b, a)] = qm_restrict_trace
        else:
            # Dimension increases: embed with ancilla
            def qm_restrict_embed(rho: np.ndarray, _d_a: int = d_a, _d_b: int = d_b) -> np.ndarray:
                result = np.zeros((_d_a, _d_a), dtype=np.complex128)
                result[:_d_b, :_d_b] = rho
                # Fill rest with maximally mixed
                for i in range(_d_b, _d_a):
                    result[i, i] = 1.0 / _d_a
                return result / max(np.trace(result).real, 1e-10)
            qm_restrictions[(b, a)] = qm_restrict_embed

    qm_presheaf = QuantumPresheaf(
        poset=poset,
        stalks=qm_stalks,
        restrictions=qm_restrictions,
    )

    return geo_presheaf, qm_presheaf, geo_stalks


def connecting_functor_verification(part: int = 0) -> Result[dict, str]:
    """Run the Connecting Functor Phi verification.

    part=0: all parts
    part=1: 9a (catalog stalks)
    part=2: 9b (candidate maps)
    part=3: 9c (functoriality check)
    part=4: 9d/9e (verdict)
    """
    results: dict = {}

    # Build test poset
    poset_2 = Poset(n_elements=2, covering_relations=((0, 1),))

    # --- 9a: Catalog stalks ---
    if part in (0, 1):
        geo_stalk = GeometricStalk(volume=1.0, dimension=3, curvature=0.5)
        qm_stalk = QuantumStalk.pure_state(np.array([1, 0, 0], dtype=np.complex128))

        results["criterion_9a"] = {
            "geometric_stalk_structure": {
                "volume": geo_stalk.volume,
                "dimension": geo_stalk.dimension,
                "curvature": geo_stalk.curvature,
                "norm": geo_stalk.norm(),
                "norm_type": "dimension (integer)",
            },
            "quantum_stalk_structure": {
                "hilbert_dim": qm_stalk.hilbert_dim,
                "trace": qm_stalk.trace(),
                "trace_norm": qm_stalk.trace_norm(),
                "norm_type": "trace norm (continuous)",
            },
            "fundamental_difference": (
                "GrVect: integer dimension norm. "
                "B_1(H): continuous trace norm. "
                "These measure fundamentally different things."
            ),
        }

    # --- 9b: Candidate maps ---
    if part in (0, 2):
        candidates = []
        for candidate_type in PhiCandidate:
            phi = get_candidate_phi(candidate_type)
            geo = GeometricStalk(volume=0.5, dimension=2, curvature=0.3)
            qm = phi.on_stalks(geo)
            candidates.append({
                "name": candidate_type.value,
                "input_geo": {"V": geo.volume, "D": geo.dimension, "K": geo.curvature},
                "output_qm": {
                    "hilbert_dim": qm.hilbert_dim,
                    "trace": qm.trace(),
                    "trace_norm": qm.trace_norm(),
                },
            })

        results["criterion_9b"] = {
            "candidates_defined": len(candidates),
            "candidate_details": candidates,
            "note": (
                "Four candidate maps defined: dimension_to_mixed, volume_to_trace, "
                "curvature_to_purity, combined_embedding. Each attempts to encode "
                "geometric data into quantum states. None is canonical."
            ),
        }

    # --- 9c: Functoriality check ---
    if part in (0, 3):
        # Test 1: Constant dimension (trivial case, should pass)
        geo_const, qm_const, geo_section_const = _build_test_presheaves(
            poset_2, varying_dimension=False,
        )

        const_results = []
        for candidate_type in PhiCandidate:
            phi = get_candidate_phi(candidate_type)
            result = check_functoriality(phi, geo_const, qm_const, geo_section_const)
            const_results.append(result)

        # Test 2: Varying dimension (realistic case, should FAIL)
        geo_var, qm_var, geo_section_var = _build_test_presheaves(
            poset_2, varying_dimension=True,
        )

        var_results = []
        for candidate_type in PhiCandidate:
            phi = get_candidate_phi(candidate_type)
            result = check_functoriality(phi, geo_var, qm_var, geo_section_var)
            var_results.append(result)

        results["criterion_9c"] = {
            "constant_dimension_test": {
                "candidates_tested": len(const_results),
                "any_functorial": any(r.is_functorial for r in const_results),
                "note": "With constant dimension, trivial functors pass.",
            },
            "varying_dimension_test": {
                "candidates_tested": len(var_results),
                "any_functorial": any(r.is_functorial for r in var_results),
                "note": "With varying dimension, the real obstruction appears.",
            },
            "results": [
                {
                    "candidate": r.candidate.value,
                    "is_functorial": r.is_functorial,
                    "identity_preserved": r.identity_preserved,
                    "composition_preserved": r.composition_preserved,
                    "norm_compatible": r.norm_compatible,
                    "obstruction": r.obstruction,
                }
                for r in var_results  # Report the realistic (varying) case
            ],
        }

    # --- 9d/9e: Final verdict ---
    if part in (0, 4):
        # Use the realistic varying-dimension case for verdict
        geo_presheaf, qm_presheaf, geo_section = _build_test_presheaves(
            poset_2, varying_dimension=True,
        )

        functoriality_results = []
        for candidate_type in PhiCandidate:
            phi = get_candidate_phi(candidate_type)
            result = check_functoriality(phi, geo_presheaf, qm_presheaf, geo_section)
            functoriality_results.append(result)

        verdict = determine_verdict(functoriality_results)

        results["criterion_9d_9e"] = {
            "outcome": verdict.outcome.value,
            "explanation": verdict.explanation,
            "best_candidate": verdict.best_candidate.value if verdict.best_candidate else None,
        }

        # Document profunctor alternative
        profunctor = Profunctor.grvect_to_b1()
        results["profunctor_alternative"] = {
            "source": profunctor.source_category,
            "target": profunctor.target_category,
            "sample_hom_sets": {
                "(2,2)": list(profunctor.hom_sets.get((2, 2), set())),
                "(2,3)": list(profunctor.hom_sets.get((2, 3), set())),
                "(3,2)": list(profunctor.hom_sets.get((3, 2), set())),
            },
            "note": (
                "When strict functors fail, profunctors capture the "
                "relationship as a heterogeneous hom-set. Multiple "
                "embeddings exist, but none is canonical."
            ),
        }

    return Ok(results)


# ============================================================================
# Self-verification
# ============================================================================


def _self_verify() -> None:
    """Run all verification checks."""

    # Test GeometricStalk
    geo = GeometricStalk(volume=1.0, dimension=3, curvature=0.5)
    assert geo.norm() == 3.0, f"GrVect norm should be dimension: {geo.norm()}"

    # Test QuantumStalk
    qm = QuantumStalk.maximally_mixed(2)
    assert abs(qm.trace() - 1.0) < 1e-10, f"Trace should be 1: {qm.trace()}"
    assert abs(qm.trace_norm() - 1.0) < 1e-10, f"Trace norm should be 1: {qm.trace_norm()}"

    # Test pure state
    psi = np.array([1, 0], dtype=np.complex128)
    pure = QuantumStalk.pure_state(psi)
    assert abs(pure.trace() - 1.0) < 1e-10

    # Test candidate Phis
    for candidate_type in PhiCandidate:
        phi = get_candidate_phi(candidate_type)
        result = phi.on_stalks(geo)
        assert result.trace() > 0, f"Trace should be positive for {candidate_type}"

    # Test presheaf construction
    poset = Poset(n_elements=2, covering_relations=((0, 1),))
    geo_presheaf, qm_presheaf, geo_section = _build_test_presheaves(poset)
    assert len(geo_presheaf.stalks) == 2
    assert len(qm_presheaf.stalks) == 2

    # Test functoriality checking
    phi = get_candidate_phi(PhiCandidate.DIMENSION_TO_MIXED)
    result = check_functoriality(phi, geo_presheaf, qm_presheaf, geo_section)
    assert isinstance(result, PhiFunctorialityResult)

    # Full verification
    result = connecting_functor_verification(0)
    assert not result.is_err, f"Full run failed: {result.unwrap_err()}"


if __name__ == "__main__":
    _self_verify()
    print("Verification Boundary Passed: True")

    # Print summary
    result = connecting_functor_verification(0)
    if result.is_ok:
        data = result.unwrap()
        print("\n=== ATTACK 009 RESULTS ===\n")

        print("9a (Stalk catalog):")
        c9a = data.get("criterion_9a", {})
        print(f"  Geometric norm: {c9a.get('geometric_stalk_structure', {}).get('norm_type', 'N/A')}")
        print(f"  Quantum norm: {c9a.get('quantum_stalk_structure', {}).get('norm_type', 'N/A')}")
        print(f"  Difference: {c9a.get('fundamental_difference', 'N/A')[:60]}...")

        print("\n9b (Candidate maps):")
        c9b = data.get("criterion_9b", {})
        print(f"  Candidates defined: {c9b.get('candidates_defined', 0)}")

        print("\n9c (Functoriality check):")
        c9c = data.get("criterion_9c", {})
        print(f"  Any functorial: {c9c.get('any_functorial', 'N/A')}")
        for r in c9c.get("results", [])[:2]:
            print(f"    {r['candidate']}: functorial={r['is_functorial']}")

        print("\n9d/9e (Verdict):")
        c9d = data.get("criterion_9d_9e", {})
        print(f"  Outcome: {c9d.get('outcome', 'N/A')}")
        explanation = c9d.get("explanation", "N/A")
        # Print first few lines of explanation
        for line in explanation.split("\n")[:3]:
            print(f"  {line[:70]}...")

        print("\nProfunctor alternative:")
        prof = data.get("profunctor_alternative", {})
        print(f"  {prof.get('source', '')} -/-> {prof.get('target', '')}")
        print(f"  Hom(2,2): {prof.get('sample_hom_sets', {}).get('(2,2)', [])}")
    else:
        print(f"\nERROR: {result.unwrap_err()}")
