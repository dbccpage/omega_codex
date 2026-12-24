"""CODA-FOC-CHECK-01 Cech contextual-obstruction gate (spine §2.1, L103-119).

Finite computable shadow of the Contextual Refusal Move. Given a finite declared
trace cover ``U = {U_i}`` with local exact-repair sections ``s_i in F(U_i)`` and
the nerve coboundary maps of the *adjustment subsheaf* ``F'``, this gate replays
the overlap discrepancy 1-cochain and decides its Cech class
``[delta-check] in Cech H^1(U, F)`` by EXACT rational linear algebra.

Terminals (typed evidence / Refusal -- never authority):

* ``LocalInvalid``         -- a required patch has no valid local section
                              (precondition failure, checked before cohomology).
* ``ContextualObstruction``-- local sections exist, but the replayed Cech class
                              is nonzero. This is the terminal contextual-refusal
                              move: rewrite the dependency graph or refuse.
                              Local arithmetic tweaks are not a global repair.
* consistent (``CechConsistent``) -- the class is zero; a global section exists,
                              and the witness ``t`` (with ``delta0 t = z``) plus
                              the glued global section ``s_i - t_i`` are returned.

Firewall: a positive-Phi_1-mass claim about the obstruction is NOT asserted here
(spine L116-118: that needs the separate faithful-comparison witness). This gate
classifies the class as zero / nonzero only.

The finite shadow used here is the standard *constant-sheaf simplicial* model:
``z_{ij} = s_i - s_j`` is a cochain in the adjustment subsheaf ``F'``, and we test
whether ``z in im(delta0_{F'})``. The ``s_i`` themselves are not ``F'``-sections,
so the class can be genuinely nonzero (the Sha-shaped local->global gap, spine §5).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import List, Optional, Sequence

try:
    from omega_homology.qmatrix import QMatrix
    from omega_homology.exact_solve import solve
    from omega_types.refusal import Refusal, Result
except ImportError:  # pragma: no cover - layout fallback
    from omega_homology.qmatrix import QMatrix  # type: ignore[no-redef]
    from omega_homology.exact_solve import solve  # type: ignore[no-redef]
    from omega_types.refusal import Refusal, Result  # type: ignore[no-redef]


@dataclass(frozen=True)
class LocalSection:
    """A candidate local section ``s_i in F(U_i)`` over one patch.

    ``valid=False`` (or a ``None`` ``value``) marks a required patch that has no
    valid local exact-repair section -> ``LocalInvalid`` precondition failure.
    """

    patch: int
    value: Optional[List[Fraction]] = None
    valid: bool = True


@dataclass(frozen=True)
class CechConsistent:
    """Evidence: the replayed Cech class is zero; a global section exists."""

    klass: str = field(default="zero", init=False)
    # witness t with delta0 t = z (per-patch 0-cochain), and the glued section.
    witness_t: List[Fraction] = field(default_factory=list)
    glued_global: List[List[Fraction]] = field(default_factory=list)
    is_auth: bool = field(default=False, init=False)


def _to_fractions(v: Sequence) -> List[Fraction]:
    return [Fraction(x) for x in v]


def cech_gate(
    sections: Sequence[LocalSection],
    delta0: QMatrix,
    delta1: QMatrix,
    overlap_discrepancy: Sequence,
) -> Result[CechConsistent]:
    """Replay the CODA-FOC-CHECK-01 Cech contextual-obstruction gate.

    Parameters
    ----------
    sections:
        Local sections ``s_i`` over the cover patches. Used only for the
        ``LocalInvalid`` precondition and to glue the global section on success.
    delta0:
        Nerve coboundary ``delta0_{F'} : C^0(F') -> C^1(F')`` of the adjustment
        subsheaf, shape ``(n_overlaps, n_patches)``. ``z in im(delta0)`` is the
        exact coboundary test for ``[delta-check] = 0``.
    delta1:
        Nerve coboundary ``delta1_{F'} : C^1 -> C^2``, shape
        ``(n_triple_overlaps, n_overlaps)``. Used to verify ``z`` is a cocycle.
    overlap_discrepancy:
        The replayed 1-cochain ``z`` on overlaps (``z_{ij}`` per overlap edge).

    Returns
    -------
    ``CechConsistent`` on a zero class, or a typed ``Refusal`` whose ``reason``
    is one of ``LocalInvalid`` / ``ContextualObstruction`` / a malformed-input
    refusal (non-cocycle / dimension mismatch).
    """
    # --- LocalInvalid precondition (checked before any cohomology) ----------
    for s in sections:
        if not s.valid or s.value is None:
            return Refusal(
                reason="LocalInvalid",
                details={
                    "patch": s.patch,
                    "note": "required patch has no valid local exact-repair section",
                },
            )

    z = _to_fractions(overlap_discrepancy)

    # --- dimension sanity ---------------------------------------------------
    if delta0.rows != len(z):
        return Refusal(
            reason="CechGateMalformed",
            details={
                "note": "overlap_discrepancy length != delta0 rows (C^1 dim)",
                "z_len": len(z),
                "delta0_rows": delta0.rows,
            },
        )
    if delta1.cols != len(z):
        return Refusal(
            reason="CechGateMalformed",
            details={
                "note": "delta1 cols != C^1 dim",
                "z_len": len(z),
                "delta1_cols": delta1.cols,
            },
        )

    # --- z must be a cocycle: delta1 z = 0 (else malformed, not a terminal) --
    z_col = QMatrix(len(z), 1, [[zi] for zi in z])
    if delta1.rows > 0:
        d1z = delta1.matmul(z_col)
        if not d1z.is_zero():
            return Refusal(
                reason="CechGateMalformed",
                details={
                    "note": "overlap_discrepancy is not a Cech 1-cocycle (delta1 z != 0)",
                },
            )

    # --- exact class test: [delta-check] = 0  <=>  z in im(delta0) ----------
    t = solve(delta0, z)
    if t is None:
        return Refusal(
            reason="ContextualObstruction",
            details={
                "klass": "nonzero",
                "note": (
                    "replayed Cech class [delta-check] is nonzero; rewrite the "
                    "dependency graph or refuse. Local arithmetic tweaks are "
                    "not accepted as a global repair."
                ),
                # NB: NO positive-Phi_1-mass claim is asserted here (spine L116-118).
                "phi1_mass_claim": None,
            },
        )

    # --- zero class: glue the global section s_i - t_i ----------------------
    glued: List[List[Fraction]] = []
    for i, s in enumerate(sections):
        assert s.value is not None
        val = _to_fractions(s.value)  # validity already checked above
        ti = t[i] if i < len(t) else Fraction(0)
        glued.append([c - ti for c in val])

    return CechConsistent(witness_t=list(t), glued_global=glued)
