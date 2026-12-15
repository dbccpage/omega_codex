"""q_F transport-cone obstruction -- finite shadow (spine §4 L132, §5 L145).

Treating a certified inter-layer transport ``f : (C_A^.) -> (C_B^.)`` as a
differential is forbidden (``CochainTransportRefusal``, spine §III.6.1). The
genuine obstruction lives in the **transport cone**::

    Cone(f)^n = C_A^{n+1} (+) C_B^n
    d_Cone(a, b) = ( -d_A a ,  f(a) - d_B b )

with the GTMUR-T07 quotient ``Q_F^1 = C_F^1 / im(d0^F)`` and the equivalence::

    q_F = 0  <=>  a repair certificate alpha exists      [PROVED -- Lean, GTMUR-T07]

This module builds the cone exactly over the rationals (validating ``d^2 = 0``
the way ``CochainComplex.new`` validates ``d1 d0 = 0``), forms ``Q_F^1`` by exact
rank/image, and decides ``q_F`` for a designated defect cochain ``omega in C_F^1``,
returning the witness ``alpha`` (a 0-cochain with ``d0^F alpha = omega``) when
``q_F = 0``.

Scope note (faithful, not faked): the spine fixes only that the worked
parallel-pair instance gives ``Q_F^1 ~= R`` (here ``~= Q``); it does not spell out
a single canonical ``C_A, C_B, f``. So this realizes the EXACT finite instance
with ``dim_Q Q_F^1 = 1`` (``q_F != 0``) plus a coboundary instance (``q_F = 0`` with
witness ``alpha``). The general CODA-MUR construction over arbitrary certified
transport remains on the Rust/Lean roadmap; this is the finite shadow only.

Firewall: returns typed evidence / Refusal; no ``is_auth`` is minted.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import List, Optional

from omega_homology.qmatrix import QMatrix
from omega_homology.exact_solve import in_image, solve, rank_of
from omega_types.refusal import Refusal, Result


def _block_diag_neg(d_a: QMatrix) -> QMatrix:
    """-d_A as a block (kept explicit for the cone differential)."""
    return QMatrix(
        d_a.rows,
        d_a.cols,
        [[-x for x in row] for row in d_a.data],
    )


@dataclass(frozen=True)
class TransportCone:
    """The cone of a transport map ``f : C_A -> C_B`` in degrees 0,1,2.

    Stores the cone coboundaries ``d0_F : Cone^0 -> Cone^1`` and
    ``d1_F : Cone^1 -> Cone^2`` as exact rational matrices, with
    ``d1_F . d0_F = 0`` validated at construction.
    """

    # cone group dimensions: Cone^n = C_A^{n+1} (+) C_B^n
    cone0_dim: int
    cone1_dim: int
    cone2_dim: int
    d0_F: QMatrix  # Cone^0 -> Cone^1, shape (cone1_dim, cone0_dim)
    d1_F: QMatrix  # Cone^1 -> Cone^2, shape (cone2_dim, cone1_dim)

    @staticmethod
    def from_transport(
        ca_dims: List[int],  # [C_A^0, C_A^1, C_A^2, C_A^3]
        cb_dims: List[int],  # [C_B^0, C_B^1, C_B^2]
        d_a: List[QMatrix],  # [d_A^0: A0->A1, d_A^1: A1->A2, d_A^2: A2->A3]
        d_b: List[QMatrix],  # [d_B^0: B0->B1, d_B^1: B1->B2]
        f: List[QMatrix],  # [f^0: A0->B0, f^1: A1->B1, f^2: A2->B2]
    ) -> "Result[TransportCone]":
        """Build ``Cone(f)`` in degrees 0..2 exactly; refuse on ``d^2 != 0``.

        ``d_Cone(a, b) = (-d_A a, f(a) - d_B b)`` in block form::

            d_F^n = [ -d_A^{n+1}      0    ]
                    [   f^{n+1}    -d_B^n  ]
        """
        try:
            a0, a1, a2, a3 = ca_dims
            b0, b1, b2 = cb_dims
            cone0 = a1 + b0
            cone1 = a2 + b1
            cone2 = a3 + b2

            d0_F = _assemble(
                -1, d_a[1], f[1], d_b[0], top_in=a1, top_out=a2, bot_out=b1, in_b=b0
            )
            d1_F = _assemble(
                -1, d_a[2], f[2], d_b[1], top_in=a2, top_out=a3, bot_out=b2, in_b=b1
            )
        except (IndexError, ValueError) as exc:
            return Refusal(
                reason="TransportConeMalformed",
                details={"note": f"dimension/list shape error: {exc}"},
            )

        # Validate the cone is a complex: d1_F . d0_F = 0 (exact).
        if cone2 > 0 and not d1_F.matmul(d0_F).is_zero():
            return Refusal(
                reason="CochainTransportRefusal",
                details={
                    "note": "cone differential fails d^2 = 0 -- not a valid "
                    "transport cone (transport mislabeled as differential)",
                },
            )
        return TransportCone(cone0, cone1, cone2, d0_F, d1_F)


def _assemble(
    sign: int,
    d_a_next: QMatrix,  # d_A^{n+1} : A_{n+1} -> A_{n+2}, shape (top_out, top_in)
    f_next: QMatrix,  # f^{n+1} : A_{n+1} -> B_{n+1}, shape (bot_out, top_in)
    d_b: QMatrix,  # d_B^n : B_n -> B_{n+1}, shape (bot_out, in_b)
    *,
    top_in: int,
    top_out: int,
    bot_out: int,
    in_b: int,
) -> QMatrix:
    """Block-assemble one cone coboundary.

    Columns: [ A_{n+1} (top_in) | B_n (in_b) ]   (= Cone^n)
    Rows:    [ A_{n+2} (top_out) | B_{n+1} (bot_out) ]   (= Cone^{n+1})

        [ -d_A^{n+1}     0    ]
        [   f^{n+1}    -d_B^n  ]
    """
    rows = top_out + bot_out
    cols = top_in + in_b
    out = QMatrix.zero(rows, cols)
    # top-left: -d_A^{n+1}
    for r in range(top_out):
        for c in range(top_in):
            out.data[r][c] = sign * d_a_next.data[r][c]
    # bottom-left: f^{n+1}
    for r in range(bot_out):
        for c in range(top_in):
            out.data[top_out + r][c] = f_next.data[r][c]
    # bottom-right: -d_B^n
    for r in range(bot_out):
        for c in range(in_b):
            out.data[top_out + r][top_in + c] = -d_b.data[r][c]
    return out


@dataclass(frozen=True)
class TransportObstruction:
    """Evidence for ``q_F`` of a designated defect ``omega in Cone^1``.

    * ``q_F_zero``: True iff ``omega in im(d0_F)`` (the class is zero).
    * ``alpha``: the repair certificate (0-cochain with ``d0_F alpha = omega``)
      when ``q_F_zero``; ``None`` otherwise.
    * ``qf1_dim``: ``dim_Q Q_F^1 = cone1_dim - rank(d0_F)``.
    """

    q_F_zero: bool
    alpha: Optional[List[Fraction]]
    qf1_dim: int
    is_auth: bool = field(default=False, init=False)


def q_F(cone: TransportCone, defect: List) -> Result[TransportObstruction]:
    """Compute the transport obstruction class ``q_F`` of ``defect in Cone^1``.

    ``q_F = 0  <=>  defect in im(d0_F)``; on the zero class the repair
    certificate ``alpha`` (with ``d0_F alpha = defect``) is returned -- the
    GTMUR-T07 equivalence ``q_F = 0 <=> certificate exists``.
    """
    omega = [Fraction(x) for x in defect]
    if len(omega) != cone.cone1_dim:
        return Refusal(
            reason="TransportObstructionMalformed",
            details={
                "note": "defect length != Cone^1 dim",
                "defect_len": len(omega),
                "cone1_dim": cone.cone1_dim,
            },
        )
    qf1_dim = cone.cone1_dim - rank_of(cone.d0_F)
    alpha = solve(cone.d0_F, omega)
    if alpha is not None:
        return TransportObstruction(q_F_zero=True, alpha=list(alpha), qf1_dim=qf1_dim)
    # Defensive cross-check.
    assert not in_image(cone.d0_F, omega)
    return TransportObstruction(q_F_zero=False, alpha=None, qf1_dim=qf1_dim)
