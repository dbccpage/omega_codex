"""Finite sheaf stalks / restrictions — behavioral twin of ``omega_sheaf_theory::finite``.

Includes LGGR restriction-commute audit:
``ρ_{W←V} ∘ ρ_{V←U} = ρ_{W←U}`` as matrix composition on finite stalks.

AuthorityEffect: None. Diagnostic math surface only.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Sequence, Tuple


class SheafError(Exception):
    """Finite sheaf dimension / obstruction failure."""

    def __init__(self, code: str, detail: str = "") -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}" if detail else code)


def _mat_mul(
    a: Sequence[Sequence[float]], b: Sequence[Sequence[float]]
) -> List[List[float]]:
    """Row-major matrix product A (m×k) · B (k×n)."""
    if not a or not b:
        raise SheafError("MatrixError", "empty matrix")
    m, k = len(a), len(a[0])
    k2, n = len(b), len(b[0])
    if k != k2:
        raise SheafError("DimensionMismatch", f"inner dims {k} != {k2}")
    out = [[0.0] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = 0.0
            for t in range(k):
                s += a[i][t] * b[t][j]
            out[i][j] = s
    return out


def _mat_sub(
    a: Sequence[Sequence[float]], b: Sequence[Sequence[float]]
) -> List[List[float]]:
    if len(a) != len(b) or (a and len(a[0]) != len(b[0])):
        raise SheafError("DimensionMismatch", "matrix sub shape")
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def _vec_as_col(v: Sequence[float]) -> List[List[float]]:
    return [[float(x)] for x in v]


def _col_as_vec(m: Sequence[Sequence[float]]) -> List[float]:
    return [row[0] for row in m]


def _rows_from_row_major(
    rows: int, cols: int, data: Sequence[float]
) -> List[List[float]]:
    if len(data) != rows * cols:
        raise SheafError(
            "DimensionMismatch",
            f"expected {rows * cols} entries, got {len(data)}",
        )
    return [list(map(float, data[i * cols : (i + 1) * cols])) for i in range(rows)]


@dataclass(frozen=True)
class Stalk:
    dimension: int

    def __post_init__(self) -> None:
        if self.dimension < 0:
            raise SheafError("DimensionMismatch", "negative dimension")


@dataclass(frozen=True)
class Section:
    stalk_dimension: int
    state_vector: Tuple[float, ...]

    @classmethod
    def new(cls, stalk: Stalk, vector: Sequence[float]) -> "Section":
        if len(vector) != stalk.dimension:
            raise SheafError(
                "DimensionMismatch",
                f"expected {stalk.dimension}, got {len(vector)}",
            )
        return cls(
            stalk_dimension=stalk.dimension,
            state_vector=tuple(float(x) for x in vector),
        )


@dataclass(frozen=True)
class Restriction:
    """Restriction map d₀ : C⁰ → C¹ as a target×source matrix (row-major)."""

    source_dim: int
    target_dim: int
    boundary_matrix: Tuple[Tuple[float, ...], ...]  # target rows × source cols

    @classmethod
    def new(
        cls, source: Stalk, target: Stalk, matrix: Sequence[float]
    ) -> "Restriction":
        rows = _rows_from_row_major(target.dimension, source.dimension, matrix)
        return cls(
            source_dim=source.dimension,
            target_dim=target.dimension,
            boundary_matrix=tuple(tuple(r) for r in rows),
        )

    def as_rows(self) -> List[List[float]]:
        return [list(r) for r in self.boundary_matrix]

    def restrict(self, section: Section) -> Section:
        if section.stalk_dimension != self.source_dim:
            raise SheafError(
                "DimensionMismatch",
                f"section dim {section.stalk_dimension} != source {self.source_dim}",
            )
        col = _vec_as_col(section.state_vector)
        out = _mat_mul(self.as_rows(), col)
        return Section(
            stalk_dimension=self.target_dim,
            state_vector=tuple(_col_as_vec(out)),
        )

    def compose(self, inner: "Restriction") -> "Restriction":
        """Compose ``self ∘ inner``: apply ``inner`` first (U→V), then ``self`` (V→W).

        Requires ``self.source_dim == inner.target_dim``.
        """
        if self.source_dim != inner.target_dim:
            raise SheafError(
                "DimensionMismatch",
                f"compose mid dims {self.source_dim} != {inner.target_dim}",
            )
        product = _mat_mul(self.as_rows(), inner.as_rows())
        flat = [v for row in product for v in row]
        src = Stalk(inner.source_dim)
        tgt = Stalk(self.target_dim)
        return Restriction.new(src, tgt, flat)


def restrictions_commute(
    rho_vu: Restriction,
    rho_wv: Restriction,
    rho_wu: Restriction,
    *,
    tol: float = 1e-12,
) -> Tuple[bool, float]:
    """Check ``ρ_{W←V} ∘ ρ_{V←U} == ρ_{W←U}``.

    Returns ``(ok, l1_defect)`` where defect is L1 mass of matrix difference.
    """
    composed = rho_wv.compose(rho_vu)
    if (
        composed.source_dim != rho_wu.source_dim
        or composed.target_dim != rho_wu.target_dim
    ):
        raise SheafError("DimensionMismatch", "direct map shape mismatch")
    diff = _mat_sub(composed.as_rows(), rho_wu.as_rows())
    defect = sum(abs(x) for row in diff for x in row)
    return defect <= tol, defect


class SheafCondition:
    """Obstruction mass Φ₁ on pairwise overlap restrictions."""

    @staticmethod
    def evaluate_obstruction(
        s_u: Section,
        res_u: Restriction,
        s_v: Section,
        res_v: Restriction,
    ) -> float:
        if res_u.target_dim != res_v.target_dim:
            raise SheafError(
                "DimensionMismatch",
                f"overlap dims {res_u.target_dim} != {res_v.target_dim}",
            )
        ru = res_u.restrict(s_u)
        rv = res_v.restrict(s_v)
        return sum(abs(a - b) for a, b in zip(ru.state_vector, rv.state_vector))

    @staticmethod
    def verify_global_section(
        s_u: Section,
        res_u: Restriction,
        s_v: Section,
        res_v: Restriction,
        *,
        tol: float = 1e-12,
    ) -> None:
        phi_1 = SheafCondition.evaluate_obstruction(s_u, res_u, s_v, res_v)
        if phi_1 > tol:
            raise SheafError("TopologicalObstruction", f"Phi_1 = {phi_1}")


@dataclass(frozen=True)
class RestrictionCommuteReceipt:
    """LGGR sheaf restriction commute audit receipt."""

    ok: bool
    l1_defect: float
    authority_effect: str = "None"
    claim: str = "rho_WV o rho_VU == rho_WU under finite stalk matrices"

    def as_dict(self) -> dict:
        return {
            "ok": self.ok,
            "l1_defect": self.l1_defect,
            "authority_effect": self.authority_effect,
            "claim": self.claim,
        }


def audit_restriction_commute(
    rho_vu: Restriction,
    rho_wv: Restriction,
    rho_wu: Restriction,
    *,
    tol: float = 1e-12,
) -> RestrictionCommuteReceipt:
    ok, defect = restrictions_commute(rho_vu, rho_wv, rho_wu, tol=tol)
    return RestrictionCommuteReceipt(ok=ok, l1_defect=defect)
