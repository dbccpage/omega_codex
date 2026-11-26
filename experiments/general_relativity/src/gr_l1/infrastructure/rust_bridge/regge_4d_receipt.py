"""Exact-rational parser and parity verifier for Rust regge_4d_receipt.json.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

from gr_l1.domain.geometry.simplex import cayley_menger_volume_sq
from gr_l1.domain.result import DomainError, Err, Ok, Result


@dataclass(frozen=True, slots=True)
class OrthogonalPentatopeCheck:
    """Verified orthogonal 4-simplex rational receipt values."""

    signed_volume: Fraction
    volume_squared: Fraction
    euler_characteristic: int
    closure: bool
    nondegenerate: bool
    simple: bool

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(
            other, OrthogonalPentatopeCheck
        ):
            return False
        return (
            self.signed_volume,
            self.volume_squared,
            self.euler_characteristic,
            self.closure,
            self.nondegenerate,
            self.simple,
        ) == (
            other.signed_volume,
            other.volume_squared,
            other.euler_characteristic,
            other.closure,
            other.nondegenerate,
            other.simple,
        )


@dataclass(frozen=True, slots=True)
class Regge4DReceipt:
    """Typed receipt parsed from Rust omega_general_relativity fixtures."""

    authority_effect: str
    scalar: str
    float_arithmetic: bool
    flat_einstein_hilbert: Fraction
    orthogonal_pentatope: OrthogonalPentatopeCheck
    closed_s4_euler_characteristic: int
    closed_s4_pentatopes: int
    closed_s4_vertices: int
    refinement_children: int
    refinement_volume_conserved: bool

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Regge4DReceipt):
            return False
        return (
            self.authority_effect,
            self.scalar,
            self.float_arithmetic,
            self.flat_einstein_hilbert,
            self.orthogonal_pentatope,
            self.closed_s4_euler_characteristic,
            self.closed_s4_pentatopes,
            self.closed_s4_vertices,
            self.refinement_children,
            self.refinement_volume_conserved,
        ) == (
            other.authority_effect,
            other.scalar,
            other.float_arithmetic,
            other.flat_einstein_hilbert,
            other.orthogonal_pentatope,
            other.closed_s4_euler_characteristic,
            other.closed_s4_pentatopes,
            other.closed_s4_vertices,
            other.refinement_children,
            other.refinement_volume_conserved,
        )


def _parse_rational(value: Any, field_name: str) -> Fraction:
    if isinstance(value, (bool, float)) or not isinstance(value, (int, str)):
        raise ValueError(f"{field_name} must be exact integer or rational string")
    return Fraction(value)


def _require_exact_bool(value: Any, field_name: str) -> bool:
    if type(value) is not bool:
        raise ValueError(f"{field_name} must be an exact boolean")
    return value


def _require_exact_int(value: Any, field_name: str) -> int:
    if type(value) is not int:
        raise ValueError(f"{field_name} must be an exact integer")
    return value


def _require_exact_str(value: Any, field_name: str) -> str:
    if type(value) is not str:
        raise ValueError(f"{field_name} must be an exact string")
    return value


def _require_mapping(value: Any, field_name: str) -> dict[str, Any]:
    if not isinstance(value, dict):
        raise ValueError(f"{field_name} must be a JSON object")
    return value


def _verify_receipt_invariants(receipt: Regge4DReceipt) -> Result[Regge4DReceipt, DomainError]:
    if receipt.flat_einstein_hilbert != 0:
        return Err(
            DomainError(
                "FLAT_ACTION_NONZERO",
                f"flat_einstein_hilbert={receipt.flat_einstein_hilbert} != 0",
            ),
            refusal=True,
        )
    ortho = receipt.orthogonal_pentatope
    if ortho.signed_volume <= 0:
        return Err(
            DomainError("NONPOSITIVE_VOLUME", f"signed_volume={ortho.signed_volume} <= 0"),
            refusal=True,
        )
    if ortho.signed_volume * ortho.signed_volume != ortho.volume_squared:
        return Err(
            DomainError(
                "VOLUME_SQUARE_MISMATCH",
                f"{ortho.signed_volume}^2 != {ortho.volume_squared}",
            ),
            refusal=True,
        )
    if (
        ortho.euler_characteristic != 1
        or not ortho.closure
        or not ortho.nondegenerate
        or not ortho.simple
    ):
        return Err(
            DomainError(
                "PENTATOPE_INVARIANT_VIOLATION",
                "orthogonal_pentatope failed euler_characteristic==1 or topology checks",
            ),
            refusal=True,
        )
    if (
        receipt.closed_s4_euler_characteristic != 2
        or receipt.closed_s4_pentatopes <= 0
        or receipt.closed_s4_vertices <= 0
    ):
        return Err(
            DomainError(
                "CLOSED_S4_INVARIANT_VIOLATION",
                "closed_s4 failed chi==2 or positive simplex/vertex count checks",
            ),
            refusal=True,
        )
    if receipt.refinement_children <= 0 or not receipt.refinement_volume_conserved:
        return Err(
            DomainError(
                "REFINEMENT_INVARIANT_VIOLATION",
                "refinement failed positive child count or volume_conserved==True",
            ),
            refusal=True,
        )
    return Ok(receipt)


def default_regge_4d_receipt_path() -> Path:
    """Locate code/rust/src/omega_general_relativity/fixtures/regge_4d_receipt.json."""
    rel_fixture = (
        Path("code")
        / "rust"
        / "src"
        / "omega_general_relativity"
        / "fixtures"
        / "regge_4d_receipt.json"
    )
    resolved = Path(__file__).resolve()
    for parent in resolved.parents:
        candidate = parent / rel_fixture
        if candidate.is_file():
            return candidate
    return resolved.parents[6] / rel_fixture


def load_and_verify_regge_4d_receipt(
    receipt_path: Path | None = None,
) -> Result[Regge4DReceipt, DomainError]:
    """Load regge_4d_receipt.json and check exact BigRational invariants (fail-closed)."""
    target = default_regge_4d_receipt_path() if receipt_path is None else receipt_path
    if not target.is_file():
        return Err(
            DomainError("MISSING_RECEIPT", f"Receipt not found: {target}"),
            refusal=True,
        )

    try:
        raw = _require_mapping(json.loads(target.read_text(encoding="utf-8")), "root")
        authority_effect = _require_exact_str(raw["authority_effect"], "authority_effect")
        scalar = _require_exact_str(raw["scalar"], "scalar")
        float_arithmetic = _require_exact_bool(raw["float_arithmetic"], "float_arithmetic")
        if authority_effect != "None":
            return Err(
                DomainError("AUTHORITY_EFFECT_VIOLATION", "authority_effect must be 'None'"),
                refusal=True,
            )
        if float_arithmetic is not False or scalar != "BigRational":
            return Err(
                DomainError("EXACTNESS_VIOLATION", "Receipt must use BigRational without floats"),
                refusal=True,
            )

        flat_eh = _parse_rational(raw["flat_einstein_hilbert"], "flat_einstein_hilbert")
        ortho = _require_mapping(raw["orthogonal_pentatope"], "orthogonal_pentatope")
        ortho_check = OrthogonalPentatopeCheck(
            signed_volume=_parse_rational(ortho["signed_volume"], "signed_volume"),
            volume_squared=_parse_rational(ortho["volume_squared"], "volume_squared"),
            euler_characteristic=_require_exact_int(
                ortho["euler_characteristic"], "orthogonal_pentatope.euler_characteristic"
            ),
            closure=_require_exact_bool(ortho["closure"], "orthogonal_pentatope.closure"),
            nondegenerate=_require_exact_bool(
                ortho["nondegenerate"], "orthogonal_pentatope.nondegenerate"
            ),
            simple=_require_exact_bool(ortho["simple"], "orthogonal_pentatope.simple"),
        )
        closed_s4 = _require_mapping(raw["closed_s4"], "closed_s4")
        refinement = _require_mapping(raw["refinement"], "refinement")
        receipt = Regge4DReceipt(
            authority_effect=authority_effect,
            scalar=scalar,
            float_arithmetic=float_arithmetic,
            flat_einstein_hilbert=flat_eh,
            orthogonal_pentatope=ortho_check,
            closed_s4_euler_characteristic=_require_exact_int(
                closed_s4["euler_characteristic"], "closed_s4.euler_characteristic"
            ),
            closed_s4_pentatopes=_require_exact_int(
                closed_s4["pentatopes"], "closed_s4.pentatopes"
            ),
            closed_s4_vertices=_require_exact_int(closed_s4["vertices"], "closed_s4.vertices"),
            refinement_children=_require_exact_int(
                refinement["children"], "refinement.children"
            ),
            refinement_volume_conserved=_require_exact_bool(
                refinement["volume_conserved"], "refinement.volume_conserved"
            ),
        )
    except (KeyError, TypeError, ValueError, json.JSONDecodeError) as exc:
        return Err(
            DomainError("MALFORMED_RECEIPT", f"Invalid regge_4d receipt: {exc}"),
            refusal=True,
        )

    return _verify_receipt_invariants(receipt)


def verify_orthogonal_pentatope_parity(
    receipt: Regge4DReceipt,
    tol: float = 1e-12,
) -> Result[float, DomainError]:
    """Compare Python Cayley-Menger V^2 on the unit orthogonal 4-simplex against Rust."""
    coords = np.vstack([np.zeros((1, 4), dtype=float), np.eye(4, dtype=float)])
    diffs = coords[:, np.newaxis, :] - coords[np.newaxis, :, :]
    sq_dists = np.sum(diffs * diffs, axis=-1)
    py_vol_sq = cayley_menger_volume_sq(sq_dists)
    rust_vol_sq = float(receipt.orthogonal_pentatope.volume_squared)
    if abs(py_vol_sq - rust_vol_sq) > tol:
        return Err(
            DomainError(
                "PARITY_MISMATCH",
                f"Python V^2={py_vol_sq} != Rust V^2={rust_vol_sq}",
            ),
            refusal=True,
        )
    return Ok(py_vol_sq)


__all__ = [
    "OrthogonalPentatopeCheck",
    "Regge4DReceipt",
    "default_regge_4d_receipt_path",
    "load_and_verify_regge_4d_receipt",
    "verify_orthogonal_pentatope_parity",
]
