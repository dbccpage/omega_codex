"""Exact rational frame-dependence and Lorentz Ad-invariant homogeneous norm no-go.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

from gr_l1.domain.result import DomainError, Err, Ok, Result


def _parse_rational(value: object, label: str) -> Result[Fraction, DomainError]:
    if isinstance(value, bool):
        return Err(
            DomainError("BOOL_NOT_ALLOWED", f"{label} cannot be bool"),
            refusal=True,
        )
    if isinstance(value, float):
        return Err(
            DomainError("FLOAT_NOT_ALLOWED", f"{label} must be exact rational, not float"),
            refusal=True,
        )
    if isinstance(value, (int, Fraction)):
        return Ok(Fraction(value))
    if isinstance(value, str):
        try:
            return Ok(Fraction(value))
        except (ValueError, ZeroDivisionError):
            return Err(
                DomainError("INVALID_RATIONAL", f"Cannot parse {label} as Fraction: {value!r}"),
                refusal=True,
            )
    return Err(
        DomainError("INVALID_RATIONAL", f"{label} has unsupported type {type(value).__name__}"),
        refusal=True,
    )


def _safe_fraction_str(value: Fraction) -> str:
    try:
        return str(value)
    except ValueError:
        return (
            f"rational_bits({value.numerator.bit_length()},"
            f"{value.denominator.bit_length()})"
        )


def _matmul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [
            sum((x * y for x, y in zip(row, col, strict=True)), Fraction(0))
            for col in zip(*b, strict=True)
        ]
        for row in a
    ]


def _transpose(a: list[list[Fraction]]) -> list[list[Fraction]]:
    return [list(col) for col in zip(*a, strict=True)]


def _add(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[x + y for x, y in zip(ar, br, strict=True)] for ar, br in zip(a, b, strict=True)]


def _scale(a: list[list[Fraction]], s: Fraction) -> list[list[Fraction]]:
    return [[s * x for x in row] for row in a]


def _diagonal(entries: Sequence[Fraction]) -> list[list[Fraction]]:
    return [
        [entries[i] if i == j else Fraction(0) for j in range(len(entries))]
        for i in range(len(entries))
    ]


def _embed(a: list[list[Fraction]], final_diag: Fraction) -> list[list[Fraction]]:
    return [row + [Fraction(0)] for row in a] + [[Fraction(0)] * len(a) + [final_diag]]


def _is_zero(a: Sequence[Sequence[Fraction]]) -> bool:
    return all(x == 0 for row in a for x in row)


def _det_3x3(m: Sequence[Sequence[Fraction]]) -> Fraction:
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def _is_sequence_matrix_3x3(q_raw: object) -> bool:
    if isinstance(q_raw, (str, bytes, bytearray, memoryview)) or not isinstance(q_raw, Sequence):
        return False
    if len(q_raw) != 3:
        return False
    return all(
        not isinstance(row, (str, bytes, bytearray, memoryview))
        and isinstance(row, Sequence)
        and len(row) == 3
        for row in q_raw
    )


def verify_so3_frame_matrix(
    q_raw: Sequence[Sequence[object]],
) -> Result[dict[str, object], DomainError]:
    """Validate an exact rational 3x3 SO(3) matrix (orthogonal and determinant +1)."""
    if not _is_sequence_matrix_3x3(q_raw):
        return Err(
            DomainError("INVALID_SO3_SHAPE", "SO(3) matrix must be 3x3"),
            refusal=True,
        )
    q: list[list[Fraction]] = []
    for r_idx, row in enumerate(q_raw):
        parsed: list[Fraction] = []
        for c_idx, item in enumerate(row):
            res = _parse_rational(item, f"Q[{r_idx}][{c_idx}]")
            if isinstance(res, Err):
                return res
            parsed.append(res.value)
        q.append(parsed)
    ident = _diagonal([Fraction(1), Fraction(1), Fraction(1)])
    if _matmul(_transpose(q), q) != ident:
        return Err(
            DomainError("NON_ORTHOGONAL_SO3", "Matrix Q satisfies Q^T Q != I_3"),
            refusal=True,
        )
    det = _det_3x3(q)
    if det != 1:
        return Err(
            DomainError(
                "IMPROPER_SO3_DET",
                f"Expected det(Q) == 1, got {_safe_fraction_str(det)}",
            ),
            refusal=True,
        )
    return Ok(
        {
            "is_so3": True,
            "determinant": "1",
            "matrix": [[_safe_fraction_str(x) for x in row] for row in q],
            "authority_effect": "None",
        }
    )


def lorentz_boost_matrix(
    t: object, dimension: int = 3
) -> Result[list[list[Fraction]], DomainError]:
    """Construct exact rational null-frame boost diag(t, 1, 1/t[, 1]) for t > 0."""
    if isinstance(dimension, bool) or not isinstance(dimension, int) or dimension < 3:
        return Err(
            DomainError("INVALID_DIMENSION", "dimension must be an integer >= 3"),
            refusal=True,
        )
    t_res = _parse_rational(t, "t")
    if isinstance(t_res, Err):
        return t_res
    t_val = t_res.value
    if t_val <= 0:
        return Err(
            DomainError(
                "NONPOSITIVE_BOOST",
                f"Boost parameter t must be > 0, got {_safe_fraction_str(t_val)}",
            ),
            refusal=True,
        )
    entries = [t_val, Fraction(1), Fraction(1) / t_val] + [Fraction(1)] * (dimension - 3)
    return Ok(_diagonal(entries))


def frame_dependence_of_entrywise_l1() -> dict[str, object]:
    """Demonstrate that SO(3) rotation alters raw matrix-entry L1 (2 -> 14/5) vs Frobenius 2."""
    a_mat = [
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    q_mat = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(3, 5), Fraction(-4, 5)],
        [Fraction(0), Fraction(4, 5), Fraction(3, 5)],
    ]
    so3_chk = verify_so3_frame_matrix(q_mat)
    if isinstance(so3_chk, Err):
        raise RuntimeError(so3_chk.error.message)
    b_mat = _matmul(_matmul(q_mat, a_mat), _transpose(q_mat))
    l1_before = sum((abs(x) for row in a_mat for x in row), Fraction(0))
    l1_after = sum((abs(x) for row in b_mat for x in row), Fraction(0))
    frob_a = sum((x * x for row in a_mat for x in row), Fraction(0))
    frob_b = sum((x * x for row in b_mat for x in row), Fraction(0))
    if l1_before != 2 or l1_after != Fraction(14, 5) or frob_a != 2 or frob_b != 2:
        raise RuntimeError("Unexpected SO(3) entrywise L1 rotation witness")
    return {
        "status": "CHECKED_EXACT",
        "entrywise_l1_before": str(l1_before),
        "entrywise_l1_after_frame_rotation": str(l1_after),
        "Frobenius_squared_both": str(frob_a),
        "meaning": (
            "L1 over cells and a frame-invariant inner norm are different choices; "
            "raw matrix-entry L1 is frame dependent."
        ),
        "authority_effect": "None",
    }


def _check_lorentz_dimension(
    eta: list[list[Fraction]], generator: list[list[Fraction]]
) -> dict[str, object]:
    dim = len(eta)
    if _is_zero(generator) or not _is_zero(
        _add(_matmul(_transpose(generator), eta), _matmul(eta, generator))
    ):
        raise RuntimeError("Generator is zero or not eta-skew")
    n2 = _matmul(generator, generator)
    if _is_zero(n2) or not _is_zero(_matmul(n2, generator)):
        raise RuntimeError("Generator does not have nilpotency index 3")

    rows: list[dict[str, object]] = []
    for t in (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4)):
        boost_res = lorentz_boost_matrix(t, dimension=dim)
        inv_res = lorentz_boost_matrix(Fraction(1) / t, dimension=dim)
        if isinstance(boost_res, Err) or isinstance(inv_res, Err):
            raise RuntimeError("Boost construction unexpectedly failed")
        boost, inverse = boost_res.value, inv_res.value
        metric_ok = _matmul(_matmul(_transpose(boost), eta), boost) == eta
        transformed = _matmul(_matmul(boost, generator), inverse)
        orbit_scaled = transformed == _scale(generator, t)
        det = Fraction(1)
        for i in range(dim):
            det *= boost[i][i]
        if not (metric_ok and orbit_scaled and det == 1):
            raise RuntimeError(f"Boost scaling invariant failed at t={t}")
        coord_l1 = sum((abs(x) for row in transformed for x in row), Fraction(0))
        rows.append(
            {
                "t": str(t),
                "metric_preserved": metric_ok,
                "determinant": str(det),
                "Ad_B_N_equals_t_N": orbit_scaled,
                "coordinate_l1": str(coord_l1),
            }
        )
    return {
        "dimension": dim,
        "eta": [[str(x) for x in row] for row in eta],
        "nonzero_generator": [[str(x) for x in row] for row in generator],
        "eta_skew": True,
        "nilpotency_index": 3,
        "exact_boost_cases": rows,
        "identity_component_reason": (
            "B(t)=diag(t,1,t^-1[,1]), t>0, is a continuous path from the identity."
        ),
    }


def lorentz_homogeneous_norm_witness() -> dict[str, object]:
    """Build exact 3D/4D rational witnesses against positive homogeneous Ad-invariant norms."""
    eta3 = [
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
    ]
    null_gen3 = [
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    eta4 = _embed(eta3, Fraction(1))
    null_gen4 = _embed(null_gen3, Fraction(0))
    dims = [_check_lorentz_dimension(eta3, null_gen3), _check_lorentz_dimension(eta4, null_gen4)]
    return {
        "suite": "lorentz_homogeneous_norm_no_go",
        "status": "CHECKED_EXACT_WITNESS",
        "arithmetic": "rational",
        "checks_passed": len(dims),
        "dimensions": dims,
        "theorem": (
            "No finite-valued f:so(1,3)->[0,infinity) can simultaneously be positive "
            "homogeneous, Ad-invariant under SO+(1,3), and zero-separating."
        ),
        "authority_effect": "None",
    }


def validate_lorentz_norm_contract(
    *,
    coefficients: str,
    frame_change: str,
    zero_separation: bool,
    homogeneity: object,
    frame_behavior: str,
) -> Result[dict[str, object], DomainError]:
    """Refuse incompatible Ad-invariant + homogeneous + separating Lorentz norm triad."""
    if not isinstance(zero_separation, bool):
        return Err(
            DomainError("INVALID_CONTRACT_ARG", "zero_separation must be bool"),
            refusal=True,
        )
    hom_res = _parse_rational(homogeneity, "homogeneity")
    if isinstance(hom_res, Err):
        return hom_res
    if (
        coefficients == "lorentz_lie_algebra"
        and frame_change == "conjugation"
        and zero_separation
        and hom_res.value == 1
        and frame_behavior == "invariant"
    ):
        return Err(
            DomainError(
                "INCOMPATIBLE_LORENTZ_NORM_TRIAD",
                "Conjugation Ad-invariance, positive homogeneity, and zero-separation "
                "cannot simultaneously hold on so(1,3).",
            ),
            refusal=True,
        )
    return Ok(
        {
            "admitted": True,
            "coefficients": coefficients,
            "frame_change": frame_change,
            "zero_separation": zero_separation,
            "homogeneity": _safe_fraction_str(hom_res.value),
            "frame_behavior": frame_behavior,
            "authority_effect": "None",
        }
    )


def _identity_tuple(dim: int) -> tuple[tuple[Fraction, ...], ...]:
    return tuple(
        tuple(Fraction(1) if i == j else Fraction(0) for j in range(dim))
        for i in range(dim)
    )


def _to_tuple_matrix(mat: Sequence[Sequence[Fraction]]) -> tuple[tuple[Fraction, ...], ...]:
    return tuple(tuple(row) for row in mat)


def _to_list_matrix(mat: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    return [list(row) for row in mat]


def _entrywise_l1(mat: Sequence[Sequence[Fraction]]) -> Fraction:
    return sum((abs(x) for row in mat for x in row), Fraction(0))


def _has_two_sided_inverse(
    mat: Sequence[Sequence[Fraction]],
    inv: Sequence[Sequence[Fraction]],
) -> bool:
    dim = len(mat)
    ident = _to_list_matrix(_identity_tuple(dim))
    mat_list = _to_list_matrix(mat)
    inv_list = _to_list_matrix(inv)
    return _matmul(mat_list, inv_list) == ident and _matmul(inv_list, mat_list) == ident


def _validate_holds_on(
    holds_on: object,
    label: str = "holds_on",
) -> Result[tuple[str, ...], DomainError]:
    if isinstance(holds_on, (str, bytes, bytearray, memoryview)) or not isinstance(
        holds_on, Sequence
    ):
        return Err(
            DomainError("MISSING_OBSERVER_TERMS", f"{label} must be a non-empty sequence of str"),
            refusal=True,
        )
    if len(holds_on) == 0:
        return Err(
            DomainError("MISSING_OBSERVER_TERMS", f"{label} cannot be empty"),
            refusal=True,
        )
    cleaned: list[str] = []
    for idx, term in enumerate(holds_on):
        if not isinstance(term, str) or not term.strip():
            return Err(
                DomainError(
                    "MISSING_OBSERVER_TERMS",
                    f"{label}[{idx}] must be a non-blank string",
                ),
                refusal=True,
            )
        cleaned.append(term)
    return Ok(tuple(cleaned))


def _parse_matrix_row(
    row_raw: object,
    expected_len: int,
    row_label: str,
) -> Result[tuple[Fraction, ...], DomainError]:
    if isinstance(row_raw, (str, bytes, bytearray, memoryview)) or not isinstance(
        row_raw, Sequence
    ):
        return Err(
            DomainError("INVALID_MATRIX_SHAPE", f"{row_label} must be a sequence"),
            refusal=True,
        )
    if len(row_raw) != expected_len:
        return Err(
            DomainError(
                "INVALID_MATRIX_SHAPE",
                f"{row_label} must have length {expected_len}, got {len(row_raw)}",
            ),
            refusal=True,
        )
    parsed: list[Fraction] = []
    for col_idx, item in enumerate(row_raw):
        res = _parse_rational(item, f"{row_label}[{col_idx}]")
        if isinstance(res, Err):
            return res
        parsed.append(res.value)
    return Ok(tuple(parsed))


def _parse_square_matrix(
    raw: object,
    label: str,
    expected_dim: int | None = None,
) -> Result[tuple[tuple[Fraction, ...], ...], DomainError]:
    if isinstance(raw, (str, bytes, bytearray, memoryview)) or not isinstance(raw, Sequence):
        return Err(
            DomainError("INVALID_MATRIX", f"{label} must be a 2D sequence"),
            refusal=True,
        )
    dim = len(raw)
    if dim == 0:
        return Err(
            DomainError("EMPTY_MATRIX", f"{label} cannot be empty"),
            refusal=True,
        )
    if expected_dim is not None and dim != expected_dim:
        return Err(
            DomainError(
                "DIMENSION_MISMATCH",
                f"{label} must be {expected_dim}x{expected_dim}, got {dim} rows",
            ),
            refusal=True,
        )
    rows: list[tuple[Fraction, ...]] = []
    for row_idx, row_raw in enumerate(raw):
        row_res = _parse_matrix_row(row_raw, dim, f"{label}[{row_idx}]")
        if isinstance(row_res, Err):
            return row_res
        rows.append(row_res.value)
    return Ok(tuple(rows))


def _find_nonzero_pivot(aug: list[list[Fraction]], col: int, n: int) -> int | None:
    for row_idx in range(col, n):
        if aug[row_idx][col] != 0:
            return row_idx
    return None


def _eliminate_other_rows(aug: list[list[Fraction]], col: int, n: int) -> None:
    pivot_row = aug[col]
    for row_idx in range(n):
        if row_idx == col:
            continue
        factor = aug[row_idx][col]
        if factor != 0:
            aug[row_idx] = [
                val - factor * p_val
                for val, p_val in zip(aug[row_idx], pivot_row, strict=True)
            ]


def _invert_fraction_matrix(
    mat: Sequence[Sequence[Fraction]],
    label: str,
) -> Result[tuple[tuple[Fraction, ...], ...], DomainError]:
    n = len(mat)
    ident = _identity_tuple(n)
    aug = [list(mat[i]) + list(ident[i]) for i in range(n)]
    for col in range(n):
        pivot_idx = _find_nonzero_pivot(aug, col, n)
        if pivot_idx is None:
            return Err(
                DomainError("SINGULAR_MATRIX", f"{label} is singular and not invertible"),
                refusal=True,
            )
        if pivot_idx != col:
            aug[col], aug[pivot_idx] = aug[pivot_idx], aug[col]
        pivot_val = aug[col][col]
        aug[col] = [val / pivot_val for val in aug[col]]
        _eliminate_other_rows(aug, col, n)
    return Ok(tuple(tuple(row[n:]) for row in aug))


def _validate_observer_frame(observer_frame: object) -> Result[ObserverFrameTerm, DomainError]:
    if not isinstance(observer_frame, ObserverFrameTerm):
        return Err(
            DomainError(
                "INVALID_OBSERVER_FRAME",
                "observer_frame must be an ObserverFrameTerm instance",
            ),
            refusal=True,
        )
    terms_res = _validate_holds_on(observer_frame.holds_on, "observer_frame.holds_on")
    if isinstance(terms_res, Err):
        return terms_res
    if not isinstance(observer_frame.label, str) or not observer_frame.label.strip():
        return Err(
            DomainError("INVALID_OBSERVER_LABEL", "observer_frame.label must be non-blank"),
            refusal=True,
        )
    frame_res = _parse_square_matrix(observer_frame.frame, "observer_frame.frame")
    if isinstance(frame_res, Err):
        return frame_res
    frame = frame_res.value
    inv_res = _parse_square_matrix(
        observer_frame.inverse_frame,
        "observer_frame.inverse_frame",
        expected_dim=len(frame),
    )
    if isinstance(inv_res, Err):
        return inv_res
    inv_frame = inv_res.value
    if not _has_two_sided_inverse(frame, inv_frame):
        return Err(
            DomainError(
                "INVALID_INVERSE_FRAME",
                "observer_frame must satisfy F * F^-1 = F^-1 * F = I",
            ),
            refusal=True,
        )
    return Ok(
        ObserverFrameTerm(
            frame=frame,
            inverse_frame=inv_frame,
            label=observer_frame.label,
            holds_on=terms_res.value,
            authority_effect="None",
        )
    )


def _validate_transform_pair(
    transform: object,
    inverse_transform: object | None,
    expected_dim: int,
) -> Result[
    tuple[tuple[tuple[Fraction, ...], ...], tuple[tuple[Fraction, ...], ...]],
    DomainError,
]:
    b_res = _parse_square_matrix(transform, "transform", expected_dim=expected_dim)
    if isinstance(b_res, Err):
        return b_res
    b_mat = b_res.value
    if inverse_transform is None:
        inv_res = _invert_fraction_matrix(b_mat, "transform")
        if isinstance(inv_res, Err):
            return inv_res
        return Ok((b_mat, inv_res.value))
    inv_parse = _parse_square_matrix(
        inverse_transform,
        "inverse_transform",
        expected_dim=expected_dim,
    )
    if isinstance(inv_parse, Err):
        return inv_parse
    b_inv = inv_parse.value
    if not _has_two_sided_inverse(b_mat, b_inv):
        return Err(
            DomainError(
                "INVALID_INVERSE_TRANSFORM",
                "transform and inverse_transform must satisfy B * B^-1 = B^-1 * B = I",
            ),
            refusal=True,
        )
    return Ok((b_mat, b_inv))


def _apply_conjugation(
    left: Sequence[Sequence[Fraction]],
    mid: Sequence[Sequence[Fraction]],
    right: Sequence[Sequence[Fraction]],
) -> tuple[tuple[Fraction, ...], ...]:
    return _to_tuple_matrix(
        _matmul(_matmul(_to_list_matrix(left), _to_list_matrix(mid)), _to_list_matrix(right))
    )


@dataclass(frozen=True, slots=True)
class ObserverFrameTerm:
    """Invertible rational observer frame basis `(F, F^-1)` with explicit `holds_on` terms."""

    frame: tuple[tuple[Fraction, ...], ...]
    inverse_frame: tuple[tuple[Fraction, ...], ...]
    label: str = "observer_frame"
    holds_on: tuple[str, ...] = ("observer_frame_basis",)
    authority_effect: str = "None"

    @property
    def dimension(self) -> int:
        return len(self.frame)

    @classmethod
    def identity(
        cls,
        dimension: int = 4,
        *,
        label: str = "reference_frame",
        holds_on: Sequence[str] = ("observer_frame_basis",),
    ) -> Result[ObserverFrameTerm, DomainError]:
        if isinstance(dimension, bool) or not isinstance(dimension, int) or dimension < 1:
            return Err(
                DomainError("INVALID_DIMENSION", "dimension must be an integer >= 1"),
                refusal=True,
            )
        terms_res = _validate_holds_on(holds_on)
        if isinstance(terms_res, Err):
            return terms_res
        if not isinstance(label, str) or not label.strip():
            return Err(
                DomainError("INVALID_OBSERVER_LABEL", "label must be a non-blank string"),
                refusal=True,
            )
        ident = _identity_tuple(dimension)
        return Ok(
            cls(
                frame=ident,
                inverse_frame=ident,
                label=label,
                holds_on=terms_res.value,
                authority_effect="None",
            )
        )

    @classmethod
    def create(
        cls,
        frame: Sequence[Sequence[object]],
        inverse_frame: Sequence[Sequence[object]] | None = None,
        *,
        label: str = "observer_frame",
        holds_on: Sequence[str] = ("observer_frame_basis",),
    ) -> Result[ObserverFrameTerm, DomainError]:
        terms_res = _validate_holds_on(holds_on)
        if isinstance(terms_res, Err):
            return terms_res
        if not isinstance(label, str) or not label.strip():
            return Err(
                DomainError("INVALID_OBSERVER_LABEL", "label must be a non-blank string"),
                refusal=True,
            )
        frame_res = _parse_square_matrix(frame, "frame")
        if isinstance(frame_res, Err):
            return frame_res
        parsed_frame = frame_res.value
        if inverse_frame is None:
            inv_res = _invert_fraction_matrix(parsed_frame, "frame")
            if isinstance(inv_res, Err):
                return inv_res
            parsed_inv = inv_res.value
        else:
            inv_parse = _parse_square_matrix(
                inverse_frame,
                "inverse_frame",
                expected_dim=len(parsed_frame),
            )
            if isinstance(inv_parse, Err):
                return inv_parse
            parsed_inv = inv_parse.value
            if not _has_two_sided_inverse(parsed_frame, parsed_inv):
                return Err(
                    DomainError(
                        "INVALID_INVERSE_FRAME",
                        "frame and inverse_frame must satisfy F * F^-1 = F^-1 * F = I",
                    ),
                    refusal=True,
                )
        return Ok(
            cls(
                frame=parsed_frame,
                inverse_frame=parsed_inv,
                label=label,
                holds_on=terms_res.value,
                authority_effect="None",
            )
        )

    def to_dict(self) -> dict[str, object]:
        return {
            "dimension": self.dimension,
            "label": self.label,
            "holds_on": list(self.holds_on),
            "frame": [[_safe_fraction_str(x) for x in row] for row in self.frame],
            "inverse_frame": [
                [_safe_fraction_str(x) for x in row] for row in self.inverse_frame
            ],
            "authority_effect": self.authority_effect,
        }


@dataclass(frozen=True, slots=True)
class JointFrameTransportResult:
    """Result of joint frame-and-operator transport `(X, O) -> (B X B^-1, B . O)`."""

    transform: tuple[tuple[Fraction, ...], ...]
    inverse_transform: tuple[tuple[Fraction, ...], ...]
    transformed_x: tuple[tuple[Fraction, ...], ...]
    transported_frame: ObserverFrameTerm
    pairing_before: Fraction
    pairing_after: Fraction
    is_invariant: bool
    supplies_terms: tuple[str, ...] = ("observer_frame_transport",)
    authority_effect: str = "None"

    def to_dict(self) -> dict[str, object]:
        return {
            "transform": [[_safe_fraction_str(x) for x in row] for row in self.transform],
            "inverse_transform": [
                [_safe_fraction_str(x) for x in row] for row in self.inverse_transform
            ],
            "transformed_x": [[_safe_fraction_str(x) for x in row] for row in self.transformed_x],
            "transported_frame": self.transported_frame.to_dict(),
            "pairing_before": _safe_fraction_str(self.pairing_before),
            "pairing_after": _safe_fraction_str(self.pairing_after),
            "is_invariant": self.is_invariant,
            "supplies_terms": list(self.supplies_terms),
            "authority_effect": self.authority_effect,
        }


@dataclass(frozen=True, slots=True)
class JointBoostTransportResult:
    """Result of joint Lorentz boost transport `(X, O) -> (B(t) X B(t)^-1, B(t) . O)`."""

    boost_parameter: Fraction
    boost_matrix: tuple[tuple[Fraction, ...], ...]
    inverse_boost_matrix: tuple[tuple[Fraction, ...], ...]
    transformed_x: tuple[tuple[Fraction, ...], ...]
    transported_frame: ObserverFrameTerm
    pairing_before: Fraction
    pairing_after: Fraction
    is_invariant: bool
    supplies_terms: tuple[str, ...] = ("observer_frame_transport",)
    authority_effect: str = "None"

    def to_dict(self) -> dict[str, object]:
        return {
            "boost_parameter": _safe_fraction_str(self.boost_parameter),
            "boost_matrix": [[_safe_fraction_str(x) for x in row] for row in self.boost_matrix],
            "inverse_boost_matrix": [
                [_safe_fraction_str(x) for x in row] for row in self.inverse_boost_matrix
            ],
            "transformed_x": [[_safe_fraction_str(x) for x in row] for row in self.transformed_x],
            "transported_frame": self.transported_frame.to_dict(),
            "pairing_before": _safe_fraction_str(self.pairing_before),
            "pairing_after": _safe_fraction_str(self.pairing_after),
            "is_invariant": self.is_invariant,
            "supplies_terms": list(self.supplies_terms),
            "authority_effect": self.authority_effect,
        }


@dataclass(frozen=True, slots=True)
class MissingTermsDiscrepancyReport:
    """Comparison between un-transported and jointly transported observer pairings."""

    untransported_pairing: Fraction
    transported_pairing: Fraction
    signed_difference: Fraction
    discrepancy: Fraction
    missing_terms: tuple[str, ...] = ("observer_frame_transport",)
    authority_effect: str = "None"

    def to_dict(self) -> dict[str, object]:
        return {
            "untransported_pairing": _safe_fraction_str(self.untransported_pairing),
            "transported_pairing": _safe_fraction_str(self.transported_pairing),
            "signed_difference": _safe_fraction_str(self.signed_difference),
            "discrepancy": _safe_fraction_str(self.discrepancy),
            "missing_terms": list(self.missing_terms),
            "authority_effect": self.authority_effect,
        }


def observer_covariant_pairing(
    x: Sequence[Sequence[object]],
    observer_frame: ObserverFrameTerm,
) -> Result[Fraction, DomainError]:
    """Evaluate exact rational observer-indexed pairing `Phi(X; O) = ||F^-1 X F||_L1`."""
    frame_res = _validate_observer_frame(observer_frame)
    if isinstance(frame_res, Err):
        return frame_res
    valid_frame = frame_res.value
    x_res = _parse_square_matrix(x, "x", expected_dim=valid_frame.dimension)
    if isinstance(x_res, Err):
        return x_res
    projected = _apply_conjugation(valid_frame.inverse_frame, x_res.value, valid_frame.frame)
    return Ok(_entrywise_l1(projected))


def joint_frame_transport(
    x: Sequence[Sequence[object]],
    observer_frame: ObserverFrameTerm,
    transform: Sequence[Sequence[object]],
    inverse_transform: Sequence[Sequence[object]] | None = None,
    *,
    term_label: str = "observer_frame_transport",
) -> Result[JointFrameTransportResult, DomainError]:
    """Apply joint frame-and-operator transport `(X, O) -> (B X B^-1, B . O)`."""
    frame_res = _validate_observer_frame(observer_frame)
    if isinstance(frame_res, Err):
        return frame_res
    valid_frame = frame_res.value
    if not isinstance(term_label, str) or not term_label.strip():
        return Err(
            DomainError("MISSING_OBSERVER_TERMS", "term_label must be a non-blank string"),
            refusal=True,
        )
    x_res = _parse_square_matrix(x, "x", expected_dim=valid_frame.dimension)
    if isinstance(x_res, Err):
        return x_res
    x_mat = x_res.value
    pair_res = _validate_transform_pair(transform, inverse_transform, valid_frame.dimension)
    if isinstance(pair_res, Err):
        return pair_res
    b_mat, b_inv = pair_res.value

    transformed_x = _apply_conjugation(b_mat, x_mat, b_inv)
    new_frame = _to_tuple_matrix(
        _matmul(_to_list_matrix(b_mat), _to_list_matrix(valid_frame.frame))
    )
    new_inv = _to_tuple_matrix(
        _matmul(_to_list_matrix(valid_frame.inverse_frame), _to_list_matrix(b_inv))
    )
    transported_frame = ObserverFrameTerm(
        frame=new_frame,
        inverse_frame=new_inv,
        label=valid_frame.label,
        holds_on=valid_frame.holds_on + (term_label,),
        authority_effect="None",
    )
    pairing_before = _entrywise_l1(
        _apply_conjugation(valid_frame.inverse_frame, x_mat, valid_frame.frame)
    )
    pairing_after = _entrywise_l1(
        _apply_conjugation(transported_frame.inverse_frame, transformed_x, transported_frame.frame)
    )
    return Ok(
        JointFrameTransportResult(
            transform=b_mat,
            inverse_transform=b_inv,
            transformed_x=transformed_x,
            transported_frame=transported_frame,
            pairing_before=pairing_before,
            pairing_after=pairing_after,
            is_invariant=pairing_before == pairing_after,
            supplies_terms=(term_label,),
            authority_effect="None",
        )
    )


def joint_boost_transport(
    x: Sequence[Sequence[object]],
    observer_frame: ObserverFrameTerm,
    t: object,
) -> Result[JointBoostTransportResult, DomainError]:
    """Apply joint Lorentz boost transport `(X, O) -> (B(t) X B(t)^-1, B(t) . O)` for `t > 0`."""
    frame_res = _validate_observer_frame(observer_frame)
    if isinstance(frame_res, Err):
        return frame_res
    valid_frame = frame_res.value
    dim = valid_frame.dimension
    if dim < 3:
        return Err(
            DomainError(
                "INVALID_DIMENSION",
                f"Lorentz boost transport requires dimension >= 3, got {dim}",
            ),
            refusal=True,
        )
    t_res = _parse_rational(t, "t")
    if isinstance(t_res, Err):
        return t_res
    t_val = t_res.value
    if t_val <= 0:
        return Err(
            DomainError(
                "NONPOSITIVE_BOOST",
                f"Boost parameter t must be > 0, got {_safe_fraction_str(t_val)}",
            ),
            refusal=True,
        )
    boost_res = lorentz_boost_matrix(t_val, dimension=dim)
    if isinstance(boost_res, Err):
        return boost_res
    inv_res = lorentz_boost_matrix(Fraction(1) / t_val, dimension=dim)
    if isinstance(inv_res, Err):
        return inv_res
    transport_res = joint_frame_transport(
        x,
        valid_frame,
        boost_res.value,
        inv_res.value,
        term_label=f"lorentz_boost({_safe_fraction_str(t_val)})",
    )
    if isinstance(transport_res, Err):
        return transport_res
    res_val = transport_res.value
    return Ok(
        JointBoostTransportResult(
            boost_parameter=t_val,
            boost_matrix=res_val.transform,
            inverse_boost_matrix=res_val.inverse_transform,
            transformed_x=res_val.transformed_x,
            transported_frame=res_val.transported_frame,
            pairing_before=res_val.pairing_before,
            pairing_after=res_val.pairing_after,
            is_invariant=res_val.is_invariant,
            supplies_terms=res_val.supplies_terms,
            authority_effect="None",
        )
    )


def evaluate_missing_terms_discrepancy(
    x: Sequence[Sequence[object]],
    observer_frame: ObserverFrameTerm,
    transform: Sequence[Sequence[object]],
    inverse_transform: Sequence[Sequence[object]] | None = None,
    *,
    term_label: str = "observer_frame_transport",
) -> Result[MissingTermsDiscrepancyReport, DomainError]:
    """Compute discrepancy between un-transported `Phi(B X B^-1; O)` and `Phi(B X B^-1; B . O)`."""
    transport_res = joint_frame_transport(
        x,
        observer_frame,
        transform,
        inverse_transform,
        term_label=term_label,
    )
    if isinstance(transport_res, Err):
        return transport_res
    transported = transport_res.value
    untransported_res = observer_covariant_pairing(transported.transformed_x, observer_frame)
    if isinstance(untransported_res, Err):
        return untransported_res
    untransported = untransported_res.value
    signed_diff = untransported - transported.pairing_after
    return Ok(
        MissingTermsDiscrepancyReport(
            untransported_pairing=untransported,
            transported_pairing=transported.pairing_after,
            signed_difference=signed_diff,
            discrepancy=abs(signed_diff),
            missing_terms=(term_label,),
            authority_effect="None",
        )
    )


def missing_terms_discrepancy(
    x: Sequence[Sequence[object]],
    observer_frame: ObserverFrameTerm,
    transform: Sequence[Sequence[object]],
    inverse_transform: Sequence[Sequence[object]] | None = None,
) -> Result[Fraction, DomainError]:
    """Return exact absolute discrepancy `|Phi(B X B^-1; O) - Phi(X; O)|`."""
    report_res = evaluate_missing_terms_discrepancy(
        x,
        observer_frame,
        transform,
        inverse_transform,
    )
    if isinstance(report_res, Err):
        return report_res
    return Ok(report_res.value.discrepancy)


def boost_missing_terms_discrepancy(
    x: Sequence[Sequence[object]],
    observer_frame: ObserverFrameTerm,
    t: object,
) -> Result[Fraction, DomainError]:
    """Return exact missing-terms discrepancy under Lorentz boost `B(t)` for `t > 0`."""
    frame_res = _validate_observer_frame(observer_frame)
    if isinstance(frame_res, Err):
        return frame_res
    valid_frame = frame_res.value
    dim = valid_frame.dimension
    if dim < 3:
        return Err(
            DomainError(
                "INVALID_DIMENSION",
                f"Lorentz boost discrepancy requires dimension >= 3, got {dim}",
            ),
            refusal=True,
        )
    t_res = _parse_rational(t, "t")
    if isinstance(t_res, Err):
        return t_res
    t_val = t_res.value
    if t_val <= 0:
        return Err(
            DomainError(
                "NONPOSITIVE_BOOST",
                f"Boost parameter t must be > 0, got {_safe_fraction_str(t_val)}",
            ),
            refusal=True,
        )
    boost_res = lorentz_boost_matrix(t_val, dimension=dim)
    if isinstance(boost_res, Err):
        return boost_res
    inv_res = lorentz_boost_matrix(Fraction(1) / t_val, dimension=dim)
    if isinstance(inv_res, Err):
        return inv_res
    return missing_terms_discrepancy(x, valid_frame, boost_res.value, inv_res.value)


def observer_covariant_converse_witness() -> dict[str, object]:
    """Build exact rational SO(3) and 4D Lorentz boost converse witnesses."""
    o_ref3_res = ObserverFrameTerm.identity(3, label="o_ref3")
    o_ref4_res = ObserverFrameTerm.identity(4, label="o_ref4")
    if isinstance(o_ref3_res, Err) or isinstance(o_ref4_res, Err):
        raise RuntimeError("Identity observer construction unexpectedly failed")
    o_ref3 = o_ref3_res.value
    o_ref4 = o_ref4_res.value

    a_mat = [
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    q_mat = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(3, 5), Fraction(-4, 5)],
        [Fraction(0), Fraction(4, 5), Fraction(3, 5)],
    ]
    so3_rep_res = evaluate_missing_terms_discrepancy(a_mat, o_ref3, q_mat, _transpose(q_mat))
    if isinstance(so3_rep_res, Err):
        raise RuntimeError(so3_rep_res.error.message)
    so3_rep = so3_rep_res.value
    if so3_rep.transported_pairing != 2 or so3_rep.untransported_pairing != Fraction(14, 5):
        raise RuntimeError("Unexpected SO(3) observer-covariant witness values")

    n3_mat = [
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    n4_mat = _embed(n3_mat, Fraction(0))
    boost_rows: list[dict[str, object]] = []
    for t in (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4)):
        jt_res = joint_boost_transport(n4_mat, o_ref4, t)
        disc_res = boost_missing_terms_discrepancy(n4_mat, o_ref4, t)
        if isinstance(jt_res, Err) or isinstance(disc_res, Err):
            raise RuntimeError("4D boost observer-covariant witness unexpectedly failed")
        jt = jt_res.value
        untransported_val = 2 * t
        if not jt.is_invariant or jt.pairing_after != 2 or disc_res.value != abs(2 * t - 2):
            raise RuntimeError(f"Unexpected 4D boost discrepancy at t={t}")
        boost_rows.append(
            {
                "t": str(t),
                "pairing_before": str(jt.pairing_before),
                "joint_transported": str(jt.pairing_after),
                "is_invariant": jt.is_invariant,
                "untransported": str(untransported_val),
                "discrepancy": str(disc_res.value),
            }
        )

    return {
        "status": "CHECKED_EXACT",
        "arithmetic": "rational",
        "so3_rotation": {
            "pairing_before": str(so3_rep.transported_pairing),
            "joint_transported": str(so3_rep.transported_pairing),
            "untransported": str(so3_rep.untransported_pairing),
            "discrepancy": str(so3_rep.discrepancy),
        },
        "lorentz_boost_4d": boost_rows,
        "authority_effect": "None",
    }


__all__ = [
    "JointBoostTransportResult",
    "JointFrameTransportResult",
    "MissingTermsDiscrepancyReport",
    "ObserverFrameTerm",
    "boost_missing_terms_discrepancy",
    "evaluate_missing_terms_discrepancy",
    "frame_dependence_of_entrywise_l1",
    "joint_boost_transport",
    "joint_frame_transport",
    "lorentz_boost_matrix",
    "lorentz_homogeneous_norm_witness",
    "missing_terms_discrepancy",
    "observer_covariant_converse_witness",
    "observer_covariant_pairing",
    "validate_lorentz_norm_contract",
    "verify_so3_frame_matrix",
]
