"""Exact row-major BasicMatrix, GaussianRational field, and Hermitian LDL* over Q(i).

Modeled after code/rust/src/linear_algebra/src/backend/basic_matrix.rs and
code/rust/src/linear_algebra/src/exact_field/{involution,ordered}.rs with zero
floating-point types, tolerances, or approximations.

AuthorityEffect: None.
"""

from __future__ import annotations

import sys
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Generic, Protocol, TypeVar

from gr_l1.domain.result import DomainError, Err, Ok, Result

T = TypeVar("T")
U = TypeVar("U")


class ExactRingElement(Protocol):
    """Structural protocol for exact ring scalars supporting +, -, and *."""

    def __add__(self: R, rhs: R, /) -> R: ...
    def __sub__(self: R, rhs: R, /) -> R: ...
    def __mul__(self: R, rhs: R, /) -> R: ...


R = TypeVar("R", bound=ExactRingElement)


def _is_forbidden_float_or_complex(value: object) -> bool:
    if isinstance(value, (float, complex)):
        return True
    cls_name = type(value).__name__.lower()
    return "float" in cls_name or "complex" in cls_name


def coerce_exact_fraction(value: object) -> Result[Fraction, DomainError]:
    """Coerce int or Fraction to exact Fraction, refusing bool, float, and complex."""
    if isinstance(value, bool):
        return Err(
            DomainError("INVALID_SCALAR", f"Boolean scalar forbidden: {value!r}"),
            refusal=True,
        )
    if _is_forbidden_float_or_complex(value):
        return Err(
            DomainError("FLOAT_FORBIDDEN", f"Floating-point scalar forbidden: {value!r}"),
            refusal=True,
        )
    if type(value) is Fraction:
        return Ok(value)
    if isinstance(value, int):
        return Ok(Fraction(value, 1))
    return Err(
        DomainError("INVALID_SCALAR", f"Expected int or Fraction, got {type(value).__name__}"),
        refusal=True,
    )


@dataclass(frozen=True, slots=True)
class GaussianRational:
    """Exact element re + im*i in Q(i) with complex conjugation involution."""

    re: Fraction
    im: Fraction = Fraction(0, 1)

    def __post_init__(self) -> None:
        if type(self.re) is not Fraction or type(self.im) is not Fraction:
            if _is_forbidden_float_or_complex(self.re) or _is_forbidden_float_or_complex(
                self.im
            ):
                raise TypeError("FLOAT_FORBIDDEN: GaussianRational requires exact Fraction parts")
            raise TypeError(
                "INVALID_SCALAR: GaussianRational requires exact Fraction instances; "
                "use GaussianRational.new() or GaussianRational.try_from()"
            )

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, GaussianRational):
            return False
        return self.re == other.re and self.im == other.im

    def __hash__(self) -> int:
        return hash((GaussianRational, self.re, self.im))

    @classmethod
    def new(cls, re: int | Fraction, im: int | Fraction = 0) -> GaussianRational:
        """Construct an exact GaussianRational from int or Fraction components."""
        re_res = coerce_exact_fraction(re)
        if isinstance(re_res, Err):
            if re_res.error.code == "FLOAT_FORBIDDEN":
                raise TypeError(f"{re_res.error.code}: {re_res.error.message}")
            raise ValueError(f"{re_res.error.code}: {re_res.error.message}")
        im_res = coerce_exact_fraction(im)
        if isinstance(im_res, Err):
            if im_res.error.code == "FLOAT_FORBIDDEN":
                raise TypeError(f"{im_res.error.code}: {im_res.error.message}")
            raise ValueError(f"{im_res.error.code}: {im_res.error.message}")
        return cls(re=re_res.value, im=im_res.value)

    @classmethod
    def try_from(cls, value: object) -> Result[GaussianRational, DomainError]:
        """Coerce GaussianRational, int, Fraction, or (re, im) pair; refuse floats."""
        if isinstance(value, GaussianRational):
            return Ok(value)
        if isinstance(value, tuple) and len(value) == 2:
            re_res = coerce_exact_fraction(value[0])
            if isinstance(re_res, Err):
                return re_res
            im_res = coerce_exact_fraction(value[1])
            if isinstance(im_res, Err):
                return im_res
            return Ok(cls(re=re_res.value, im=im_res.value))
        frac_res = coerce_exact_fraction(value)
        if isinstance(frac_res, Err):
            return frac_res
        return Ok(cls(re=frac_res.value, im=Fraction(0, 1)))

    @classmethod
    def zero(cls) -> GaussianRational:
        return cls(Fraction(0, 1), Fraction(0, 1))

    @classmethod
    def one(cls) -> GaussianRational:
        return cls(Fraction(1, 1), Fraction(0, 1))

    @classmethod
    def imag_unit(cls) -> GaussianRational:
        return cls(Fraction(0, 1), Fraction(1, 1))

    def is_zero(self) -> bool:
        return self.re == 0 and self.im == 0

    def is_real(self) -> bool:
        return self.im == 0

    def conjugate(self) -> GaussianRational:
        return GaussianRational(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        """Return exact rational squared modulus re^2 + im^2 >= 0."""
        return self.re * self.re + self.im * self.im

    def l1_component_norm(self) -> Fraction:
        """Return exact rational Manhattan norm |re| + |im|."""
        return abs(self.re) + abs(self.im)

    def fixed_field_sign(self) -> int | None:
        """Return sign in {-1, 0, 1} when self-conjugate (im == 0), else None."""
        if self.im != 0:
            return None
        if self.re < 0:
            return -1
        if self.re > 0:
            return 1
        return 0

    def try_inv(self) -> GaussianRational | None:
        """Return exact multiplicative inverse in Q(i), or None for 0."""
        denom = self.norm_sq()
        if denom == 0:
            return None
        return GaussianRational(self.re / denom, -self.im / denom)

    def __neg__(self) -> GaussianRational:
        return GaussianRational(-self.re, -self.im)

    def __add__(self, rhs: GaussianRational) -> GaussianRational:
        if not isinstance(rhs, GaussianRational):
            return NotImplemented
        return GaussianRational(self.re + rhs.re, self.im + rhs.im)

    def __sub__(self, rhs: GaussianRational) -> GaussianRational:
        if not isinstance(rhs, GaussianRational):
            return NotImplemented
        return GaussianRational(self.re - rhs.re, self.im - rhs.im)

    def __mul__(self, rhs: GaussianRational) -> GaussianRational:
        if not isinstance(rhs, GaussianRational):
            return NotImplemented
        return GaussianRational(
            self.re * rhs.re - self.im * rhs.im,
            self.re * rhs.im + self.im * rhs.re,
        )


@dataclass(frozen=True, slots=True)
class OperationLimits:
    """Explicit element and scalar-operation bounds for BasicMatrix routines."""

    max_elements: int
    max_scalar_ops: int

    def __post_init__(self) -> None:
        if (
            isinstance(self.max_elements, bool)
            or isinstance(self.max_scalar_ops, bool)
            or not isinstance(self.max_elements, int)
            or not isinstance(self.max_scalar_ops, int)
            or self.max_elements < 0
            or self.max_scalar_ops < 0
        ):
            raise ValueError("OperationLimits bounds must be non-negative integers")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, OperationLimits):
            return False
        return (self.max_elements, self.max_scalar_ops) == (
            other.max_elements,
            other.max_scalar_ops,
        )

    def __hash__(self) -> int:
        return hash((OperationLimits, self.max_elements, self.max_scalar_ops))

    @classmethod
    def unlimited(cls) -> OperationLimits:
        return cls(max_elements=sys.maxsize, max_scalar_ops=sys.maxsize)


@dataclass(frozen=True, slots=True)
class MatrixError:
    """Structured refusal reason for BasicMatrix shape, index, and budget checks."""

    code: str
    message: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, MatrixError):
            return False
        return self.code == other.code and self.message == other.message

    def __hash__(self) -> int:
        return hash((MatrixError, self.code, self.message))

    def to_domain_error(self) -> DomainError:
        return DomainError(self.code, self.message)


def _check_dims_and_limit(
    rows: int, cols: int, max_elements: int
) -> Result[int, MatrixError]:
    if (
        isinstance(rows, bool)
        or isinstance(cols, bool)
        or not isinstance(rows, int)
        or not isinstance(cols, int)
        or rows < 0
        or cols < 0
    ):
        return Err(
            MatrixError("INVALID_DIMENSION", f"Dimensions must be non-negative: ({rows}, {cols})"),
            refusal=True,
        )
    expected = rows * cols
    if expected > max_elements:
        return Err(
            MatrixError(
                "ALLOCATION_LIMIT_EXCEEDED",
                f"Requested {expected} elements exceeds limit {max_elements}",
            ),
            refusal=True,
        )
    return Ok(expected)


def _reject_non_exact_entry(entry: object) -> MatrixError | None:
    if isinstance(entry, bool):
        return MatrixError("INVALID_SCALAR", f"Boolean entry forbidden in BasicMatrix: {entry!r}")
    if _is_forbidden_float_or_complex(entry):
        return MatrixError(
            "FLOAT_FORBIDDEN", f"Floating-point entry forbidden in BasicMatrix: {entry!r}"
        )
    return None


def _validate_direct_dims(rows: object, cols: object) -> tuple[int, int]:
    if (
        isinstance(rows, bool)
        or isinstance(cols, bool)
        or not isinstance(rows, int)
        or not isinstance(cols, int)
    ):
        raise TypeError("INVALID_DIMENSION: BasicMatrix dimensions must be exact int")
    if rows < 0 or cols < 0:
        raise ValueError(f"INVALID_DIMENSION: negative shape ({rows}, {cols})")
    return rows, cols


def _freeze_and_validate_storage(
    expected_len: int, raw_data: object
) -> tuple[Any, ...]:
    if not isinstance(raw_data, Sequence) or isinstance(raw_data, (str, bytes)):
        raise TypeError("INVALID_STORAGE: BasicMatrix data must be a sequence of entries")
    frozen = tuple(raw_data)
    if len(frozen) != expected_len:
        raise ValueError(
            f"SHAPE_MISMATCH: expected {expected_len} entries, got {len(frozen)}"
        )
    for item in frozen:
        err = _reject_non_exact_entry(item)
        if err is not None:
            raise TypeError(f"{err.code}: {err.message}")
    return frozen


def _validate_mul_inputs(
    rows: int,
    cols: int,
    rhs_rows: int,
    rhs_cols: int,
    zero_val: object,
    limits: OperationLimits,
) -> MatrixError | None:
    zero_err = _reject_non_exact_entry(zero_val)
    if zero_err is not None:
        return zero_err
    if cols != rhs_rows:
        return MatrixError(
            "DIMENSION_MISMATCH", f"Left cols {cols} != right rows {rhs_rows}"
        )
    out_elems = rows * rhs_cols
    if out_elems > limits.max_elements:
        return MatrixError(
            "ALLOCATION_LIMIT_EXCEEDED", f"{out_elems} > {limits.max_elements}"
        )
    scalar_ops = out_elems * cols * 2
    if scalar_ops > limits.max_scalar_ops:
        return MatrixError(
            "OPERATION_LIMIT_EXCEEDED", f"{scalar_ops} > {limits.max_scalar_ops}"
        )
    return None


def _validate_mul_vec_inputs(
    rows: int,
    cols: int,
    vec: Sequence[object],
    zero_val: object,
    limits: OperationLimits,
) -> MatrixError | None:
    zero_err = _reject_non_exact_entry(zero_val)
    if zero_err is not None:
        return zero_err
    if len(vec) != cols:
        return MatrixError("DIMENSION_MISMATCH", f"cols {cols} != vec len {len(vec)}")
    if rows > limits.max_elements:
        return MatrixError("ALLOCATION_LIMIT_EXCEEDED", f"{rows} > {limits.max_elements}")
    scalar_ops = rows * cols * 2
    if scalar_ops > limits.max_scalar_ops:
        return MatrixError(
            "OPERATION_LIMIT_EXCEEDED", f"{scalar_ops} > {limits.max_scalar_ops}"
        )
    for item in vec:
        err = _reject_non_exact_entry(item)
        if err is not None:
            return err
    return None


@dataclass(frozen=True, slots=True)
class BasicMatrix(Generic[T]):
    """Immutable row-major dense matrix refusing float, complex, and bool entries."""

    _rows: int
    _cols: int
    _data: tuple[T, ...]

    def __post_init__(self) -> None:
        r_int, c_int = _validate_direct_dims(self._rows, self._cols)
        frozen = _freeze_and_validate_storage(r_int * c_int, self._data)
        object.__setattr__(self, "_data", frozen)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, BasicMatrix):
            return False
        return (self._rows, self._cols, self._data) == (
            other._rows,
            other._cols,
            other._data,
        )

    def __hash__(self) -> int:
        return hash((BasicMatrix, self._rows, self._cols, self._data))

    def rows(self) -> int:
        return self._rows

    def cols(self) -> int:
        return self._cols

    def shape(self) -> tuple[int, int]:
        return (self._rows, self._cols)

    def as_slice(self) -> tuple[T, ...]:
        return self._data

    @classmethod
    def from_row_major(
        cls, rows: int, cols: int, data: Sequence[T]
    ) -> Result[BasicMatrix[T], MatrixError]:
        return cls.from_row_major_with_limit(rows, cols, data, sys.maxsize)

    @classmethod
    def from_row_major_with_limit(
        cls, rows: int, cols: int, data: Sequence[T], max_elements: int
    ) -> Result[BasicMatrix[T], MatrixError]:
        exp_res = _check_dims_and_limit(rows, cols, max_elements)
        if isinstance(exp_res, Err):
            return exp_res
        items = tuple(data)
        if len(items) != exp_res.value:
            return Err(
                MatrixError(
                    "SHAPE_MISMATCH",
                    f"Shape ({rows}, {cols}) requires {exp_res.value} entries, got {len(items)}",
                ),
                refusal=True,
            )
        for item in items:
            err = _reject_non_exact_entry(item)
            if err is not None:
                return Err(err, refusal=True)
        return Ok(cls(_rows=rows, _cols=cols, _data=items))

    @classmethod
    def from_rows(cls, rows_seq: Sequence[Sequence[T]]) -> Result[BasicMatrix[T], MatrixError]:
        if len(rows_seq) == 0:
            return cls.from_row_major(0, 0, ())
        cols = len(rows_seq[0])
        flat: list[T] = []
        for r_idx, row in enumerate(rows_seq):
            if len(row) != cols:
                return Err(
                    MatrixError(
                        "SHAPE_MISMATCH",
                        f"Ragged row {r_idx}: expected {cols} cols, got {len(row)}",
                    ),
                    refusal=True,
                )
            flat.extend(row)
        return cls.from_row_major(len(rows_seq), cols, flat)

    @classmethod
    def try_from_fn(
        cls, rows: int, cols: int, func: Callable[[int, int], T]
    ) -> Result[BasicMatrix[T], MatrixError]:
        return cls.try_from_fn_with_limit(rows, cols, sys.maxsize, func)

    @classmethod
    def try_from_fn_with_limit(
        cls, rows: int, cols: int, max_elements: int, func: Callable[[int, int], T]
    ) -> Result[BasicMatrix[T], MatrixError]:
        exp_res = _check_dims_and_limit(rows, cols, max_elements)
        if isinstance(exp_res, Err):
            return exp_res
        items: list[T] = []
        for r in range(rows):
            for c in range(cols):
                val = func(r, c)
                err = _reject_non_exact_entry(val)
                if err is not None:
                    return Err(err, refusal=True)
                items.append(val)
        return Ok(cls(_rows=rows, _cols=cols, _data=tuple(items)))

    @classmethod
    def zero(
        cls, rows: int, cols: int, zero_val: T, max_elements: int = sys.maxsize
    ) -> Result[BasicMatrix[T], MatrixError]:
        z_err = _reject_non_exact_entry(zero_val)
        if z_err is not None:
            return Err(z_err, refusal=True)
        return cls.try_from_fn_with_limit(rows, cols, max_elements, lambda _r, _c: zero_val)

    @classmethod
    def identity(
        cls, dim: int, zero_val: T, one_val: T, max_elements: int = sys.maxsize
    ) -> Result[BasicMatrix[T], MatrixError]:
        for seed in (zero_val, one_val):
            seed_err = _reject_non_exact_entry(seed)
            if seed_err is not None:
                return Err(seed_err, refusal=True)
        return cls.try_from_fn_with_limit(
            dim, dim, max_elements, lambda r, c: one_val if r == c else zero_val
        )

    def get(self, row: int, col: int) -> Result[T, MatrixError]:
        if (
            isinstance(row, bool)
            or isinstance(col, bool)
            or row < 0
            or col < 0
            or row >= self._rows
            or col >= self._cols
        ):
            return Err(
                MatrixError(
                    "INDEX_OUT_OF_BOUNDS",
                    f"Index ({row}, {col}) out of bounds for shape ({self._rows}, {self._cols})",
                ),
                refusal=True,
            )
        return Ok(self._data[row * self._cols + col])

    def entry(self, row: int, col: int) -> T:
        res = self.get(row, col)
        if isinstance(res, Err):
            raise IndexError(f"{res.error.code}: {res.error.message}")
        return res.value

    def try_transpose(self) -> Result[BasicMatrix[T], MatrixError]:
        return self.try_transpose_with_limit(sys.maxsize)

    def try_transpose_with_limit(
        self, max_elements: int
    ) -> Result[BasicMatrix[T], MatrixError]:
        return BasicMatrix.try_from_fn_with_limit(
            self._cols,
            self._rows,
            max_elements,
            lambda r, c: self._data[c * self._cols + r],
        )

    def map(self, func: Callable[[T], U]) -> Result[BasicMatrix[U], MatrixError]:
        mapped: list[U] = []
        for item in self._data:
            out = func(item)
            err = _reject_non_exact_entry(out)
            if err is not None:
                return Err(err, refusal=True)
            mapped.append(out)
        return Ok(BasicMatrix(_rows=self._rows, _cols=self._cols, _data=tuple(mapped)))

    def checked_add_with_limit(
        self: BasicMatrix[R],
        rhs: BasicMatrix[R],
        limits: OperationLimits,
    ) -> Result[BasicMatrix[R], MatrixError]:
        if self.shape() != rhs.shape():
            return Err(
                MatrixError("SHAPE_MISMATCH", f"{self.shape()} != {rhs.shape()}"),
                refusal=True,
            )
        n_elem = len(self._data)
        if n_elem > limits.max_elements:
            return Err(
                MatrixError("ALLOCATION_LIMIT_EXCEEDED", f"{n_elem} > {limits.max_elements}"),
                refusal=True,
            )
        if n_elem > limits.max_scalar_ops:
            return Err(
                MatrixError("OPERATION_LIMIT_EXCEEDED", f"{n_elem} > {limits.max_scalar_ops}"),
                refusal=True,
            )
        out = tuple(a + b for a, b in zip(self._data, rhs._data, strict=True))
        return BasicMatrix.from_row_major(self._rows, self._cols, out)

    def add(self: BasicMatrix[R], rhs: BasicMatrix[R]) -> Result[BasicMatrix[R], MatrixError]:
        return self.checked_add_with_limit(rhs, OperationLimits.unlimited())

    def checked_sub_with_limit(
        self: BasicMatrix[R],
        rhs: BasicMatrix[R],
        limits: OperationLimits,
    ) -> Result[BasicMatrix[R], MatrixError]:
        if self.shape() != rhs.shape():
            return Err(
                MatrixError("SHAPE_MISMATCH", f"{self.shape()} != {rhs.shape()}"),
                refusal=True,
            )
        n_elem = len(self._data)
        if n_elem > limits.max_elements:
            return Err(
                MatrixError("ALLOCATION_LIMIT_EXCEEDED", f"{n_elem} > {limits.max_elements}"),
                refusal=True,
            )
        if n_elem > limits.max_scalar_ops:
            return Err(
                MatrixError("OPERATION_LIMIT_EXCEEDED", f"{n_elem} > {limits.max_scalar_ops}"),
                refusal=True,
            )
        out = tuple(a - b for a, b in zip(self._data, rhs._data, strict=True))
        return BasicMatrix.from_row_major(self._rows, self._cols, out)

    def sub(self: BasicMatrix[R], rhs: BasicMatrix[R]) -> Result[BasicMatrix[R], MatrixError]:
        return self.checked_sub_with_limit(rhs, OperationLimits.unlimited())

    def checked_mul_with_limits(
        self: BasicMatrix[R],
        rhs: BasicMatrix[R],
        zero_val: R,
        limits: OperationLimits,
    ) -> Result[BasicMatrix[R], MatrixError]:
        pre_err = _validate_mul_inputs(
            self._rows, self._cols, rhs._rows, rhs._cols, zero_val, limits
        )
        if pre_err is not None:
            return Err(pre_err, refusal=True)
        data: list[R] = []
        for r in range(self._rows):
            for c in range(rhs._cols):
                acc: R = zero_val
                for k in range(self._cols):
                    acc = acc + (self._data[r * self._cols + k] * rhs._data[k * rhs._cols + c])
                data.append(acc)
        return BasicMatrix.from_row_major(self._rows, rhs._cols, data)

    def mul(
        self: BasicMatrix[R], rhs: BasicMatrix[R], zero_val: R
    ) -> Result[BasicMatrix[R], MatrixError]:
        return self.checked_mul_with_limits(rhs, zero_val, OperationLimits.unlimited())

    def checked_mul_vec_with_limits(
        self: BasicMatrix[R], vec: Sequence[R], zero_val: R, limits: OperationLimits
    ) -> Result[tuple[R, ...], MatrixError]:
        pre_err = _validate_mul_vec_inputs(
            self._rows, self._cols, vec, zero_val, limits
        )
        if pre_err is not None:
            return Err(pre_err, refusal=True)
        out: list[R] = []
        for r in range(self._rows):
            acc: R = zero_val
            for c in range(self._cols):
                acc = acc + (self._data[r * self._cols + c] * vec[c])
            out_err = _reject_non_exact_entry(acc)
            if out_err is not None:
                return Err(out_err, refusal=True)
            out.append(acc)
        return Ok(tuple(out))

    def mul_vec(
        self: BasicMatrix[R], vec: Sequence[R], zero_val: R
    ) -> Result[tuple[R, ...], MatrixError]:
        return self.checked_mul_vec_with_limits(vec, zero_val, OperationLimits.unlimited())


def _validate_gaussian_sequence(
    seq: Sequence[object],
) -> MatrixError | None:
    for item in seq:
        err = _reject_non_exact_entry(item)
        if err is not None:
            return err
        if not isinstance(item, GaussianRational):
            return MatrixError(
                "INVALID_SCALAR",
                f"Expected GaussianRational entry, got {type(item).__name__}",
            )
    return None


def adjoint(
    matrix: BasicMatrix[GaussianRational],
) -> Result[BasicMatrix[GaussianRational], MatrixError]:
    """Return conjugate transpose A^dagger over Q(i)."""
    return BasicMatrix.try_from_fn(
        matrix.cols(),
        matrix.rows(),
        lambda r, c: matrix.entry(c, r).conjugate(),
    )


def trace_gaussian(
    matrix: BasicMatrix[GaussianRational],
) -> Result[GaussianRational, MatrixError]:
    """Return exact trace Tr(A) for a square matrix over Q(i)."""
    if matrix.rows() != matrix.cols():
        return Err(
            MatrixError("NOT_SQUARE", f"Trace requires square matrix, got {matrix.shape()}"),
            refusal=True,
        )
    acc = GaussianRational.zero()
    for idx in range(matrix.rows()):
        acc = acc + matrix.entry(idx, idx)
    return Ok(acc)


def hs_inner(
    left: BasicMatrix[GaussianRational], right: BasicMatrix[GaussianRational]
) -> Result[GaussianRational, MatrixError]:
    """Return Hilbert-Schmidt inner product Tr(left^dagger right) over Q(i)."""
    if left.shape() != right.shape():
        return Err(
            MatrixError("SHAPE_MISMATCH", f"{left.shape()} != {right.shape()}"),
            refusal=True,
        )
    acc = GaussianRational.zero()
    for a_ij, b_ij in zip(left.as_slice(), right.as_slice(), strict=True):
        acc = acc + (a_ij.conjugate() * b_ij)
    return Ok(acc)


def outer_product(
    ket: Sequence[GaussianRational], bra: Sequence[GaussianRational]
) -> Result[BasicMatrix[GaussianRational], MatrixError]:
    """Return |ket><bra| with entry (i, j) = ket[i] * conj(bra[j])."""
    for seq in (ket, bra):
        seq_err = _validate_gaussian_sequence(seq)
        if seq_err is not None:
            return Err(seq_err, refusal=True)
    return BasicMatrix.try_from_fn(
        len(ket),
        len(bra),
        lambda r, c: ket[r] * bra[c].conjugate(),
    )


def hermitian_violation(
    matrix: BasicMatrix[GaussianRational],
) -> Result[tuple[int, int] | None, MatrixError]:
    """Return first upper-triangle index (r, c) where A[r,c] != conj(A[c,r]), or None."""
    if matrix.rows() != matrix.cols():
        return Err(
            MatrixError("NOT_SQUARE", f"Hermitian check requires square shape: {matrix.shape()}"),
            refusal=True,
        )
    dim = matrix.rows()
    for r in range(dim):
        for c in range(r, dim):
            if matrix.entry(r, c) != matrix.entry(c, r).conjugate():
                return Ok((r, c))
    return Ok(None)


def hermitian_form(
    matrix: BasicMatrix[GaussianRational], vec: Sequence[GaussianRational]
) -> Result[GaussianRational, MatrixError]:
    """Evaluate v^dagger A v over Q(i)."""
    if matrix.rows() != matrix.cols():
        return Err(MatrixError("NOT_SQUARE", f"Not square: {matrix.shape()}"), refusal=True)
    seq_err = _validate_gaussian_sequence(vec)
    if seq_err is not None:
        return Err(seq_err, refusal=True)
    mv_res = matrix.mul_vec(vec, GaussianRational.zero())
    if isinstance(mv_res, Err):
        return mv_res
    acc = GaussianRational.zero()
    for v_i, av_i in zip(vec, mv_res.value, strict=True):
        acc = acc + (v_i.conjugate() * av_i)
    return Ok(acc)


@dataclass(frozen=True, slots=True)
class HermitianLdlt:
    """Result of exact Hermitian A = L D L^dagger factorization over Q(i)."""

    unit_lower: BasicMatrix[GaussianRational]
    pivots: tuple[Fraction, ...]
    outcome_kind: str
    step: int | None = None
    row: int | None = None
    witness: tuple[GaussianRational, ...] = ()

    def __post_init__(self) -> None:
        if not isinstance(self.unit_lower, BasicMatrix):
            raise TypeError("HermitianLdlt unit_lower must be a BasicMatrix")
        frozen_pivots = tuple(self.pivots)
        frozen_witness = tuple(self.witness)
        for piv in frozen_pivots:
            if type(piv) is not Fraction:
                raise TypeError("HermitianLdlt pivots must be exact Fraction instances")
        for wit in frozen_witness:
            if not isinstance(wit, GaussianRational):
                raise TypeError("HermitianLdlt witness entries must be GaussianRational")
        object.__setattr__(self, "pivots", frozen_pivots)
        object.__setattr__(self, "witness", frozen_witness)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, HermitianLdlt):
            return False
        return (
            self.unit_lower,
            self.pivots,
            self.outcome_kind,
            self.step,
            self.row,
            self.witness,
        ) == (
            other.unit_lower,
            other.pivots,
            other.outcome_kind,
            other.step,
            other.row,
            other.witness,
        )

    def __hash__(self) -> int:
        return hash(
            (
                HermitianLdlt,
                self.unit_lower,
                self.pivots,
                self.outcome_kind,
                self.step,
                self.row,
                self.witness,
            )
        )

    def is_positive_semidefinite(self) -> bool:
        return self.outcome_kind == "POSITIVE_SEMIDEFINITE"

    def partial_product(self) -> Result[BasicMatrix[GaussianRational], MatrixError]:
        """Evaluate L D L^dagger from stored factors (partial when stopped early)."""
        n = len(self.pivots)
        diag_res = BasicMatrix.try_from_fn(
            n,
            n,
            lambda r, c: (
                GaussianRational(self.pivots[r], Fraction(0, 1))
                if r == c
                else GaussianRational.zero()
            ),
        )
        if isinstance(diag_res, Err):
            return diag_res
        ld_res = self.unit_lower.mul(diag_res.value, GaussianRational.zero())
        if isinstance(ld_res, Err):
            return ld_res
        adj_res = adjoint(self.unit_lower)
        if isinstance(adj_res, Err):
            return adj_res
        return ld_res.value.mul(adj_res.value, GaussianRational.zero())

    def reconstruct(self) -> Result[BasicMatrix[GaussianRational], MatrixError]:
        """Reconstruct A = L D L^dagger when completed; refuse stopped factorizations."""
        if not self.is_positive_semidefinite():
            return Err(
                MatrixError(
                    "INCOMPLETE_FACTORIZATION",
                    f"Factorization stopped early ({self.outcome_kind} at step {self.step}); "
                    "stored L and D do not factor the input matrix",
                ),
                refusal=True,
            )
        return self.partial_product()


def _ldl_coupling(
    lower: list[list[GaussianRational]],
    pivots: list[Fraction],
    i: int,
    j: int,
) -> GaussianRational:
    acc = GaussianRational.zero()
    for k in range(j):
        dk = GaussianRational(pivots[k], Fraction(0, 1))
        acc = acc + (lower[i][k] * dk * lower[j][k].conjugate())
    return acc


def _solve_unit_lower_adjoint(
    lower: list[list[GaussianRational]], rhs: list[GaussianRational]
) -> tuple[GaussianRational, ...]:
    n = len(rhs)
    sol = [GaussianRational.zero() for _ in range(n)]
    for i in range(n - 1, -1, -1):
        acc = rhs[i]
        for m in range(i + 1, n):
            acc = acc - (lower[m][i].conjugate() * sol[m])
        sol[i] = acc
    return tuple(sol)


def _check_zero_pivot_schur_column(
    matrix: BasicMatrix[GaussianRational],
    lower: list[list[GaussianRational]],
    pivots: list[Fraction],
    j: int,
    n: int,
) -> tuple[int, tuple[GaussianRational, ...]] | None:
    for i in range(j + 1, n):
        schur_ij = matrix.entry(i, j) - _ldl_coupling(lower, pivots, i, j)
        if not schur_ij.is_zero():
            schur_ii = matrix.entry(i, i) - _ldl_coupling(lower, pivots, i, i)
            two = GaussianRational.new(2, 0)
            inv_denom = (two * schur_ij).try_inv()
            if inv_denom is None:
                continue
            x_val = (-(schur_ii + GaussianRational.one())) * inv_denom
            rhs = [GaussianRational.zero() for _ in range(n)]
            rhs[j] = x_val
            rhs[i] = GaussianRational.one()
            return (i, _solve_unit_lower_adjoint(lower, rhs))
    return None


def _ldl_step(
    matrix: BasicMatrix[GaussianRational],
    lower: list[list[GaussianRational]],
    pivots: list[Fraction],
    j: int,
    n: int,
) -> tuple[str, int, int | None, tuple[GaussianRational, ...]] | None:
    piv_g = matrix.entry(j, j) - _ldl_coupling(lower, pivots, j, j)
    pivots[j] = piv_g.re
    if piv_g.re < 0:
        rhs = [GaussianRational.zero() for _ in range(n)]
        rhs[j] = GaussianRational.one()
        return ("NEGATIVE_PIVOT", j, None, _solve_unit_lower_adjoint(lower, rhs))
    if piv_g.re == 0:
        bad_col = _check_zero_pivot_schur_column(matrix, lower, pivots, j, n)
        if bad_col is not None:
            return ("ZERO_PIVOT_WITH_NONZERO_COLUMN", j, bad_col[0], bad_col[1])
        return None
    inv_piv = GaussianRational(Fraction(1, 1) / piv_g.re, Fraction(0, 1))
    for i in range(j + 1, n):
        schur_ij = matrix.entry(i, j) - _ldl_coupling(lower, pivots, i, j)
        lower[i][j] = schur_ij * inv_piv
    return None


def hermitian_ldl(
    matrix: BasicMatrix[GaussianRational],
) -> Result[HermitianLdlt, MatrixError]:
    """Exact Hermitian A = L D L^dagger over Q(i) emitting negative witnesses when not PSD."""
    viol_res = hermitian_violation(matrix)
    if isinstance(viol_res, Err):
        return viol_res
    if viol_res.value is not None:
        r_bad, c_bad = viol_res.value
        return Err(
            MatrixError("NOT_HERMITIAN", f"Entry ({r_bad}, {c_bad}) violates A == A^dagger"),
            refusal=True,
        )
    n = matrix.rows()
    lower = [
        [GaussianRational.one() if r == c else GaussianRational.zero() for c in range(n)]
        for r in range(n)
    ]
    pivots = [Fraction(0, 1) for _ in range(n)]
    for j in range(n):
        early = _ldl_step(matrix, lower, pivots, j, n)
        if early is not None:
            l_res = BasicMatrix.from_rows(lower)
            if isinstance(l_res, Err):
                return l_res
            return Ok(
                HermitianLdlt(
                    unit_lower=l_res.value,
                    pivots=tuple(pivots),
                    outcome_kind=early[0],
                    step=early[1],
                    row=early[2],
                    witness=early[3],
                )
            )
    l_res = BasicMatrix.from_rows(lower)
    if isinstance(l_res, Err):
        return l_res
    return Ok(
        HermitianLdlt(
            unit_lower=l_res.value,
            pivots=tuple(pivots),
            outcome_kind="POSITIVE_SEMIDEFINITE",
        )
    )


__all__ = [
    "BasicMatrix",
    "ExactRingElement",
    "GaussianRational",
    "HermitianLdlt",
    "MatrixError",
    "OperationLimits",
    "adjoint",
    "coerce_exact_fraction",
    "hermitian_form",
    "hermitian_ldl",
    "hermitian_violation",
    "hs_inner",
    "outer_product",
    "trace_gaussian",
]
