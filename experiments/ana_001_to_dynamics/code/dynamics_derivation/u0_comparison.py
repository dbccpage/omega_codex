"""U0 comparison (D, Z), signed completion N^(X) -> Z^(X), and zero-bit witnesses."""

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Generic, Mapping, Sequence, Tuple, TypeVar

X = TypeVar("X")
R = TypeVar("R")
W = TypeVar("W")


def _require_non_bool_int(value: int, label: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{label} must be an int (non-bool), got {type(value).__name__}")
    return value


def _require_exact_rational(value: int | Fraction, label: str) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError(f"{label} must be int or Fraction, got {type(value).__name__}")
    return Fraction(value)


@dataclass(frozen=True)
class TermsRecord:
    """Explicit declaration of supplied terms (`holds_on`) and excluded claims."""

    stage_id: str
    holds_on: Tuple[str, ...]
    supplied_inputs: Tuple[str, ...]
    derived_outputs: Tuple[str, ...]
    refused_conflations: Tuple[str, ...]


@dataclass(frozen=True)
class U0Comparison(Generic[X, R]):
    """Comparison pair (D: X x X -> R, Z: R -> bool) with N(x,y) := Z(D(x,y))."""

    difference: Callable[[X, X], R]
    zero_test: Callable[[R], bool]

    def null_test(self, x: X, y: X) -> bool:
        """Evaluate N(x, y) := Z(D(x, y))."""
        return bool(self.zero_test(self.difference(x, y)))

    def apartness(self, x: X, y: X) -> bool:
        """Evaluate A(x, y) := not N(x, y)."""
        return not self.null_test(x, y)

    def all_null(self, base: X, alternatives: Sequence[X]) -> bool:
        """Check AllNull(x) <=> forall v in V_x, Z(D(x, x_v))."""
        return all(self.null_test(base, alt) for alt in alternatives)

    def paired_virtual_work(
        self,
        base: X,
        alternatives: Sequence[X],
        covector: Callable[[R], Fraction],
    ) -> Tuple[Fraction, ...]:
        """Compute delta W_x(v) = F_x(D(x, x_v)) for each allowed alternative."""
        return tuple(_require_exact_rational(covector(self.difference(base, alt)), "work") for alt in alternatives)


@dataclass(frozen=True)
class AnchoredIntegerComparison:
    """Additive integer comparison D(x, z) = D(x, y) + D(y, z) anchored at o."""

    potential: Mapping[str, int]
    anchor: str

    def __post_init__(self) -> None:
        if self.anchor not in self.potential:
            raise ValueError(f"anchor {self.anchor!r} missing from potential domain")
        for key, val in self.potential.items():
            _require_non_bool_int(val, f"potential[{key!r}]")

    def difference(self, x: str, y: str) -> int:
        """Return D(x, y) = c(y) - c(x) where c(z) = D(anchor, z)."""
        c_x = self.potential[x] - self.potential[self.anchor]
        c_y = self.potential[y] - self.potential[self.anchor]
        return c_y - c_x

    def to_u0_comparison(self) -> U0Comparison[str, int]:
        """Build the U0Comparison (D, r -> r == 0)."""
        return U0Comparison(difference=self.difference, zero_test=lambda r: r == 0)


@dataclass(frozen=True)
class SignedCompletion:
    """Formal signed completion N^(X) -> Z^(X) via pairs (pos, neg) modulo (pos + neg_other)."""

    pos: Mapping[str, int]
    neg: Mapping[str, int]

    def __post_init__(self) -> None:
        for label, mapping in (("pos", self.pos), ("neg", self.neg)):
            for key, val in mapping.items():
                _require_non_bool_int(val, f"{label}[{key!r}]")
                if val < 0:
                    raise ValueError(f"{label}[{key!r}] must be non-negative in N^(X), got {val}")

    def support(self) -> Tuple[str, ...]:
        """Return sorted finite support keys."""
        keys = set(self.pos.keys()) | set(self.neg.keys())
        return tuple(sorted(keys))

    def to_signed_dict(self) -> dict[str, int]:
        """Reduce (pos, neg) in N^(X) x N^(X) to canonical coefficients in Z^(X)."""
        result: dict[str, int] = {}
        for key in self.support():
            coeff = self.pos.get(key, 0) - self.neg.get(key, 0)
            if coeff != 0:
                result[key] = coeff
        return result

    def add(self, other: "SignedCompletion") -> "SignedCompletion":
        """Add two elements in Z^(X) using their N^(X) x N^(X) representatives."""
        keys = set(self.support()) | set(other.support())
        pos = {k: self.pos.get(k, 0) + other.pos.get(k, 0) for k in keys}
        neg = {k: self.neg.get(k, 0) + other.neg.get(k, 0) for k in keys}
        return SignedCompletion(pos=pos, neg=neg)

    def negate(self) -> "SignedCompletion":
        """Additive inverse in Z^(X): swap positive and negative multisets."""
        return SignedCompletion(pos=dict(self.neg), neg=dict(self.pos))

    def equivalent(self, other: "SignedCompletion") -> bool:
        """Grothendieck equivalence: pos_1 + neg_2 == pos_2 + neg_1 in N^(X)."""
        keys = set(self.support()) | set(other.support())
        return all(
            self.pos.get(k, 0) + other.neg.get(k, 0) == other.pos.get(k, 0) + self.neg.get(k, 0)
            for k in keys
        )


def check_signed_residual_vs_zero_bit() -> dict[str, object]:
    """Verify DYN-01 separation: 0 -> 1 and 0 -> -1 share zero-bit False yet opposite signs."""
    comp = U0Comparison(difference=lambda a, b: b - a, zero_test=lambda r: r == 0)
    diag = comp.null_test(0, 0)
    r_plus = comp.difference(0, 1)
    r_minus = comp.difference(0, -1)
    z_plus = comp.null_test(0, 1)
    z_minus = comp.null_test(0, -1)
    if not diag:
        raise ValueError("diagonal null test failed")
    if z_plus or z_minus or z_plus != z_minus:
        raise ValueError("expected identical non-zero verdicts for 0->1 and 0->-1")
    if r_plus != -r_minus or r_plus == r_minus:
        raise ValueError("expected opposite signed residuals")
    return {
        "diagonal_null": diag,
        "residuals": (r_plus, r_minus),
        "zero_verdicts": (z_plus, z_minus),
        "sign_lost_by_zero_verdict": True,
    }


def check_vertical_displacement_horizontal_force() -> dict[str, object]:
    """Verify DYN-01 covector mismatch: vertical displacement yields zero work against horizontal force."""
    comp: U0Comparison[Tuple[Fraction, Fraction], Tuple[Fraction, Fraction]] = U0Comparison(
        difference=lambda a, b: (b[0] - a[0], b[1] - a[1]),
        zero_test=lambda r: r[0] == 0 and r[1] == 0,
    )
    base = (Fraction(0), Fraction(0))
    vertical_alt = (Fraction(0), Fraction(1))
    horizontal_force = lambda r: Fraction(1) * r[0] + Fraction(0) * r[1]
    disp_is_zero = comp.null_test(base, vertical_alt)
    work = comp.paired_virtual_work(base, [vertical_alt], horizontal_force)[0]
    work_is_zero = work == 0
    if disp_is_zero or not work_is_zero:
        raise ValueError("expected nonzero displacement with zero horizontal work")
    return {
        "displacement": comp.difference(base, vertical_alt),
        "displacement_null": disp_is_zero,
        "horizontal_work": work,
        "work_null": work_is_zero,
        "verdicts_coincide": disp_is_zero == work_is_zero,
    }
