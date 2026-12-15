"""Port of ``omega_solvers/src/algebra/solver_groebner_basis.rs``.

Groebner basis computation via Buchberger's algorithm with grevlex ordering.
Uses exact rational arithmetic (``fractions.Fraction``).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import List, Optional, Tuple


@dataclass(frozen=True)
class Monomial:
    """Multivariate monomial x0^e0 * x1^e1 * ... * xk^ek."""

    exponents: Tuple[int, ...]

    @staticmethod
    def new(exponents: List[int]) -> "Monomial":
        return Monomial(exponents=tuple(exponents))

    def total_degree(self) -> int:
        return sum(self.exponents)

    def arity(self) -> int:
        return len(self.exponents)

    def multiply(self, other: "Monomial") -> "Monomial":
        max_len = max(len(self.exponents), len(other.exponents))
        result = []
        for i in range(max_len):
            a = self.exponents[i] if i < len(self.exponents) else 0
            b = other.exponents[i] if i < len(other.exponents) else 0
            result.append(a + b)
        return Monomial.new(result)

    def divide(self, other: "Monomial") -> Optional["Monomial"]:
        max_len = max(len(self.exponents), len(other.exponents))
        result = []
        for i in range(max_len):
            a = self.exponents[i] if i < len(self.exponents) else 0
            b = other.exponents[i] if i < len(other.exponents) else 0
            if a < b:
                return None
            result.append(a - b)
        return Monomial.new(result)

    def extend_to(self, n: int) -> "Monomial":
        exps = list(self.exponents)
        while len(exps) < n:
            exps.append(0)
        return Monomial.new(exps)

    def _cmp_key(self) -> Tuple[int, ...]:
        """Grevlex: first total degree, then reverse-lex tiebreak."""
        deg = self.total_degree()
        # For reverse-lex tiebreak, negate the reversed exponents
        reversed_neg = tuple(
            -self.exponents[i] if i < len(self.exponents) else 0
            for i in range(len(self.exponents) - 1, -1, -1)
        )
        return (deg, *reversed_neg)

    def __lt__(self, other: "Monomial") -> bool:
        return self._cmp_key() < other._cmp_key()

    def __le__(self, other: "Monomial") -> bool:
        return self._cmp_key() <= other._cmp_key()

    def __gt__(self, other: "Monomial") -> bool:
        return self._cmp_key() > other._cmp_key()

    def __ge__(self, other: "Monomial") -> bool:
        return self._cmp_key() >= other._cmp_key()


@dataclass
class Polynomial:
    """Multivariate polynomial with exact rational coefficients."""

    terms: List[Tuple[Fraction, Monomial]]

    @staticmethod
    def new(terms: List[Tuple[Fraction, Monomial]]) -> "Polynomial":
        filtered = [(c, m) for c, m in terms if c != 0]
        filtered.sort(key=lambda t: t[1]._cmp_key(), reverse=True)
        # Group like terms
        grouped: List[Tuple[Fraction, Monomial]] = []
        for c, m in filtered:
            if grouped and grouped[-1][1] == m:
                grouped[-1] = (grouped[-1][0] + c, m)
            else:
                grouped.append((c, m))
        grouped = [(c, m) for c, m in grouped if c != 0]
        return Polynomial(terms=grouped)

    def leading_term(self) -> Optional[Tuple[Fraction, Monomial]]:
        return self.terms[0] if self.terms else None

    def leading_monomial(self) -> Optional[Monomial]:
        lt = self.leading_term()
        return lt[1] if lt else None

    def leading_coeff(self) -> Fraction:
        lt = self.leading_term()
        return lt[0] if lt else Fraction(0)

    def is_zero(self) -> bool:
        return len(self.terms) == 0 or all(c == 0 for c, _ in self.terms)

    def monic(self) -> "Polynomial":
        lc = self.leading_coeff()
        if lc == 0:
            return Polynomial.new([])
        return Polynomial.new([(c / lc, m) for c, m in self.terms])

    def mul_monomial(self, coeff: Fraction, mono: Monomial) -> "Polynomial":
        return Polynomial.new([(c * coeff, m.multiply(mono)) for c, m in self.terms])

    def sub(self, other: "Polynomial") -> "Polynomial":
        neg = [(-c, m) for c, m in other.terms]
        return Polynomial.new(self.terms + neg)

    def reduce(self, basis: List["Polynomial"]) -> "Polynomial":
        if self.is_zero():
            return self
        lm_p = self.leading_monomial()
        lc_p = self.leading_coeff()
        if lm_p is None:
            return self
        for poly in basis:
            if poly.is_zero():
                continue
            lm_b = poly.leading_monomial()
            if lm_b is None:
                continue
            quotient_mono = lm_p.divide(lm_b)
            if quotient_mono is not None:
                lc_b = poly.leading_coeff()
                factor = lc_p / lc_b
                subtractor = poly.mul_monomial(factor, quotient_mono)
                return self.sub(subtractor).reduce(basis)
        return self


def s_polynomial(f: Polynomial, g: Polynomial) -> Polynomial:
    """Compute the S-polynomial of f and g."""
    lt_f = f.leading_term()
    lt_g = g.leading_term()
    if lt_f is None or lt_g is None:
        return Polynomial.new([])
    lc_f, lm_f = lt_f
    lc_g, lm_g = lt_g
    max_len = max(lm_f.arity(), lm_g.arity())
    lcm_exps = []
    for i in range(max_len):
        a = lm_f.exponents[i] if i < len(lm_f.exponents) else 0
        b = lm_g.exponents[i] if i < len(lm_g.exponents) else 0
        lcm_exps.append(max(a, b))
    lcm = Monomial.new(lcm_exps)
    t1 = lcm.divide(lm_f)
    t2 = lcm.divide(lm_g)
    assert t1 is not None and t2 is not None
    term1 = f.mul_monomial(Fraction(1) / lc_f, t1)
    term2 = g.mul_monomial(Fraction(1) / lc_g, t2)
    return term1.sub(term2)


@dataclass
class GroebnerState:
    """Immutable snapshot of Buchberger algorithm state."""

    basis_polynomials: List[Polynomial]
    syzygy_pairs: List[Tuple[int, int]]
    unresolved_deficit: int
    depth: int

    @staticmethod
    def try_new(initial_basis: List[Polynomial]) -> "GroebnerState":
        n = len(initial_basis)
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        return GroebnerState(
            basis_polynomials=initial_basis,
            syzygy_pairs=pairs,
            unresolved_deficit=len(pairs),
            depth=0,
        )


class GroebnerBasisSolver:
    """Groebner basis solver using Buchberger's algorithm with bounded recursion."""

    def compute_basis(self, initial_basis: List[Polynomial]) -> List[Polynomial]:
        filtered = [p for p in initial_basis if not p.is_zero()]
        monic_basis = [p.monic() for p in filtered]
        if not monic_basis:
            return [Polynomial.new([])]

        state = GroebnerState.try_new(monic_basis)
        for _ in range(1000):
            if state.unresolved_deficit == 0:
                break
            state = self._buchberger_step(state)
        return self._interreduce(state.basis_polynomials)

    @staticmethod
    def _buchberger_step(state: GroebnerState) -> GroebnerState:
        if not state.syzygy_pairs:
            return state
        new_pairs = list(state.syzygy_pairs)
        i, j = new_pairs.pop()
        new_basis = list(state.basis_polynomials)
        sp = s_polynomial(new_basis[i], new_basis[j])
        reduced = sp.reduce(new_basis)
        if not reduced.is_zero():
            new_idx = len(new_basis)
            p_monic = reduced.monic()
            for idx in range(new_idx):
                new_pairs.append((idx, new_idx))
            new_basis.append(p_monic)
        return GroebnerState(
            basis_polynomials=new_basis,
            syzygy_pairs=new_pairs,
            unresolved_deficit=len(new_pairs),
            depth=state.depth + 1,
        )

    @staticmethod
    def _interreduce(basis: List[Polynomial]) -> List[Polynomial]:
        basis = sorted(
            basis,
            key=lambda p: (p.leading_monomial() or Monomial.new([]))._cmp_key(),
            reverse=True,
        )
        result = []
        for i, p in enumerate(basis):
            others = [basis[j] for j in range(len(basis)) if j != i]
            reduced = p.reduce(others)
            if not reduced.is_zero():
                result.append(reduced.monic())
        if len(result) != len(basis):
            return GroebnerBasisSolver._interreduce(result)
        result.sort(
            key=lambda p: (p.leading_monomial() or Monomial.new([]))._cmp_key(),
            reverse=True,
        )
        return result


__all__ = [
    "Monomial",
    "Polynomial",
    "GroebnerState",
    "GroebnerBasisSolver",
    "s_polynomial",
]

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs
# Rust sha256: 0677d7b8d132b6f1227e8a0f8e2e9cd01a48eb297b548ca643f9e84fbdbbcc2e
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from typing import Any, Protocol  # noqa: E402


class _RustSurfaceMeta(type):
    def __getattr__(cls, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {cls.__name__}.{name} is not ported"
            )

        return unavailable


class _RustSurfaceObject(metaclass=_RustSurfaceMeta):
    def __getattr__(self, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {type(self).__name__}.{name} is not ported"
            )

        return unavailable


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::new"
    )


def total_degree(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``total_degree``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::total_degree"
    )


def multiply(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``multiply``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::multiply"
    )


def divide(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``divide``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::divide"
    )


def arity(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``arity``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::arity"
    )


def extend_to(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``extend_to``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::extend_to"
    )


def leading_term(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``leading_term``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::leading_term"
    )


def leading_monomial(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``leading_monomial``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::leading_monomial"
    )


def leading_coeff(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``leading_coeff``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::leading_coeff"
    )


def is_zero(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``is_zero``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::is_zero"
    )


def monic(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``monic``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::monic"
    )


def mul_monomial(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``mul_monomial``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::mul_monomial"
    )


def reduce(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``reduce``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::reduce"
    )


def try_new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::try_new"
    )


class GroebnerObservables(Protocol):
    """Structural protocol for Rust trait ``GroebnerObservables``."""

    pass


@dataclass(init=False)
class BuchbergerStepFunctor(_RustSurfaceObject):
    """Structural mirror of Rust ``BuchbergerStepFunctor``."""

    basis_polynomials: Any = None
    unresolved_deficit: Any = None
    syzygy_pairs: Any = None
    depth: Any = None

    def __init__(self, *args: Any, **kwargs: Any) -> None:
        names = ("basis_polynomials", "unresolved_deficit", "syzygy_pairs", "depth")
        if len(args) > len(names):
            raise TypeError(
                "BuchbergerStepFunctor received too many positional arguments"
            )
        for fld, value in zip(names, args):
            setattr(self, fld, value)
        for fld in names[len(args) :]:
            setattr(self, fld, kwargs.pop(fld, None))
        for fld, value in kwargs.items():
            setattr(self, fld, value)


def compute_basis(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``compute_basis``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_groebner_basis.rs::compute_basis"
    )


# END GENERATED RUST SURFACE
