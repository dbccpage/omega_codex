"""Homotopy Type Theory (HoTT) type constructors and Refusal monad mirror.

This module provides a Python representation of:
1. The Refusal monad (Result / Refusal) for Kleisli pipelines.
2. Dependent sums (Sigma types) and dependent products (Pi types).
3. Identity types representing certified paths of equivalence (homotopy paths).
"""

from typing import Any, Callable, Generic, TypeVar, Union

# Use the canonical Refusal so a HoTT-produced refusal is the same class the
# rest of the pipeline (e.g. omega_types.refusal.bind, omega_higher_category_theory)
# checks with isinstance. ``Success`` and the Success-wrapped ``Result`` below stay
# local: omega_types.refusal has no Success wrapper and dependents
# (fibration.py, invariants.py) rely on this module's Result semantics.
from omega_types.refusal import Refusal

T = TypeVar("T")
U = TypeVar("U")


class Success(Generic[T]):
    """Represents a successful computation value."""

    def __init__(self, value: T):
        self.value = value

    def __repr__(self) -> str:
        return f"Success({self.value!r})"


# Result type: Union[Success[T], Refusal]
Result = Union[Success[T], Refusal]


class SigmaType:
    """Dependent pair Type: Sigma (x : A) B(x).

    Contains a value 'first' and a dependent value 'second' where the type of
    'second' is determined by B('first').
    """

    def __init__(self, first: Any, second: Any, B_func: Callable[[Any], Any]):
        self.first = first
        self.second = second
        # Validate that second fits the type predicate defined by B_func
        type_check_result = B_func(first)
        if isinstance(type_check_result, bool):
            if not type_check_result:
                raise TypeError(f"Second element {second} does not satisfy B({first})")
        elif hasattr(type_check_result, "check"):
            if not type_check_result.check(second):
                raise TypeError(f"Second element {second} fails check for B({first})")

    def __repr__(self) -> str:
        return f"SigmaType(first={self.first!r}, second={self.second!r})"


class PiType:
    """Dependent function Type: Pi (x : A) B(x).

    Represents a function where the output type depends on the input.
    """

    def __init__(self, func: Callable[[Any], Any], B_func: Callable[[Any], Any]):
        self.func = func
        self.B_func = B_func

    def apply(self, arg: Any) -> Any:
        res = self.func(arg)
        expected_type = self.B_func(arg)
        if isinstance(expected_type, bool):
            if not expected_type:
                raise TypeError(
                    f"Result {res} of applying {arg} does not satisfy B({arg})"
                )
        elif hasattr(expected_type, "check"):
            if not expected_type.check(res):
                raise TypeError(f"Result {res} fails check for B({arg})")
        return res


class Path:
    """An inhabitant of IdentityType(A, x, y), representing a certified equivalence path."""

    def __init__(self, source: Any, target: Any, certificate: Any = None):
        self.source = source
        self.target = target
        self.certificate = certificate

    @classmethod
    def refl(cls, x: Any) -> "Path":
        """Reflexivity path: x = x."""
        return cls(x, x, certificate="refl")

    def sym(self) -> "Path":
        """Symmetry (inversion) of path: y = x."""
        return Path(self.target, self.source, certificate=("sym", self.certificate))

    def trans(self, other: "Path") -> "Path":
        """Transitivity (concatenation) of paths: if x = y and y = z, then x = z."""
        if self.target != other.source:
            raise ValueError(
                f"Cannot concatenate path from {self.source}->{self.target} with {other.source}->{other.target}"
            )
        return Path(
            self.source,
            other.target,
            certificate=("trans", self.certificate, other.certificate),
        )

    def ap(self, f: Callable[[Any], Any]) -> "Path":
        """Application of f to the path: f(x) = f(y)."""
        return Path(
            f(self.source), f(self.target), certificate=("ap", f, self.certificate)
        )

    def __repr__(self) -> str:
        return f"Path({self.source!r} == {self.target!r})"


def safe_trans(p: "Path", other: "Path") -> Union["Path", Refusal]:
    """Replay-safe concatenation mirroring ``Path.trans``.

    ``Path.trans`` raises ``ValueError`` when the paths do not compose
    (``p.target != other.source``). This wrapper catches that error and returns
    a typed ``Refusal`` instead, so a mismatched concatenation at a replay
    boundary refuses cleanly rather than crashing execution. ``Path.trans`` is
    intentionally left raising for utility-level use.
    """
    try:
        return p.trans(other)
    except ValueError as exc:
        return Refusal(
            reason=f"safe_trans: {exc}",
            details={
                "source": p.source,
                "mid": (p.target, other.source),
                "target": other.target,
            },
        )


class IdentityType:
    """Identity Type: Id_A(x, y)."""

    def __init__(self, A: Any, x: Any, y: Any):
        self.A = A
        self.x = x
        self.y = y

    def check(self, p: Any) -> bool:
        """Check if p is a valid path from x to y in type A."""
        return isinstance(p, Path) and p.source == self.x and p.target == self.y
