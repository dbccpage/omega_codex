import threading
from abc import ABC, abstractmethod
from typing import Generic, TypeVar, List, Optional, Any, Callable
from dataclasses import dataclass

# Generic type variables for Carrier and Difference
CarrierT = TypeVar("CarrierT")
DiffT = TypeVar("DiffT")

_carrier_counter_lock = threading.Lock()
_carrier_counter = 0


def next_carrier_id() -> int:
    global _carrier_counter
    with _carrier_counter_lock:
        val = _carrier_counter
        _carrier_counter += 1
        return val


class PrimitiveDifference(ABC, Generic[CarrierT, DiffT]):
    """The primitive difference: δ over carrier A valued in B, plus Zero predicate."""

    @abstractmethod
    def delta(self, x: CarrierT, y: CarrierT) -> DiffT:
        """δ : A → A → B."""
        pass

    @abstractmethod
    def zero(self, d: DiffT) -> bool:
        """Zero : B → Prop — does this difference count as no difference?"""
        pass

    def zero_rel(self, x: CarrierT, y: CarrierT) -> bool:
        """ZeroRel x y := Zero(δ x y)."""
        return self.zero(self.delta(x, y))


class QuotientClass:
    """An opaque, carrier-branded quotient class."""

    def __init__(self, carrier_id: int, index: int) -> None:
        self._carrier_id = carrier_id
        self._index = index

    @property
    def index(self) -> int:
        return self._index

    @property
    def carrier_id(self) -> int:
        return self._carrier_id

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QuotientClass):
            return NotImplemented
        return self._carrier_id == other._carrier_id and self._index == other._index

    def __hash__(self) -> int:
        return hash((self._carrier_id, self._index))

    def __repr__(self) -> str:
        return f"QuotientClass(carrier_id={self._carrier_id}, index={self._index})"


# Failure of finite checks exceptions
class PrimitiveDifferenceError(Exception):
    """Base exception for primitive difference validation failures."""

    pass


class ZeroReflexivityFailure(PrimitiveDifferenceError):
    def __init__(self, x: int) -> None:
        super().__init__(f"ZeroRel(x,x) is false at domain index {x}")
        self.x = x


class ZeroSymmetryFailure(PrimitiveDifferenceError):
    def __init__(self, x: int, y: int) -> None:
        super().__init__(
            f"ZeroRel(x,y) holds but ZeroRel(y,x) does not at domain indices x={x}, y={y}"
        )
        self.x = x
        self.y = y


class ZeroTransitivityFailure(PrimitiveDifferenceError):
    def __init__(self, x: int, y: int, z: int) -> None:
        super().__init__(
            f"ZeroRel(x,y) and ZeroRel(y,z) hold but ZeroRel(x,z) does not at domain indices x={x}, y={y}, z={z}"
        )
        self.x = x
        self.y = y
        self.z = z


class DeltaCongruenceFailure(PrimitiveDifferenceError):
    def __init__(self, x: int, x_prime: int, y: int, y_prime: int) -> None:
        super().__init__(
            f"x~x' and y~y' but δ(x,y) != δ(x',y') at domain indices x={x}, x_prime={x_prime}, y={y}, y_prime={y_prime}"
        )
        self.x = x
        self.x_prime = x_prime
        self.y = y
        self.y_prime = y_prime


class PairCongruenceFailure(PrimitiveDifferenceError):
    def __init__(self, x: int, y: int) -> None:
        super().__init__(
            f"The joint observable (φ, ψ) disagrees on zero-related domain pair ({x}, {y})"
        )
        self.x = x
        self.y = y


@dataclass(frozen=True)
class ZeroLawWitness:
    domain_len: int


@dataclass(frozen=True)
class DeltaCongruenceWitness:
    domain_len: int


@dataclass(frozen=True)
class PairDescentWitness:
    domain_len: int


@dataclass(frozen=True)
class PairObstructionWitness:
    x: int
    y: int


@dataclass(frozen=True)
class LocalGlobalPairObstruction:
    left_descends: bool
    right_descends: bool
    pair_descends: bool
    counterexample: Optional[PairObstructionWitness]


class FiniteCarrier(Generic[CarrierT, DiffT]):
    """A raw (unvalidated) finite carrier."""

    def __init__(
        self, diff: PrimitiveDifference[CarrierT, DiffT], domain: List[CarrierT]
    ) -> None:
        self.diff = diff
        self.domain = domain

    def domain_len(self) -> int:
        return len(self.domain)

    def validate_zero_laws(self) -> ZeroLawWitness:
        n = len(self.domain)
        for x in range(n):
            if not self.diff.zero_rel(self.domain[x], self.domain[x]):
                raise ZeroReflexivityFailure(x)

        for x in range(n):
            for y in range(n):
                if self.diff.zero_rel(
                    self.domain[x], self.domain[y]
                ) and not self.diff.zero_rel(self.domain[y], self.domain[x]):
                    raise ZeroSymmetryFailure(x, y)

        for x in range(n):
            for y in range(n):
                for z in range(n):
                    if (
                        self.diff.zero_rel(self.domain[x], self.domain[y])
                        and self.diff.zero_rel(self.domain[y], self.domain[z])
                        and not self.diff.zero_rel(self.domain[x], self.domain[z])
                    ):
                        raise ZeroTransitivityFailure(x, y, z)

        return ZeroLawWitness(domain_len=n)

    def try_validate(self) -> "ValidatedFiniteCarrier[CarrierT, DiffT]":
        self.validate_zero_laws()
        reps = compute_reps(self.diff, self.domain)
        carrier_id = next_carrier_id()
        return ValidatedFiniteCarrier(self.diff, self.domain, reps, carrier_id)


def compute_reps(
    diff: PrimitiveDifference[CarrierT, DiffT], domain: List[CarrierT]
) -> List[int]:
    reps: List[int] = []
    for i, x in enumerate(domain):
        if not any(diff.zero_rel(domain[r], x) for r in reps):
            reps.append(i)
    return reps


class ValidatedFiniteCarrier(Generic[CarrierT, DiffT]):
    """A finite carrier whose ZeroRel has been verified an equivalence."""

    def __init__(
        self,
        diff: PrimitiveDifference[CarrierT, DiffT],
        domain: List[CarrierT],
        reps: List[int],
        carrier_id: int,
    ) -> None:
        self.diff = diff
        self.domain = domain
        self.reps = reps
        self.carrier_id = carrier_id

    @classmethod
    def try_new(
        cls, diff: PrimitiveDifference[CarrierT, DiffT], domain: List[CarrierT]
    ) -> "ValidatedFiniteCarrier[CarrierT, DiffT]":
        return FiniteCarrier(diff, domain).try_validate()

    def num_classes(self) -> int:
        return len(self.reps)

    def domain_len(self) -> int:
        return len(self.domain)

    def brand(self, index: int) -> QuotientClass:
        return QuotientClass(carrier_id=self.carrier_id, index=index)

    def residual_quotient(self) -> List[QuotientClass]:
        return [self.brand(ci) for ci in range(len(self.reps))]

    def class_of_index(self, i: int) -> Optional[QuotientClass]:
        if i >= len(self.domain):
            return None
        for ci, r in enumerate(self.reps):
            if self.diff.zero_rel(self.domain[r], self.domain[i]):
                return self.brand(ci)
        return None

    def class_of_value_diagnostic(self, x: CarrierT) -> Optional[QuotientClass]:
        for ci, r in enumerate(self.reps):
            if self.diff.zero_rel(self.domain[r], x):
                return self.brand(ci)
        return None

    def validate_delta_congruence(self) -> DeltaCongruenceWitness:
        n = len(self.domain)
        for x in range(n):
            for xp in range(n):
                if not self.diff.zero_rel(self.domain[x], self.domain[xp]):
                    continue
                for y in range(n):
                    for yp in range(n):
                        if not self.diff.zero_rel(self.domain[y], self.domain[yp]):
                            continue
                        if self.diff.delta(
                            self.domain[x], self.domain[y]
                        ) != self.diff.delta(self.domain[xp], self.domain[yp]):
                            raise DeltaCongruenceFailure(x, xp, y, yp)
        return DeltaCongruenceWitness(domain_len=n)

    def delta_congruent_on_domain(self) -> bool:
        try:
            self.validate_delta_congruence()
            return True
        except DeltaCongruenceFailure:
            return False

    def delta_factors_through_quotient_on_domain(self) -> bool:
        return self.delta_congruent_on_domain()

    def try_delta_factor(self) -> "DeltaFactor[CarrierT, DiffT]":
        self.validate_delta_congruence()
        return DeltaFactor(self)

    def observable_descends_on_domain(self, phi: Callable[[CarrierT], Any]) -> bool:
        n = len(self.domain)
        for i in range(n):
            for j in range(n):
                if self.diff.zero_rel(self.domain[i], self.domain[j]) and phi(
                    self.domain[i]
                ) != phi(self.domain[j]):
                    return False
        return True

    def validate_pair_descent_on_domain(
        self, phi: Callable[[CarrierT], Any], psi: Callable[[CarrierT], Any]
    ) -> PairDescentWitness:
        n = len(self.domain)
        for i in range(n):
            for j in range(n):
                if self.diff.zero_rel(self.domain[i], self.domain[j]):
                    if phi(self.domain[i]) != phi(self.domain[j]) or psi(
                        self.domain[i]
                    ) != psi(self.domain[j]):
                        raise PairCongruenceFailure(i, j)
        return PairDescentWitness(domain_len=n)

    def local_green_global_red(
        self, phi: Callable[[CarrierT], Any], psi: Callable[[CarrierT], Any]
    ) -> LocalGlobalPairObstruction:
        n = len(self.domain)
        left_descends = True
        right_descends = True
        counterexample = None
        for i in range(n):
            for j in range(n):
                if self.diff.zero_rel(self.domain[i], self.domain[j]):
                    phi_diff = phi(self.domain[i]) != phi(self.domain[j])
                    psi_diff = psi(self.domain[i]) != psi(self.domain[j])
                    if phi_diff:
                        left_descends = False
                    if psi_diff:
                        right_descends = False
                    if (phi_diff or psi_diff) and counterexample is None:
                        counterexample = PairObstructionWitness(i, j)
        return LocalGlobalPairObstruction(
            left_descends=left_descends,
            right_descends=right_descends,
            pair_descends=(counterexample is None),
            counterexample=counterexample,
        )


class DeltaFactor(Generic[CarrierT, DiffT]):
    """The descended difference δ̄ : Quotient × Quotient → B."""

    def __init__(self, carrier: ValidatedFiniteCarrier[CarrierT, DiffT]) -> None:
        self.carrier = carrier

    def apply(self, qx: QuotientClass, qy: QuotientClass) -> Optional[DiffT]:
        if (
            qx.carrier_id != self.carrier.carrier_id
            or qy.carrier_id != self.carrier.carrier_id
        ):
            return None
        if qx.index >= len(self.carrier.reps) or qy.index >= len(self.carrier.reps):
            return None
        rx = self.carrier.reps[qx.index]
        ry = self.carrier.reps[qy.index]
        return self.carrier.diff.delta(self.carrier.domain[rx], self.carrier.domain[ry])


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs
# Rust sha256: 5961f00f73eccf6aea6dbb94593d14ccf6f36ca50e8c55227d2fa852342ce19e
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from typing import Any  # noqa: E402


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


def index(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``index``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::index"
    )


def carrier_id(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``carrier_id``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::carrier_id"
    )


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::new"
    )


def domain_len(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``domain_len``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::domain_len"
    )


def validate_zero_laws(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate_zero_laws``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::validate_zero_laws"
    )


def try_validate(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_validate``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::try_validate"
    )


def try_new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::try_new"
    )


def num_classes(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``num_classes``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::num_classes"
    )


def residual_quotient(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``residual_quotient``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::residual_quotient"
    )


def class_of_index(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``class_of_index``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::class_of_index"
    )


def class_of_value_diagnostic(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``class_of_value_diagnostic``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::class_of_value_diagnostic"
    )


def validate_delta_congruence(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate_delta_congruence``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::validate_delta_congruence"
    )


def delta_congruent_on_domain(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``delta_congruent_on_domain``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::delta_congruent_on_domain"
    )


def delta_factors_through_quotient_on_domain(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``delta_factors_through_quotient_on_domain``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::delta_factors_through_quotient_on_domain"
    )


def try_delta_factor(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_delta_factor``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::try_delta_factor"
    )


def observable_descends_on_domain(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``observable_descends_on_domain``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::observable_descends_on_domain"
    )


def validate_pair_descent_on_domain(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``validate_pair_descent_on_domain``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::validate_pair_descent_on_domain"
    )


def local_green_global_red(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``local_green_global_red``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::local_green_global_red"
    )


def apply(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``apply``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_homotopy_type_theory/src/primitive_difference.rs::apply"
    )


# END GENERATED RUST SURFACE
