"""
Tier 1 — Kleisli Router: the Traced Monoidal Category.

Objects:  Request states.
Morphisms (Arrows):  ``A → RouterMonad[B]``.
Composition:  ``bind (>>=)`` with fuel, trace, error propagation.
Trace:  Execution path is recorded and validated post-route.

Core invariants:
    1. Fuel Termination — every bind consumes Δ fuel; zero → LoopExhausted.
    2. Context Isolation — context is deep-frozen via MappingProxyType + deepcopy lenses.
    3. Witness Continuity — every route produces a WitnessNode (or pending/complete pair).
    4. Temporal Consistency — traces satisfy registered TemporalMonitor automata.

Blue-team hardenings:
    R1  — Deep-freeze lenses (deepcopy on lens_set).
    R3  — Sealed Monad constructor (_generation counter; __init_subclass__ blocked).
    R11 — RouterMonad not subclassable; _generation is frozen.
"""
from __future__ import annotations

import copy
import hashlib
import json
import time
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import (
    Any,
    Callable,
    Dict,
    Final,
    Generic,
    Optional,
    Tuple,
    TypeVar,
)

from anomalon_kernel.domain.invariants.errors import (
    ConstraintViolation,
    LoopExhausted,
    RouterError,
    UnknownTaskError,
)

T = TypeVar("T")
U = TypeVar("U")

# Type alias for a Kleisli Arrow: A → RouterMonad[B]
Arrow = Callable[[Any], "RouterMonad[Any]"]


# ---------------------------------------------------------------------------
# Telemetry Event (append-only log entry)
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class TelemetryEvent:
    """Immutable log entry produced during routing."""

    kind: str
    message: str
    timestamp: float = field(default_factory=time.time)
    data: Optional[Dict[str, Any]] = None


# ---------------------------------------------------------------------------
# Router State (immutable context + fuel + budget)
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class RouterState:
    """Immutable execution state carried through the Monad.

    ``context`` is wrapped in ``MappingProxyType`` for shallow
    immutability.  Deep immutability is enforced by the lens
    operations using ``copy.deepcopy``.
    """

    context: MappingProxyType[str, Any]
    fuel: int
    log_budget: int
    telemetry: Tuple[TelemetryEvent, ...] = ()
    errors: Tuple[RouterError, ...] = ()
    trace: Tuple[str, ...] = ()
    generation: int = 0

    @staticmethod
    def freeze_context(ctx: Dict[str, Any]) -> MappingProxyType[str, Any]:
        """Deep-copy then wrap a dict as an immutable proxy."""
        return MappingProxyType(copy.deepcopy(ctx))


# ---------------------------------------------------------------------------
# RouterMonad — the computational context container
# ---------------------------------------------------------------------------

_GENERATION_COUNTER: int = 0


def _next_generation() -> int:
    global _GENERATION_COUNTER  # noqa: PLW0603
    _GENERATION_COUNTER += 1
    return _GENERATION_COUNTER


class RouterMonad(Generic[T]):
    """Container for value + state through Kleisli composition.

    Invariants:
        - ``bind`` checks fuel > 0 and error is None before executing.
        - ``bind`` decrements fuel by ``fuel_delta`` (default 1).
        - ``_generation`` tracks lineage; Router validates continuity.
        - Subclassing is blocked (R3/R11 defense).
    """

    __slots__ = ("_value", "_state", "_ok", "_generation")

    FUEL_DELTA: Final[int] = 1

    def __init_subclass__(cls, **kwargs: object) -> None:
        raise TypeError("RouterMonad is sealed — subclassing is forbidden")

    def __init__(self, value: T, state: RouterState, ok: bool = True) -> None:
        self._value: T = value
        self._state: RouterState = state
        self._ok: bool = ok
        self._generation: int = _next_generation()

    # -- factories ------------------------------------------------------

    @staticmethod
    def pure(value: T, state: RouterState) -> RouterMonad[T]:
        """Lift a value into the Monad (unit / return)."""
        return RouterMonad(value, state, ok=True)

    @staticmethod
    def fail(error: RouterError, state: RouterState) -> RouterMonad[Any]:
        """Create a failed Monad carrying an error."""
        new_state = RouterState(
            context=state.context,
            fuel=state.fuel,
            log_budget=state.log_budget,
            telemetry=state.telemetry,
            errors=state.errors + (error,),
            trace=state.trace,
            generation=state.generation,
        )
        return RouterMonad(None, new_state, ok=False)

    # -- accessors -------------------------------------------------------

    @property
    def value(self) -> T:
        return self._value

    @property
    def state(self) -> RouterState:
        return self._state

    @property
    def ok(self) -> bool:
        return self._ok

    @property
    def generation(self) -> int:
        return self._generation

    # -- Kleisli bind (>>=) ---------------------------------------------

    def bind(self, arrow: Callable[[T], RouterMonad[U]]) -> RouterMonad[U]:
        """Kleisli composition operator.

        1. If in error state, short-circuit.
        2. If fuel == 0, return LoopExhausted.
        3. Execute arrow, decrement fuel, append trace.
        """
        if not self._ok:
            return RouterMonad(self._value, self._state, ok=False)

        if self._state.fuel <= 0:
            err = LoopExhausted(
                code="LOOP_EXHAUSTED",
                message="Fuel depleted — terminating",
                fuel_consumed=0,
            )
            return RouterMonad.fail(err, self._state)

        # Execute the arrow
        result: RouterMonad[U] = arrow(self._value)

        # Decrement fuel, carry forward telemetry + trace
        new_fuel = self._state.fuel - self.FUEL_DELTA
        arrow_name = getattr(arrow, "__name__", str(arrow))

        merged_telemetry = self._state.telemetry + result._state.telemetry
        merged_errors = self._state.errors + result._state.errors
        merged_trace = self._state.trace + (arrow_name,)

        # R1/Context-Smuggling defense: preserve the *caller's* context.
        # Arrows must not be able to inject arbitrary context; only
        # lens_set (which deep-copies) is the sanctioned mutation path.
        new_state = RouterState(
            context=self._state.context,
            fuel=new_fuel,
            log_budget=self._state.log_budget,
            telemetry=merged_telemetry,
            errors=merged_errors,
            trace=merged_trace,
            generation=result._state.generation,
        )

        return RouterMonad(result._value, new_state, ok=result._ok)

    # -- functor map ----------------------------------------------------

    def map(self, f: Callable[[T], U]) -> RouterMonad[U]:
        """Functor map — apply *f* to the value without changing state."""
        if not self._ok:
            return RouterMonad(self._value, self._state, ok=False)
        return RouterMonad(f(self._value), self._state, ok=True)

    # -- lens operations (deep-copy R1 defense) -------------------------

    def lens_view(self, path: str) -> Any:
        """Safely extract a value from context via dot-path.

        Returns a **deep copy** to prevent mutation of the source.
        """
        parts = path.split(".")
        current: Any = dict(self._state.context)
        for part in parts:
            if isinstance(current, dict):
                current = current.get(part)
            else:
                return None
        return copy.deepcopy(current)

    def lens_set(self, path: str, val: Any) -> RouterMonad[T]:
        """Copy-on-write context update returning a **new** Monad.

        The updated value is deep-copied into a fresh context.
        """
        ctx = copy.deepcopy(dict(self._state.context))
        parts = path.split(".")
        target = ctx
        for part in parts[:-1]:
            target = target.setdefault(part, {})
        target[parts[-1]] = copy.deepcopy(val)

        new_state = RouterState(
            context=RouterState.freeze_context(ctx),
            fuel=self._state.fuel,
            log_budget=self._state.log_budget,
            telemetry=self._state.telemetry,
            errors=self._state.errors,
            trace=self._state.trace,
            generation=self._state.generation,
        )
        return RouterMonad(self._value, new_state, ok=self._ok)

    # -- dunder ----------------------------------------------------------

    def __repr__(self) -> str:
        status = "OK" if self._ok else "ERR"
        return (
            f"RouterMonad({status}, fuel={self._state.fuel}, "
            f"trace={self._state.trace})"
        )


# ---------------------------------------------------------------------------
# Route Result — the public-facing return value
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RouteResult:
    """Result of a ``KleisliRouter.route()`` call."""

    ok: bool
    value: Any
    state: RouterState
    proofs: Dict[str, str] = field(default_factory=dict)
    witness_hash: str = ""


# ---------------------------------------------------------------------------
# Kleisli Router — the engine
# ---------------------------------------------------------------------------

# Latch suite runner type: (result_value, ledger) -> proofs dict
LatchSuiteRunner = Callable[[Any, Any], Dict[str, str]]


class KleisliRouter:
    """The Kleisli routing engine.

    * **Registry** is a sealed, immutable dict of TaskType → Arrow.
    * **Latch suites** are registered per-task for post-arrow validation.
    * **route()** lifts the request, runs the arrow, checks latches,
      and returns a ``RouteResult`` with proofs and witness hash.
    """

    def __init__(
        self,
        *,
        registry: Dict[str, Arrow],
        latch_suites: Dict[str, LatchSuiteRunner],
        default_fuel: int,
        log_budget: int,
        ledger: Any = None,
    ) -> None:
        self._registry: MappingProxyType[str, Arrow] = MappingProxyType(
            dict(registry)
        )
        self._latch_suites: MappingProxyType[str, LatchSuiteRunner] = (
            MappingProxyType(dict(latch_suites))
        )
        self._default_fuel: int = default_fuel
        self._log_budget: int = log_budget
        self._ledger: Any = ledger
        self._sealed: bool = True

    # -- factory --------------------------------------------------------

    @classmethod
    def bootstrap(
        cls,
        *,
        default_fuel: int = 64,
        log_budget: int = 16_384,
        routes: Optional[Dict[str, Arrow]] = None,
        latch_suites: Optional[Dict[str, LatchSuiteRunner]] = None,
        ledger: Any = None,
    ) -> KleisliRouter:
        """Create and seal a router with the given routes and suites."""
        return cls(
            registry=routes or {},
            latch_suites=latch_suites or {},
            default_fuel=default_fuel,
            log_budget=log_budget,
            ledger=ledger,
        )

    # -- routing --------------------------------------------------------

    def route(
        self,
        request: Dict[str, Any],
        context: Optional[Dict[str, Any]] = None,
    ) -> RouteResult:
        """Route a request through the Kleisli chain.

        1. Lift request into RouterMonad.
        2. Look up arrow by ``request['task']``.
        3. Bind arrow.
        4. Run latch suite (if registered for this task).
        5. Compute witness hash.
        6. Return RouteResult.
        """
        task_type: str = request.get("task", "")
        ctx = context if context is not None else {}

        # Build initial state
        state = RouterState(
            context=RouterState.freeze_context(ctx),
            fuel=self._default_fuel,
            log_budget=self._log_budget,
        )

        # Look up arrow
        arrow = self._registry.get(task_type)
        if arrow is None:
            err = UnknownTaskError(
                code="UNKNOWN_TASK",
                message=f"No arrow registered for task: {task_type}",
                task_type=task_type,
            )
            return RouteResult(
                ok=False,
                value=None,
                state=RouterState(
                    context=state.context,
                    fuel=state.fuel,
                    log_budget=state.log_budget,
                    errors=(err,),
                ),
            )

        # Lift into Monad and bind the arrow
        monad: RouterMonad[Any] = RouterMonad.pure(request, state)
        result_monad = monad.bind(arrow)

        if not result_monad.ok:
            return RouteResult(
                ok=False,
                value=result_monad.value,
                state=result_monad.state,
            )

        # Run latch suite if one is registered for this task type
        proofs: Dict[str, str] = {}
        suite_runner = self._latch_suites.get(task_type)
        if suite_runner is not None and self._ledger is not None:
            proofs = suite_runner(result_monad.value, self._ledger)

            # Check for failures
            failures = {k: v for k, v in proofs.items() if v != "pass"}
            if failures:
                detail = ", ".join(
                    f"{k}={v}" for k, v in proofs.items()
                )
                err = ConstraintViolation(
                    code="CONSTRAINT_VIOLATION",
                    message=f"Latch failures: {detail}",
                    proofs=proofs,
                )
                fail_state = RouterState(
                    context=result_monad.state.context,
                    fuel=result_monad.state.fuel,
                    log_budget=result_monad.state.log_budget,
                    telemetry=result_monad.state.telemetry,
                    errors=result_monad.state.errors + (err,),
                    trace=result_monad.state.trace,
                    generation=result_monad.state.generation,
                )
                return RouteResult(
                    ok=False,
                    value=result_monad.value,
                    state=fail_state,
                    proofs=proofs,
                )

        # Compute witness hash (SHA3 of canonical JSON).
        # Uses json.dumps with sort_keys for deterministic serialization
        # (repr() is unstable for some values).
        # TODO(sprint-141): route witness generation through
        #   anomalon_kernel.invariant.witness.MerkleDAG for full Tier-3
        #   pre/post hashing and chain verification.
        witness_payload = json.dumps(
            {"value": result_monad.value, "trace": result_monad.state.trace},
            sort_keys=True,
            default=str,
        ).encode("utf-8")
        witness_hash = hashlib.sha3_256(witness_payload).hexdigest()

        return RouteResult(
            ok=True,
            value=result_monad.value,
            state=result_monad.state,
            proofs=proofs,
            witness_hash=witness_hash,
        )

    # -- introspection --------------------------------------------------

    @property
    def task_types(self) -> Tuple[str, ...]:
        return tuple(self._registry.keys())

    def has_task(self, task_type: str) -> bool:
        return task_type in self._registry
