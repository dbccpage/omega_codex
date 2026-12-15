"""
--- yaml
title: Sovereign Immunity (The Laws)
status: Crystallized
invariance_level: Tier 1 (Invariant)
logic_system: Category Theory / Homotopy
---

The Constitution of Anomalon.
Defines the `Law` protocol and the `ImmuneSystem` that enforces it.
"""

from dataclasses import dataclass
from typing import Any, List, Protocol, TypeVar

from anomalon_kernel.domain.invariants.combinators import I
from anomalon_kernel.domain.primitives.result import Err, Ok, Result

T = TypeVar("T")

class Law(Protocol):
    """Protocol for a Sovereign Law."""
    name: str
    description: str

    def check(self, subject: Any) -> Result[bool, str]:
        """
        Verify if the subject obeys the law.
        Returns Ok(True) if compliant, Err(reason) if violated.
        """
        ...

@dataclass
class FunctorLaw(Law):
    """
    Functor Law 1: Mapping Identity must be Identity.
    map(id) == id
    """
    name: str = "Functor Identity Law"
    description: str = "Mapping identity over a structure must leave it unchanged."

    def check(self, subject: Any) -> Result[bool, str]:
        # Subject must be a Functor (has .map)
        if not hasattr(subject, "map"):
            return Err(f"Subject {type(subject)} is not a Functor (no .map)")

        try:
            # Test: subject.map(I) == subject
            # We assume subject implements equality check
            transformed = subject.map(I)
            if transformed == subject:
                return Ok(True)
            else:
                return Err(f"Violation: map(id) != id. {transformed} != {subject}")
        except Exception as e:
            return Err(f"Exception during check: {e}")

@dataclass
class CompositionLaw(Law):
    """
    Functor Law 2: Composition.
    map(f . g) == map(f) . map(g)
    """
    name: str = "Functor Composition Law"
    description: str = "Mapping composite function is same as composing mapped functions."

    def check(self, subject: Any) -> Result[bool, str]:
        if not hasattr(subject, "map"):
            return Err("Not a Functor")

        # Test functions
        def f(x): return f"f({x})"
        def g(x): return f"g({x})"

        try:
            # LHS: map(f . g)
            # using Bluebird for composition: B(f)(g)
            lhs = subject.map(lambda x: f(g(x))) # Direct lambda for clarity/safety if Bluebird fails
            # But let's fix Bluebird usage from closure if needed
            # For now, explicit composition is safer than relying on closure scope quirks

            # RHS: map(f) . map(g)
            # optimization: we just call map(g) then map(f) on the result
            # strictly: lhs.map(f) . rhs.map(g) is not quite right type-wise for the container
            # The law states: x.map(f . g) == x.map(g).map(f)
            rhs = subject.map(g).map(f)

            if lhs == rhs:
                return Ok(True)
            return Err(f"Violation: map(f.g) != map(g).map(f).\nLHS: {lhs}\nRHS: {rhs}")

        except Exception as e:
            return Err(f"Check failed: {e}")

@dataclass
class SyntaxLaw(Law):
    """
    Law 0: Code must be syntactically valid Python.
    """
    name: str = "Syntax Law"
    description: str = "Code must compile without syntax errors."

    def check(self, subject: Any) -> Result[bool, str]:
        # Subject is expected to be a string of code
        if not isinstance(subject, str):
            return Ok(True) # Not applicable to non-strings

        try:
            compile(subject, "<string>", "exec")
            return Ok(True)
        except SyntaxError as e:
            return Err(f"Syntax Error: {e.msg} at line {e.lineno}")
        except Exception as e:
            return Err(f"Compilation Failed: {e}")

@dataclass
class MonadLaw(Law):
    """
    Monad Law: bind is associative.
    (m >>= f) >>= g  ==  m >>= (λx. f(x) >>= g)

    Crystallized from CrystallizerOmega convergence:
    Every Kleisli pipeline in the codebase chains .bind() calls.
    If associativity breaks, the pipeline order matters -- which
    violates referential transparency.
    """
    name: str = "Monad Associativity Law"
    description: str = "bind must be associative: (m >>= f) >>= g == m >>= (x -> f(x) >>= g)"

    def check(self, subject: Any) -> Result[bool, str]:
        if not hasattr(subject, "bind"):
            return Err(f"Subject {type(subject)} is not a Monad (no .bind)")

        def f(x):
            return type(subject).pure(f"f({x})")

        def g(x):
            return type(subject).pure(f"g({x})")

        try:
            lhs = subject.bind(f).bind(g)
            rhs = subject.bind(lambda x: f(x).bind(g))

            if lhs == rhs:
                return Ok(True)
            return Err(
                f"Violation: (m >>= f) >>= g != m >>= (x -> f(x) >>= g). "
                f"LHS: {lhs}, RHS: {rhs}"
            )
        except Exception as e:
            return Err(f"Check failed: {e}")


@dataclass
class IdempotencyLaw(Law):
    """
    Crystallization Idempotency: f(f(x)) == f(x).

    Any function that claims to be a "crystallizer" or "normalizer"
    must be idempotent. Applying it twice yields the same result.

    Crystallized from: Crystallizer Omega Phase 2 convergence.
    """
    name: str = "Idempotency Law"
    description: str = "Crystallized functions must be idempotent: f(f(x)) == f(x)"

    def check(self, subject: Any) -> Result[bool, str]:
        if not callable(subject):
            return Err("Subject is not callable")

        # Test with representative inputs
        test_inputs = ["hello world", "  extra   spaces  ", "def f(x): return x"]
        for inp in test_inputs:
            try:
                once = subject(inp)
                twice = subject(once)
                if once != twice:
                    return Err(
                        f"Violation: f(f(x)) != f(x) for x={inp!r}. "
                        f"f(x)={once!r}, f(f(x))={twice!r}"
                    )
            except Exception as e:
                return Err(f"Idempotency check failed on {inp!r}: {e}")

        return Ok(True)


class ImmuneSystem:
    """
    The Guardian.
    Aggregates laws and checks subjects against them.
    """
    def __init__(self):
        self.runtime_laws: List[Law] = [
            FunctorLaw(),
            CompositionLaw(),
            MonadLaw(),
        ]
        self.static_laws: List[Law] = [
            SyntaxLaw()
        ]
        self.idempotency_laws: List[Law] = [
            IdempotencyLaw(),
        ]

    def verify(self, subject: Any) -> Result[bool, str]:
        """Run applicable laws against the subject."""

        # 1. Static Laws (for String/Code)
        if isinstance(subject, str):
            for law in self.static_laws:
                res = law.check(subject)
                if res.is_err:
                    return Err(f"Broken Law [{law.name}]: {res.unwrap_err()}")

        # 2. Runtime Laws (for Objects)
        else:
            for law in self.runtime_laws:
                # Only check if applicable (e.g. has .map)
                # For now, explicit check
                if hasattr(subject, "map"):
                    res = law.check(subject)
                    if res.is_ok:
                        if not res.unwrap():
                            return Err(f"Broken Law [{law.name}]: Returned False")
                    else:
                        return Err(f"Broken Law [{law.name}]: {res.unwrap_err()}")

        # 3. Idempotency Laws (for Callables)
        if callable(subject) and not isinstance(subject, type):
            for law in self.idempotency_laws:
                res = law.check(subject)
                if res.is_err:
                    return Err(f"Broken Law [{law.name}]: {res.unwrap_err()}")

        return Ok(True)
