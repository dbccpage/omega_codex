"""
--- yaml
title: Combinatorial Logic (The Birds)
status: Crystallized
invariance_level: Tier 1 (Invariant)
logic_system: SKI Calculus / Smullyan's Birds
---

Combinators are functions with no free variables.
They form the basis of all functional computation.
Reference: "To Mock a Mockingbird" (Smullyan)
"""

from typing import Any, Callable, TypeVar

A = TypeVar("A")
B = TypeVar("B")
C = TypeVar("C")

# --- The Primitives (SKI) ---

def I(x: A) -> A:
    """
    Identity Bird (Idiot).
    λx.x
    """
    return x

def K(x: A) -> Callable[[Any], A]:
    """
    Kestrel (Constant).
    λxy.x
    """
    return lambda y: x

def S(x: Callable[[A], Callable[[B], C]]) -> Callable[[Callable[[A], B]], Callable[[A], C]]:
    """
    Starling (Substitution).
    λxyz.x z (y z)
    """
    return lambda y: lambda z: x(z)(y(z))


# --- Derived Birds ---

def B_comb(x: Callable[[B], C]) -> Callable[[Callable[[A], B]], Callable[[A], C]]:
    """
    Bluebird (Composition).
    λxyz.x(y z)
    Mathematical: (f . g)(x)
    """
    return lambda y: lambda z: x(y(z))

def C_comb(x: Callable[[A], Callable[[B], C]]) -> Callable[[B], Callable[[A], C]]:
    """
    Cardinal (Flip).
    λxyz.x z y
    """
    return lambda y: lambda z: x(z)(y)

def W(x: Callable[[A], Callable[[A], B]]) -> Callable[[A], B]:
    """
    Warbler (Duplication).
    λxy.x y y
    """
    return lambda y: x(y)(y)

def M(x: Callable[[A], Any]) -> Any:
    """
    Mockingbird (Self-Application).
    λx.x x
    WARNING: Can lead to infinite recursion (Omega).
    """
    return x(x)

# --- Derived: T (Thrush / CI) ---

def T(x: A) -> Callable[[Callable[[A], B]], B]:
    """
    Thrush (CI — Cardinal applied to Identity).
    λxy.y x
    Dual of the Kestrel: passes the value TO the function.
    """
    return lambda y: y(x)


# --- Aliases ---
Identity = I
Kestrel = K
Starling = S
Bluebird = B_comb
Cardinal = C_comb
Warbler = W
Mockingbird = M
Thrush = T


# ---------------------------------------------------------------------------
# Proof: Bluebird ≡ Result.map (Categorical Equivalence)
# ---------------------------------------------------------------------------
#
# Claim: B f g x ≡ Result.map(f)(g(x)) when g lifts x into Result.
#
# The Bluebird combinator B is:
#     B f g x = f(g(x))
#
# This is exactly function composition: B = (.)
#
# Result.map for Ok(v) is defined as:
#     Ok(v).map(f) = Ok(f(v))
#
# Now consider the Functor law for Result:
#     fmap f . fmap g = fmap (f . g)
#     fmap f . fmap g = fmap (B f g)
#
# Therefore B IS the Functor composition law: composing two fmaps
# is the same as fmapping with B (composition).
#
# More precisely, in the Kleisli category of Result:
#     If   g : A -> B       (pure function, lifted into Result via Ok)
#     And  f : B -> C       (pure function)
#     Then B f g : A -> C   (their composition)
#
# And the functor diagram commutes:
#     Ok(x).map(g).map(f)  =  Ok(x).map(B_comb(f)(g))
#
# This is the content of the Functor Composition Law, and it holds
# for Result because Ok.map(f) = Ok(f(v)) — a straightforward
# lift that preserves composition.
#
# QED: Bluebird IS the witness of the Functor composition law.
#      Every lawful Functor.map factors through B.
# ---------------------------------------------------------------------------

def prove_bluebird_is_result_map() -> bool:
    """
    Constructive proof that Bluebird ≡ Result.map (composition law).

    Verifies the Functor composition law:
        Ok(x).map(g).map(f)  ==  Ok(x).map(B(f)(g))

    Returns True if the law holds, raises AssertionError otherwise.
    """
    from anomalon_kernel.domain.primitives.result import Ok

    # Witnesses
    x = 3
    f = lambda n: n * 2      # noqa: E731
    g = lambda n: n + 10     # noqa: E731

    # LHS: Two sequential maps (fmap f . fmap g)
    lhs = Ok(x).map(g).map(f)

    # RHS: Single map with Bluebird composition (fmap (B f g))
    rhs = Ok(x).map(B_comb(f)(g))

    assert lhs.unwrap() == rhs.unwrap(), (
        f"Functor composition law violated: {lhs} != {rhs}"
    )

    # Also verify against direct Bluebird application
    direct = B_comb(f)(g)(x)
    assert lhs.unwrap() == direct, (
        f"Bluebird direct != Result.map chain: {direct} != {lhs.unwrap()}"
    )

    # Verify Err propagation (map on Err is identity — Bluebird over void)
    from anomalon_kernel.domain.primitives.result import Err
    err = Err("fail")
    assert err.map(g).map(f).is_err, "Err must propagate through map chain"
    assert err.map(B_comb(f)(g)).is_err, "Err must propagate through composed map"

    return True
