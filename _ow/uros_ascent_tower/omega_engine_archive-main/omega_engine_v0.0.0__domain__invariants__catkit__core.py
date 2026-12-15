"""
--- yaml
title: core
file_name: core.py
file_location: ~/anomalon/anomalon_kernel/domain/invariants/catkit/core.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Async Kleisli Arrow.
Composition of async functions that return Results.
"""

from typing import TypeVar, Generic, Callable, Awaitable, Any
from anomalon_kernel.domain.primitives.result import Result, Err

T = TypeVar("T")
U = TypeVar("U")
V = TypeVar("V")
E = TypeVar("E")

class AsyncKleisli(Generic[T, U, E]):
    """
    Wraps a function T -> Awaitable[Result[U, E]].
    Allows composition via and_then (fish operator >=>).
    """
    def __init__(self, func: Callable[[T], Awaitable[Result[U, E]]]):
        self.func = func
    
    async def run(self, input: T) -> Result[U, E]:
        return await self.func(input)

    def and_then(self, other: "AsyncKleisli[U, V, E]") -> "AsyncKleisli[T, V, E]":
        """
        Compose this arrow with another arrow.
        (T -> U) >=> (U -> V) = (T -> V)
        """
        async def composed(x: T) -> Result[V, E]:
            res = await self.run(x)
            if res.is_err():
                # Propagate error. 
                # Note: We assume E is the same for both.
                # If types differ, we might need manual casting or covariant E.
                return Err(res.unwrap_err())
            return await other.run(res.unwrap())
            
        return AsyncKleisli(composed)

    def __rshift__(self, other: "AsyncKleisli[U, V, E]") -> "AsyncKleisli[T, V, E]":
        """Operator alias for and_then: f >> g"""
        return self.and_then(other)
