"""
--- yaml
title: mediator
file_name: mediator.py
file_location: ~/anomalon/anomalon_kernel/application/services/gateway/mediator.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

The Sovereign Mediator
Based on .NET's MediatR, adapted for Python's Type System.
Supports Request/Response and Pipeline Behaviors (Middleware).
"""

from __future__ import annotations

import abc
from typing import Generic, Type, TypeVar

# Generics
TRequest = TypeVar("TRequest")
TResponse = TypeVar("TResponse")

class IRequest(Generic[TResponse]):
    """Marker interface for a Request that returns TResponse."""

class IRequestHandler(Generic[TRequest, TResponse], abc.ABC):
    """Handler for a specific request type."""
    @abc.abstractmethod
    async def handle(self, request: TRequest) -> TResponse:
        pass

class IPipelineBehavior(Generic[TRequest, TResponse], abc.ABC):
    """Middleware that wraps the request handling."""
    @abc.abstractmethod
    async def handle(self, request: TRequest, next_handler: 'RequestHandlerDelegate[TResponse]') -> TResponse:
        pass

# Delegate type for the 'next' function in the pipeline
class RequestHandlerDelegate(Generic[TResponse]):
    def __init__(self, func):
        self._func = func
    async def __call__(self) -> TResponse:
        return await self._func()

class Mediator:
    def __init__(self):
        self._handlers: dict[Type, Type[IRequestHandler]] = {}
        self._behaviors: list[Type[IPipelineBehavior]] = []
        # In a real app, use a DI container (e.g., punq) to resolve instances.
        # For this kernel, we'll auto-resolve if no args, or expect manual registration.
        self._container = {}

    def register_handler(self, request_type: Type[TRequest], handler_type: Type[IRequestHandler[TRequest, TResponse]]):
        self._handlers[request_type] = handler_type

    def register_behavior(self, behavior_type: Type[IPipelineBehavior]):
        self._behaviors.append(behavior_type)

    async def send(self, request: IRequest[TResponse]) -> TResponse:
        request_type = type(request)
        if request_type not in self._handlers:
            raise ValueError(f"No handler registered for {request_type.__name__}")

        handler_cls = self._handlers[request_type]
        # Instantiate handler (Mock DI)
        handler = handler_cls()

        # The core handler execution
        async def core_handler():
            return await handler.handle(request)

        # Wrap in behaviors (Reverse order so first registered is outer-most)
        pipeline = core_handler

        for behavior_cls in reversed(self._behaviors):
            behavior = behavior_cls() # Instantiate behavior

            # Capture loop variable
            next_step = pipeline

            async def wrapped_behavior(b=behavior, n=next_step):
                # Create a delegate that calls the next step
                delegate = RequestHandlerDelegate(n)
                return await b.handle(request, delegate)

            pipeline = wrapped_behavior

        return await pipeline()

# -----------------------------------------------------------------------------
# RAILWAY ORIENTED PROGRAMMING (ROP) INTEGRATION
# -----------------------------------------------------------------------------

from anomalon_kernel.domain.primitives.result import Err, Ok, Result


class SafeExecutionBehavior(IPipelineBehavior[TRequest, Result[TResponse, str]]):
    """
    Railway Switch: Catches exceptions and diverts them to the Failure Track (Err).
    Ensures the pipeline always returns a Result object, never throws.
    """
    async def handle(self, request: TRequest, next_handler: RequestHandlerDelegate[Result[TResponse, str]]) -> Result[TResponse, str]:
        try:
            return await next_handler()
        except Exception as e:
            # The Switch: Exception -> Failure Track
            return Err(f"Pipeline Exception: {str(e)}")

# -----------------------------------------------------------------------------
# Example Usage Scenarios within Anomalon (CQRS + Railway)
# -----------------------------------------------------------------------------

# 1. Defining a Command (Returns Result)
@dataclass
class AnalyzeComplexityCommand(IRequest[Result[str, str]]):
    file_path: str

# 2. Defining a Handler (Returns Result)
class ComplexityHandler(IRequestHandler[AnalyzeComplexityCommand, Result[str, str]]):
    async def handle(self, request: AnalyzeComplexityCommand) -> Result[str, str]:
        from pathlib import Path

        from anomalon_kernel.omega_py.omega_engine.complexity import scan_complexity  # TODO: move to omega_core (Rust)

        # Railway Logic: If scan fails, return Err. IF success, return Ok.
        issues = scan_complexity(Path(request.file_path))

        if any(i.value > 50 for i in issues): # Arbitrary failure condition
            return Err(f"Complexity Threshold Breached for {request.file_path}")

        return Ok(f"Analysis Passed. {len(issues)} minor issues found.")

"""
Usage:
mediator = Mediator()
mediator.register_handler(AnalyzeComplexityCommand, ComplexityHandler)
# Register the Railway Switch (Safety Net)
mediator.register_behavior(SafeExecutionBehavior) 

result = await mediator.send(AnalyzeComplexityCommand("test.py"))
if result.is_ok():
    print(f"Success Track: {result.unwrap()}")
else:
    print(f"Failure Track: {result.unwrap_err()}")
"""

