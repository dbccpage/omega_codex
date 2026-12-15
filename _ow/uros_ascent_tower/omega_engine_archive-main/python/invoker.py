"""
--- yaml
title: Invoker Protocol
file_name: invoker.py
file_location: ~/anomalon/anomalon_kernel/ports/
status: Crystallized
invariance_level: Tier 0 (Boundary)
logic_system: Category Theory / Protocol
substrate: Python
---

Protocol for agent invocation in pipelines.

This protocol defines the boundary between pure kernel logic (Diamond Press,
pipelines, orchestration) and impure I/O (API calls to Claude, Ollama, etc.).

The kernel depends on this protocol; adapters implement it.

Big O: Protocol definition is O(1) at import time.

References:
    - Mac Lane, S. "Categories for the Working Mathematician" (1971)
    - Hexagonal Architecture (Ports & Adapters)
"""

from __future__ import annotations

from typing import Any, Protocol, runtime_checkable


@runtime_checkable
class PhaseConfigProtocol(Protocol):
    """Protocol for phase configuration objects.

    This allows the kernel to work with any phase config implementation,
    decoupling from anomalon_kernel.application.services.sdlc.shared.phase_executor.PhaseConfig.
    """

    @property
    def phase_id(self) -> str:
        """Unique identifier for this phase."""
        ...

    @property
    def phase_name(self) -> str:
        """Human-readable phase name."""
        ...

    @property
    def agent_code(self) -> str:
        """Agent identifier (e.g., 'monkey', 'jester', 'sentinel')."""
        ...

    @property
    def model_tier(self) -> int:
        """Cosmic tier for model selection (0-9)."""
        ...

    @property
    def output_file(self) -> str:
        """Path to output file."""
        ...

    @property
    def description(self) -> str:
        """Phase description / task."""
        ...


@runtime_checkable
class InvokerProtocol(Protocol):
    """Protocol for pipeline agent invocation.

    Implementations of this protocol handle the impure operation of calling
    external LLM APIs (Anthropic, OpenAI, Ollama) and returning structured output.

    The kernel's DiamondPressEngine and other pipeline engines depend on this
    protocol rather than concrete implementations.

    Example implementations:
        - backend.education.agent_invoker.PipelineAgentInvoker
        - backend.adapters.anthropic_invoker.AnthropicInvoker
        - tests.mocks.MockInvoker

    Big O:
        - invoke_phase: O(1) local + O(API) network latency
    """

    def invoke_phase(
        self,
        config: PhaseConfigProtocol,
        previous_output: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        """Execute a single pipeline phase by invoking the assigned agent.

        Args:
            config: Phase configuration with agent_code, tier, timeout settings.
            previous_output: Output dict from the previous phase (None for first phase).

        Returns:
            Parsed output dict from the agent. Expected keys vary by phase:
                - summary: str (always present)
                - model_used: str (model identifier)
                - provider: str ('anthropic', 'ollama', etc.)
                - Additional phase-specific keys

        Raises:
            TimeoutError: If agent invocation exceeds timeout.
            ValueError: If agent output cannot be parsed.
            RuntimeError: If all retries are exhausted.
        """
        ...


__all__ = [
    "InvokerProtocol",
    "PhaseConfigProtocol",
]
