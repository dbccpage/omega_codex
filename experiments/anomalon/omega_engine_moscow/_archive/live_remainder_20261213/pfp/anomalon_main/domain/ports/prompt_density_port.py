"""Domain port for bounded prompt and text density observations.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any, Mapping, Protocol, runtime_checkable

from omega_engine_pfp.domain.bounded_contexts.verification.bridge.sbe_models import SBEDensityReport


@runtime_checkable
class PromptDensityPort(Protocol):
    """Protocol for prompt density matrix observations backed by Rust."""

    def observe(
        self,
        text: str,
        dim: int = 128,
        role_id: str = "proposer",
        field: str = "prompt",
        trust_level: str = "untrusted",
    ) -> SBEDensityReport:
        """Observe UTF-8 text and compute density observables in Rust."""
        ...

    def compare(
        self,
        left: Mapping[str, Any],
        right: Mapping[str, Any],
    ) -> Mapping[str, Any]:
        """Compare two density observations in Rust."""
        ...


_default_density_port: PromptDensityPort | None = None


def get_default_prompt_density_port() -> PromptDensityPort:
    global _default_density_port
    if _default_density_port is None:
        _default_density_port = DefaultPromptDensityObserver()
    return _default_density_port


def set_default_prompt_density_port(port: PromptDensityPort) -> None:
    global _default_density_port
    _default_density_port = port


class DefaultPromptDensityObserver:
    """Pure domain default observer when native host is unconfigured."""

    def observe(
        self,
        text: str,
        dim: int = 128,
        role_id: str = "proposer",
        field: str = "prompt",
        trust_level: str = "untrusted",
    ) -> SBEDensityReport:
        return SBEDensityReport(
            purity=1.0,
            entropy_bits=0.0,
            dim=dim,
            authority_effect="None",
            l1_coherence=0.0,
        )

    def compare(
        self,
        left: Mapping[str, Any],
        right: Mapping[str, Any],
    ) -> Mapping[str, Any]:
        return {"distance": 0.0, "authority_effect": "None"}


__all__ = [
    "DefaultPromptDensityObserver",
    "PromptDensityPort",
    "get_default_prompt_density_port",
    "set_default_prompt_density_port",
]
