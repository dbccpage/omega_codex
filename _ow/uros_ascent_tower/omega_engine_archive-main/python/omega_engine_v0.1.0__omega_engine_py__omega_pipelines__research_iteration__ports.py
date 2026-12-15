"""Typed ports for paper execution. No paper-specific rules here.

Concrete OS/network clients live in omega_runtimes. Engines receive only
parsed typed proposals/receipts through these ports.
"""

from __future__ import annotations

from typing import Any, Mapping, Optional, Protocol, runtime_checkable

from .types import AgentIdentity, IterationJob, IterationOutcome, PaperTarget


@runtime_checkable
class PaperInspectionPort(Protocol):
    def inspect(self, target: PaperTarget, source_bytes: bytes) -> Mapping[str, Any]:
        """Return a typed inspection payload bound to the source hash."""
        ...


@runtime_checkable
class RepairProposalPort(Protocol):
    def propose_repair(
        self,
        target: PaperTarget,
        source_bytes: bytes,
        inspection: Mapping[str, Any],
    ) -> Mapping[str, Any]: ...


@runtime_checkable
class ReplayVerificationPort(Protocol):
    def verify_replay(
        self,
        source_bytes: bytes,
        proposal: Mapping[str, Any],
        inspection: Mapping[str, Any],
    ) -> Mapping[str, Any]: ...


@runtime_checkable
class SolverEvaluationPort(Protocol):
    def evaluate_solver(
        self,
        inspection: Mapping[str, Any],
        proposal: Mapping[str, Any],
    ) -> Mapping[str, Any]: ...


@runtime_checkable
class ProducerProposalSource(Protocol):
    @property
    def identity(self) -> AgentIdentity: ...

    def produce(
        self, target: PaperTarget, source_bytes: bytes
    ) -> Mapping[str, Any]: ...


@runtime_checkable
class IndependentAdversarySource(Protocol):
    @property
    def identity(self) -> AgentIdentity: ...

    def review(
        self,
        target: PaperTarget,
        producer: AgentIdentity,
        proposal: Mapping[str, Any],
    ) -> Mapping[str, Any]: ...


@runtime_checkable
class BundlePersistencePort(Protocol):
    def persist_bundle(
        self,
        target: PaperTarget,
        artifacts: Mapping[str, bytes],
        *,
        run_id: str,
    ) -> str:
        """Write content-addressed artifacts; return bundle directory path."""
        ...


@runtime_checkable
class LlmAgentPort(Protocol):
    """Provider-facing surface. Concrete network clients stay in omega_runtimes."""

    @property
    def identity(self) -> AgentIdentity: ...

    async def complete(self, prompt: str, *, max_tokens: int = 1024) -> str: ...


@runtime_checkable
class PaperJobRunner(Protocol):
    """Executable paper job. Must not share mutable per-run coordinator state."""

    async def run_job(self, job: IterationJob) -> IterationOutcome: ...


@runtime_checkable
class PaperProfile(Protocol):
    """Paper-specific operations bundled as one injectable profile."""

    name: str

    def run(
        self, target: PaperTarget, *, output_root: Optional[str] = None
    ) -> IterationOutcome: ...


__all__ = [
    "BundlePersistencePort",
    "IndependentAdversarySource",
    "LlmAgentPort",
    "PaperInspectionPort",
    "PaperJobRunner",
    "PaperProfile",
    "ProducerProposalSource",
    "RepairProposalPort",
    "ReplayVerificationPort",
    "SolverEvaluationPort",
]
