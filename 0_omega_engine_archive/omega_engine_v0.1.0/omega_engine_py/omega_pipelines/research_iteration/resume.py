"""Idempotent resume by job identity and artifact hashes."""

from __future__ import annotations

from dataclasses import dataclass, field

from .types import IterationOutcome, RefusalCode, OutcomeKind, refused


@dataclass
class ResumeStore:
    """In-memory verified artifact registry for a pipeline instance.

    Rerunning a completed job reuses the stored outcome when hashes match.
    A same job_id with different material hashes is a hash collision refusal.
    """

    _by_job: dict[str, IterationOutcome] = field(default_factory=dict)
    _material: dict[str, str] = field(default_factory=dict)

    def material_key(self, job_id: str, material_sha256: str) -> str:
        return f"{job_id}:{material_sha256}"

    def get(
        self,
        job_id: str,
        material_sha256: str,
    ) -> IterationOutcome | None:
        existing_material = self._material.get(job_id)
        if existing_material is None:
            return None
        if existing_material != material_sha256:
            return refused(
                kind=OutcomeKind.PAPER,
                job_id=job_id,
                code=RefusalCode.HASH_COLLISION,
                message=(
                    f"job_id {job_id[:12]}… rebound to different material hash "
                    f"(stored {existing_material[:12]}… vs {material_sha256[:12]}…)"
                ),
            )
        return self._by_job.get(job_id)

    def put(
        self,
        job_id: str,
        material_sha256: str,
        outcome: IterationOutcome,
    ) -> None:
        existing = self._material.get(job_id)
        if existing is not None and existing != material_sha256:
            raise ValueError(f"resume store refuses hash collision for job_id {job_id}")
        # Only store successful/candidate-like completions, not mid-flight.
        self._material[job_id] = material_sha256
        self._by_job[job_id] = outcome


__all__ = ["ResumeStore"]
