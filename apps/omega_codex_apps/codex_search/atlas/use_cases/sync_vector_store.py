"""Use case for incremental Vector Store sync planning using embedding_text_sha256 delta reuse."""

from __future__ import annotations

from typing import Any, Sequence

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import VectorStoreLocator
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.ports import ResearchMemoryStorePort, VectorStoreSyncPort
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import Ok, Refusal, Result


class SyncVectorStoreUseCase:
    """Plan and optionally execute incremental Vector Store sync under strict zero-budget guard."""

    def __init__(
        self,
        memory_store: ResearchMemoryStorePort,
        vector_sync: VectorStoreSyncPort,
    ) -> None:
        self._memory = memory_store
        self._vector_sync = vector_sync

    def plan_from_snapshots(
        self,
        previous_snapshot: str,
        current_snapshot: str | None = None,
        candidates: Sequence[dict[str, Any]] | None = None,
    ) -> Result[dict[str, Any], Refusal]:
        delta_res = self._memory.get_active_embedding_hashes(previous_snapshot, current_snapshot)
        if delta_res.is_err:
            return delta_res  # type: ignore[return-value]
        before, after, known, after_pairs = delta_res.unwrap()
        cand_list = list(candidates) if candidates is not None else [
            {"embedding_text_sha256": digest, "record_id": rec_id} for digest, rec_id in after_pairs
        ]
        plan_res = self._vector_sync.plan_sync_delta(known, cand_list)
        if plan_res.is_err:
            return plan_res
        plan = dict(plan_res.unwrap())
        plan["previous_revision"] = before
        plan["snapshot_revision"] = after
        return Ok(plan)

    def sync(
        self,
        store_id: str,
        items: Sequence[dict[str, Any]],
        allow_remote: bool = False,
    ) -> Result[dict[str, Any], Refusal]:
        if not allow_remote:
            return Ok(
                {
                    "status": "PAUSED_ZERO_BUDGET_GUARD",
                    "store_id": store_id,
                    "candidate_count": len(items),
                    "reason": "Remote vector store sync disabled by default in zero-budget mode (pass allow_remote=True).",
                }
            )
        return self._vector_sync.sync_batch(store_id, items, allow_remote=True)

    def resolve_locator(
        self,
        locator: VectorStoreLocator,
        allow_remote: bool = False,
    ) -> Result[dict[str, Any], Refusal]:
        return self._vector_sync.resolve_locator(locator, allow_remote=allow_remote)
