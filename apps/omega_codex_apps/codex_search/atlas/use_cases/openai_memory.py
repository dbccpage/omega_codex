"""Use cases for optional OpenAI Vector Store queries under strict zero-budget guard."""

from __future__ import annotations

from typing import Any

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.ports import OpenAIVectorStorePort
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import Ok, Refusal, Result


class OpenAIInventoryUseCase:
    def __init__(self, adapter: OpenAIVectorStorePort) -> None:
        self._adapter = adapter

    def execute(
        self, store_ids: list[str], allow_openai: bool, api_key: str
    ) -> Result[dict[str, Any], Refusal]:
        cleaned_key = api_key.strip()
        if not allow_openai or not cleaned_key:
            return Ok(
                {
                    "status": "PAUSED_ZERO_BUDGET_GUARD",
                    "reason": (
                        "External OpenAI vector store calls are disabled by default in zero-budget mode "
                        "(requires --allow-openai and OPENAI_API_KEY). Local SQLite + FTS5 memory is active at $0."
                    ),
                    "configured_vector_store_ids": store_ids,
                }
            )
        stores_out = self._adapter.fetch_store_metadata(cleaned_key, store_ids)
        return Ok({"status": "OK", "vector_stores": stores_out})


class OpenAISearchUseCase:
    def __init__(self, adapter: OpenAIVectorStorePort) -> None:
        self._adapter = adapter

    def execute(
        self,
        query: str,
        store_ids: list[str],
        max_num_results: int,
        allow_openai: bool,
        api_key: str,
    ) -> Result[dict[str, Any], Refusal]:
        cleaned_key = api_key.strip()
        if not allow_openai or not cleaned_key:
            return Ok(
                {
                    "status": "PAUSED_ZERO_BUDGET_GUARD",
                    "query": query,
                    "reason": (
                        "External OpenAI vector_stores.search calls are disabled by default in zero-budget mode "
                        "(requires --allow-openai and OPENAI_API_KEY). Local SQLite + FTS5 memory is active at $0."
                    ),
                    "configured_vector_store_ids": store_ids,
                }
            )
        results_by_store = self._adapter.search_stores(cleaned_key, query, store_ids, max_num_results)
        return Ok({"status": "OK", "query": query, "results_by_store": results_by_store})
