"""Use case for validating an export bundle, computing 384-d claim embeddings, and syncing PostgreSQL."""

from __future__ import annotations

import json
from typing import Any

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.ports import (
    EmbeddingProviderPort,
    ExportBundleReaderPort,
    PostgresMemorySyncPort,
    ValidatedExportBundle,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services import (
    CLAIM_EMBEDDING_DIM,
    compute_claim_content_sha256,
    format_claim_embedding_text,
)


class SyncPostgresUseCase:
    """Validate an export bundle, reuse/compute 384-d claim embeddings, and sync omega_memory.*."""

    def __init__(
        self,
        reader: ExportBundleReaderPort,
        pg_sync: PostgresMemorySyncPort,
        embedder: EmbeddingProviderPort | None = None,
    ) -> None:
        self._reader = reader
        self._pg_sync = pg_sync
        self._embedder = embedder

    def execute(
        self,
        export_dir: Any,
        *,
        apply_schema: bool = True,
        include_chunks: bool = False,
        allow_model_switch: bool = False,
    ) -> Result[dict[str, Any], Refusal]:
        bundle_res = self._reader.validate_bundle(export_dir)
        if bundle_res.is_err:
            return Err(bundle_res.unwrap_err())
        return self.execute_validated(
            bundle_res.unwrap(),
            apply_schema=apply_schema,
            include_chunks=include_chunks,
            allow_model_switch=allow_model_switch,
        )

    def execute_validated(
        self,
        bundle: ValidatedExportBundle,
        *,
        apply_schema: bool = True,
        include_chunks: bool = False,
        allow_model_switch: bool = False,
    ) -> Result[dict[str, Any], Refusal]:
        summary = bundle.summary
        snap = summary.snapshot_revision.value

        try:
            cards: list[dict[str, Any]] = []
            with self._reader.stream_verified_lines(
                bundle.cards_path, summary.result_cards_jsonl_sha256.value
            ) as card_lines:
                for line in card_lines:
                    if not line.strip():
                        continue
                    card = json.loads(line)
                    row_snap = card.get("snapshot_revision")
                    row_ver = card.get("claim_version", row_snap)
                    if row_snap != snap or row_ver != snap:
                        return Err(
                            Refusal(
                                AtlasErrorCode.SNAPSHOT_REVISION_MISMATCH,
                                f"Result card {card.get('result_id')} has snapshot_revision={row_snap!r}, "
                                f"claim_version={row_ver!r}, expected {snap!r}",
                            )
                        )
                    cards.append(card)
            if len(cards) != summary.total_result_cards:
                return Err(
                    Refusal(
                        AtlasErrorCode.EXPORT_ROW_COUNT_MISMATCH,
                        f"Result card count mismatch: expected {summary.total_result_cards}, got {len(cards)}",
                    )
                )

            chunks: list[dict[str, Any]] | None = None
            if include_chunks:
                chunks = []
                with self._reader.stream_verified_lines(
                    bundle.chunks_path, summary.chunks_jsonl_sha256.value
                ) as chunk_lines:
                    for line in chunk_lines:
                        if not line.strip():
                            continue
                        ck = json.loads(line)
                        if ck.get("snapshot_revision") != snap:
                            return Err(
                                Refusal(
                                    AtlasErrorCode.SNAPSHOT_REVISION_MISMATCH,
                                    f"Chunk {ck.get('chunk_id')} has snapshot_revision={ck.get('snapshot_revision')!r} != {snap!r}",
                                )
                            )
                        chunks.append(ck)
                if len(chunks) != summary.total_exported_chunks:
                    return Err(
                        Refusal(
                            AtlasErrorCode.EXPORT_ROW_COUNT_MISMATCH,
                            f"Chunk count mismatch: expected {summary.total_exported_chunks}, got {len(chunks)}",
                        )
                    )
        except ValueError as exc:
            return Err(Refusal(AtlasErrorCode.EXPORT_DIGEST_MISMATCH, str(exc)))

        if apply_schema:
            schema_res = self._pg_sync.apply_schema()
            if schema_res.is_err:
                return Err(schema_res.unwrap_err())

        content_hashes_by_id: dict[str, str] = {}
        text_by_hash: dict[str, str] = {}
        for card in cards:
            rid = str(card["result_id"])
            digest = compute_claim_content_sha256(card)
            content_hashes_by_id[rid] = digest
            if digest not in text_by_hash:
                text_by_hash[digest] = format_claim_embedding_text(card)

        embeddings_by_claim_id: dict[str, list[float]] = {}
        reused_claims = 0
        computed_unique = 0
        embedding_model = "none"
        embedding_dim = 0

        if self._embedder is not None:
            embedding_model = self._embedder.model_name
            embedding_dim = self._embedder.dimensions
            if embedding_dim != CLAIM_EMBEDDING_DIM:
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"Embedding provider {embedding_model!r} configured with dimensions={embedding_dim}, "
                        f"expected {CLAIM_EMBEDDING_DIM}",
                    )
                )

            existing_models_res = self._pg_sync.get_existing_claim_embedding_models()
            if existing_models_res.is_err:
                return Err(existing_models_res.unwrap_err())
            existing_models = sorted(existing_models_res.unwrap())
            mismatched_models = [m for m in existing_models if m != embedding_model]
            if mismatched_models and not allow_model_switch:
                return Err(
                    Refusal(
                        AtlasErrorCode.VALIDATION_ERROR,
                        f"Existing claim embeddings in PostgreSQL were generated with model(s) {mismatched_models!r}, "
                        f"cannot mix with requested model {embedding_model!r} without allow_model_switch=True",
                    )
                )

            ordered_hashes = list(text_by_hash.keys())
            cached_res = self._pg_sync.fetch_cached_claim_embeddings(
                ordered_hashes,
                embedding_model=embedding_model,
            )
            if cached_res.is_err:
                return Err(cached_res.unwrap_err())
            vectors_by_hash: dict[str, list[float]] = {
                h: vec
                for h, vec in cached_res.unwrap().items()
                if len(vec) == CLAIM_EMBEDDING_DIM
            }

            missing_hashes = [h for h in ordered_hashes if h not in vectors_by_hash]
            computed_unique = len(missing_hashes)
            if missing_hashes:
                missing_texts = [text_by_hash[h] for h in missing_hashes]
                emb_res = self._embedder.embed_texts(missing_texts)
                if emb_res.is_err:
                    return Err(emb_res.unwrap_err())
                new_vecs = emb_res.unwrap()
                if len(new_vecs) != len(missing_hashes):
                    return Err(
                        Refusal(
                            AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                            f"Embedding provider returned {len(new_vecs)} vectors for {len(missing_hashes)} inputs",
                        )
                    )
                for h, vec in zip(missing_hashes, new_vecs):
                    if len(vec) != CLAIM_EMBEDDING_DIM:
                        return Err(
                            Refusal(
                                AtlasErrorCode.VALIDATION_ERROR,
                                f"Embedding vector for {h[:12]} has length {len(vec)}, expected {CLAIM_EMBEDDING_DIM}",
                            )
                        )
                    vectors_by_hash[h] = [float(x) for x in vec]

            for rid, digest in content_hashes_by_id.items():
                vec = vectors_by_hash.get(digest)
                if vec is not None:
                    embeddings_by_claim_id[rid] = vec
                    if digest not in missing_hashes:
                        reused_claims += 1

        sync_res = self._pg_sync.sync_snapshot(
            summary=summary,
            cards=cards,
            content_hashes_by_claim_id=content_hashes_by_id,
            embeddings_by_claim_id=embeddings_by_claim_id,
            embedding_model=embedding_model if self._embedder is not None else None,
            chunks=chunks,
            include_chunks=include_chunks,
        )
        if sync_res.is_err:
            return Err(sync_res.unwrap_err())

        receipt = dict(sync_res.unwrap())
        stored = receipt.get("stored_snapshot_state")
        if isinstance(stored, dict):
            stored_models = [str(m) for m in (stored.get("embedding_models") or ())]
            effective_model = (
                stored_models[0]
                if len(stored_models) == 1
                else (",".join(stored_models) if stored_models else "none")
            )
            effective_dim = int(stored.get("embedding_dimensions") or 0)
            effective_claims = int(stored.get("claims_with_embeddings") or 0)
        else:
            effective_model = embedding_model
            effective_dim = embedding_dim
            effective_claims = len(embeddings_by_claim_id)

        receipt.update(
            {
                "snapshot_revision": snap,
                "include_chunks": include_chunks,
                "requested_embedding_model": embedding_model,
                "requested_embedding_dimensions": embedding_dim,
                "embedding_model": effective_model,
                "embedding_dimensions": effective_dim,
                "unique_claim_text_hashes": len(text_by_hash),
                "embeddings_supplied_claims": len(embeddings_by_claim_id),
                "embeddings_reused_claims": reused_claims,
                "embeddings_computed_unique": computed_unique,
                "claims_with_embeddings": effective_claims,
            }
        )
        return Ok(receipt)
