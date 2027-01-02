"""Unit tests for Python Vercel/Supabase/Upstash/GlobalConfig/Graph storage adapters."""

from __future__ import annotations

import json
from pathlib import Path
import tempfile

from storage.domain.models import (
    HEAD_EXCERPT_BYTES,
    MAX_INLINE_BLOB_BYTES,
    BlobAccessMode,
    StorageError,
    StorageErrorCode,
)
from storage.infrastructure.global_config_adapter import GlobalConfigAdapter
from storage.infrastructure.graph_store_adapter import DagV2StorageGraphAdapter
from storage.infrastructure.local_cas_adapter import LocalCasAdapter
from storage.infrastructure.supabase_cas_adapter import SupabaseCasAdapter
from storage.infrastructure.upstash_redis_adapter import UpstashRedisAdapter
from storage.infrastructure.vercel_blob_cas_adapter import VercelBlobCasAdapter
from storage.use_cases.blob_cas import GetBlobCasUseCase, PutBlobCasUseCase
from storage.use_cases.rate_limit_and_flags import CheckRateLimitUseCase, EvaluateFeatureFlagUseCase


def test_exact_type_equality_and_private_blob_truncation() -> None:
    err_a = StorageError(StorageErrorCode.NOT_FOUND, "missing")
    err_b = StorageError(StorageErrorCode.NOT_FOUND, "missing")
    assert err_a == err_b
    assert err_a != ("NOT_FOUND", "missing")

    with tempfile.TemporaryDirectory() as tmp:
        cas = VercelBlobCasAdapter(fallback_dir=Path(tmp), token="")
        put_uc = PutBlobCasUseCase(cas)
        get_uc = GetBlobCasUseCase(cas)

        small_res = put_uc.execute(b"hello world", content_type="text/plain")
        assert small_res.is_ok()
        small_meta = small_res.value
        assert small_meta.access == BlobAccessMode.PRIVATE
        assert small_meta.body_omitted is False
        assert small_meta.is_truncated is False

        fetched = get_uc.execute(small_meta.storage_key)
        assert fetched.is_ok()
        assert fetched.value.data == b"hello world"

        big_payload = ("A" * (MAX_INLINE_BLOB_BYTES + 500)).encode("utf-8")
        big_res = put_uc.execute(big_payload, content_type="text/plain")
        assert big_res.is_ok()
        big_meta = big_res.value
        assert big_meta.body_omitted is True
        assert big_meta.is_truncated is True
        assert big_meta.head_excerpt is not None
        assert big_meta.head_excerpt_bytes <= HEAD_EXCERPT_BYTES

        fetched_big = get_uc.execute(big_meta.storage_key)
        assert fetched_big.is_ok()
        assert fetched_big.value.data is None
        assert fetched_big.value.metadata.is_truncated is True

        supa = SupabaseCasAdapter(fallback_dir=Path(tmp), supabase_url="", service_role_key="")
        supa_res = supa.put_object(b"supa test")
        assert supa_res.is_ok()
        assert supa_res.value.access == BlobAccessMode.PRIVATE

        local = LocalCasAdapter(Path(tmp))
        assert local.get_object("cas/" + "0" * 64).is_err()


def test_upstash_redis_rate_limiter_and_global_config_fallback() -> None:
    redis = UpstashRedisAdapter(rest_url="", rest_token="")
    assert redis.set_cached("k1", "v1", ttl_seconds=30).is_ok()
    assert redis.get_cached("k1").value == "v1"

    rl_uc = CheckRateLimitUseCase(redis)
    assert rl_uc.execute("user:1", limit=2, window_seconds=60).is_ok()
    assert rl_uc.execute("user:1", limit=2, window_seconds=60).is_ok()
    third = rl_uc.execute("user:1", limit=2, window_seconds=60)
    assert third.is_err()
    assert third.error.code == StorageErrorCode.RATE_LIMITED

    with tempfile.TemporaryDirectory() as tmp:
        cfg_file = Path(tmp) / "flags.json"
        cfg_file.write_text(json.dumps({"custom_flag": True}), encoding="utf-8")
        cfg = GlobalConfigAdapter(local_config_path=cfg_file)
        flag_uc = EvaluateFeatureFlagUseCase(cfg)
        res = flag_uc.execute("custom_flag")
        assert res.is_ok()
        assert res.value.value is True
        assert res.value.source == "local_json_fallback"


def test_storage_graph_adapter_topological_chain() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        v2 = Path(tmp) / "v2"
        (v2 / "nodes" / "00").mkdir(parents=True)
        (v2 / "edges" / "00").mkdir(parents=True)
        for nid in ("DER-01", "DER-02", "DER-03"):
            (v2 / "nodes" / "00" / f"{nid.lower()}.json").write_text(
                json.dumps({"id": nid}), encoding="utf-8"
            )
        edges = [
            {"edge_id": "E1", "from_id": "DER-01", "to_id": "DER-02", "kind": "derives", "is_deductive": True},
            {"edge_id": "E2", "from_id": "DER-02", "to_id": "DER-03", "kind": "derives", "is_deductive": True},
        ]
        for idx, e in enumerate(edges):
            (v2 / "edges" / "00" / f"e{idx}.json").write_text(json.dumps(e), encoding="utf-8")

        graph = DagV2StorageGraphAdapter(v2)
        chain_res = graph.query_chain("DER-03")
        assert chain_res.is_ok()
        sub = chain_res.value
        assert sub.requires == ("DER-02",)
        assert sub.prerequisite_chain == ("DER-01", "DER-02", "DER-03")
