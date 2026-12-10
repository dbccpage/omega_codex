"""Router decisions with recorded bodies. These tests open no socket."""

from __future__ import annotations

import json

import pytest

from anomalon.omega_engine.woland.providers import HttpResult, Router, openrouter_block, require_public_https


class ScriptTransport:
    def __init__(self, results: list[HttpResult]) -> None:
        self.results = list(results)
        self.posts: list[dict] = []
        self.gets: list[str] = []

    def post(self, url: str, headers: dict, body: bytes, timeout: float) -> HttpResult:
        self.posts.append({"url": url, "headers": headers, "body": json.loads(body.decode("utf-8"))})
        if not self.results:
            return HttpResult(500, "{}")
        return self.results.pop(0)

    def get(self, url: str, headers: dict, timeout: float) -> HttpResult:
        self.gets.append(url)
        if not self.results:
            return HttpResult(500, "{}")
        return self.results.pop(0)


def _ok(model: str, text: str = "ok") -> HttpResult:
    return HttpResult(
        200,
        json.dumps({"model": model, "choices": [{"message": {"content": text}}]}),
    )


def test_chat_url_must_be_public_https():
    for url in (
        "http://integrate.api.nvidia.com/v1/chat/completions",
        "https://127.0.0.1/v1/chat/completions",
        "https://10.1.2.3/v1/chat/completions",
        "https://localhost/v1/chat/completions",
        "https://user:secret@integrate.api.nvidia.com/v1/chat/completions",
    ):
        with pytest.raises(KeyError):
            require_public_https(url)
    allowed = require_public_https("https://integrate.api.nvidia.com/v1/chat/completions")
    assert allowed.startswith("https://integrate.api.nvidia.com/")


def test_openrouter_nonzero_price_refuses_before_socket():
    transport = ScriptTransport([])
    router = Router({"OPENROUTER_API_KEY": "synthetic-openrouter-key"}, transport, prices={"meta/llama:free": ("0", "1")})
    result = router.call(
        "tier_other_family",
        "prompt",
        slots=[("openrouter", "meta/llama:free")],
    )
    assert result.refused
    assert result.reason == "openrouter price is not the string 0"
    assert transport.posts == []
    assert transport.gets == []


def test_openrouter_id_without_free_suffix_is_refused():
    transport = ScriptTransport([])
    router = Router({}, transport, prices={"meta/llama": ("0", "0")})
    reason = openrouter_block("meta/llama", ("0", "0"))
    assert reason == "model id does not end in :free"
    result = router.call("tier_other_family", "prompt", slots=[("openrouter", "meta/llama")])
    assert result.refused
    assert transport.posts == []
    assert transport.gets == []


def test_fugu_quota_skips_to_the_next_id_once():
    transport = ScriptTransport(
        [
            HttpResult(429, '{"error":"weekly quota exhausted"}'),
            _ok("nvidia-small"),
            _ok("nvidia-small"),
        ]
    )
    env = {
        "FUGU_API_KEY": "synthetic-fugu-key",
        "FUGU_BASE_URL": "https://fugu.example/v1",
        "NVIDIA_API_KEY": "synthetic-nvidia-key",
        "NVIDIA_BASE_URL": "https://nvidia.example/v1",
    }
    router = Router(env, transport)
    slots = [("fugu", "fugu-large"), ("nvidia", "nvidia-small")]
    first = router.call("tier_strong_free", "prompt", slots=slots)
    assert first.refused is False
    assert first.returned == "nvidia-small"
    second = router.call("tier_strong_free", "prompt", slots=slots)
    assert second.returned == "nvidia-small"
    fugu_posts = [row for row in transport.posts if "fugu.example" in row["url"]]
    assert len(fugu_posts) == 1
    assert any(item.error == "fugu quota exhausted" for item in first.attempts)
    assert any(item.error == "fugu quota already closed" for item in second.attempts)


def test_nvidia_429_tries_the_next_id_and_stops_after_two_retries():
    transport = ScriptTransport([HttpResult(429, "{}") for _ in range(4)])
    env = {"NVIDIA_API_KEY": "synthetic-nvidia-key", "NVIDIA_BASE_URL": "https://nvidia.example/v1"}
    router = Router(env, transport)
    slots = [(f"nvidia", f"model-{index}") for index in range(4)]
    result = router.call("tier_strong_free", "prompt", slots=slots)
    assert result.refused
    assert [row["body"]["model"] for row in transport.posts] == ["model-0", "model-1", "model-2"]
    assert len(transport.posts) == 3


def test_error_string_redacts_a_key():
    key = "synthetic-nvidia-key"
    transport = ScriptTransport([HttpResult(500, f"upstream failed {key}")])
    env = {"NVIDIA_API_KEY": key, "NVIDIA_BASE_URL": "https://nvidia.example/v1"}
    router = Router(env, transport)
    result = router.call("tier_strong_free", "prompt", slots=[("nvidia", "model-a")])
    assert result.refused
    assert key not in (result.reason or "")
    assert "[REDACTED]" in (result.reason or "")
    assert all(key not in (item.error or "") for item in result.attempts)


def test_check_refuses_when_the_only_id_matches_the_writer():
    transport = ScriptTransport([_ok("same-id")])
    env = {"NVIDIA_API_KEY": "synthetic-nvidia-key", "NVIDIA_BASE_URL": "https://nvidia.example/v1"}
    router = Router(env, transport)
    result = router.call(
        "tier_other_family",
        "grade this",
        exclude_returned={"same-id"},
        slots=[("nvidia", "same-id")],
    )
    assert result.refused
    assert transport.posts == []
    assert result.attempts[0].error == "returned model id matches the writer"
    assert result.attempts[0].skipped is True


def test_gemini_key_stays_out_of_the_url():
    key = "synthetic-gemini-key"
    transport = ScriptTransport(
        [HttpResult(200, json.dumps({"modelVersion": "gemini-flash", "candidates": [{"content": {"parts": [{"text": "ok"}]}}]}))]
    )
    router = Router({"GEMINI_API_KEY": key}, transport)
    result = router.call("tier_strong_free", "prompt", slots=[("gemini", "gemini-flash")])
    assert result.returned == "gemini-flash"
    url = transport.posts[0]["url"]
    assert key not in url
    assert url.endswith(":generateContent")
    assert "x-goog-api-key" in transport.posts[0]["headers"]
