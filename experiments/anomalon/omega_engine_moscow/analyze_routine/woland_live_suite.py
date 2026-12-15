"""Offline OpenRouter and Fugu harness. AuthorityEffect: None.

`--mode offline` uses in-process mocks. A missing ``FUGU_BASE_URL`` fails closed
with the error raised by ``llm_call`` and does not open a socket. A fallback URL
is rejected and is not requested.

`--mode live` is refused. This module does not call a provider.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import sys
import urllib.request
from pathlib import Path


def _load_llm_call():
    path = Path(__file__).resolve().with_name("llm_call.py")
    spec = importlib.util.spec_from_file_location("woland_live_suite_llm_call", path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"could not load {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


llm_call = _load_llm_call()


def _fugu_entry():
    for row in llm_call.REGISTRY:
        if row[1] == "fugu-ultra-v2.0":
            return row
    raise RuntimeError("fugu-ultra-v2.0 is missing from the llm_call registry")


def live_mode_authorized(mode: str) -> bool:
    """Only offline mode is authorized. Live mode is a refusal."""
    return mode == "offline"


def resolve_fugu_base(env: dict[str, str]) -> str:
    """Return ``FUGU_BASE_URL`` with no default. An empty value raises the shipped ``llm_call`` error before any socket."""
    entry = _fugu_entry()
    token, _keyname = llm_call.BASES["fugu"]
    name = token[1:] if str(token).startswith("@") else str(token)
    raw = env.get(name, "")
    base = raw.strip().rstrip("/") if isinstance(raw, str) else ""
    if not base:
        try:
            llm_call.call(entry, "ping", "", 1, "", env, 1.0)
        except RuntimeError:
            raise
        raise RuntimeError(f"{entry[1]}: {name} is not set in .env")
    return base


def _mock_openrouter(payload: dict) -> dict:
    return {"ok": True, "family": "openrouter", "model": payload.get("model", "")}


def _mock_fugu(payload: dict) -> dict:
    return {"ok": True, "family": "fugu", "model": payload.get("model", "")}


def _observed_count(reply: dict, key: str) -> int:
    value = reply.get(key, 0)
    if type(value) is not int or value < 0:
        return 0
    return value


def _receipt(
    *,
    ok: bool,
    error: str,
    http_calls: int = 0,
    provider_dispatches: int = 0,
    mock_invocations: int = 0,
    mock_calls: list | None = None,
    fallback_rejected: bool = False,
    fugu_base: str = "",
) -> dict:
    body = {
        "ok": ok,
        "error": error,
        "mock_invocations": mock_invocations,
        "http_calls": http_calls,
        "provider_dispatches": provider_dispatches,
        "transport_calls": http_calls,
        "mock_calls": mock_calls or [],
        "fallback_rejected": fallback_rejected,
    }
    if fugu_base:
        body["fugu_base"] = fugu_base
    return body


def run_offline(
    env: dict[str, str],
    openrouter_transport,
    fugu_transport,
    fallback_url: str = "",
) -> dict:
    """Run one offline bout. Observations belong to this call, not a process-global log.

    A closure call is a mock invocation. ``http_calls`` is the sum of explicit
    counts on the replies and is 0 for the in-process mocks. A non-empty
    fallback, including ``" "``, is rejected before either transport is called.
    """
    if fallback_url != "":
        try:
            resolve_fugu_base(env)
        except RuntimeError as exc:
            return _receipt(ok=False, error=str(exc), fallback_rejected=True)
        return _receipt(
            ok=False,
            error="silent fallback URL is a failure",
            fallback_rejected=True,
        )
    try:
        base = resolve_fugu_base(env)
    except RuntimeError as exc:
        return _receipt(ok=False, error=str(exc), fallback_rejected=False)
    openrouter_payload = {"provider": "openrouter", "model": "meta/muse-ember-1.1:free"}
    fugu_payload = {"provider": "fugu", "model": _fugu_entry()[3], "base": base}
    openrouter_reply = openrouter_transport(openrouter_payload)
    fugu_reply = fugu_transport(fugu_payload)
    replies = (
        ("openrouter", openrouter_payload, openrouter_reply),
        ("fugu", fugu_payload, fugu_reply),
    )
    http_calls = 0
    provider_dispatches = 0
    mock_calls = []
    for name, payload, reply in replies:
        if isinstance(reply, dict):
            http_calls += _observed_count(reply, "http_calls")
            provider_dispatches += _observed_count(reply, "provider_dispatches")
        mock_calls.append({"provider": name, "payload": payload})
    shared = {
        "http_calls": http_calls,
        "provider_dispatches": provider_dispatches,
        "mock_invocations": len(replies),
        "mock_calls": mock_calls,
        "fugu_base": base,
    }
    if not isinstance(openrouter_reply, dict) or not isinstance(fugu_reply, dict):
        return _receipt(ok=False, error="unsuccessful provider response", **shared)
    if openrouter_reply.get("ok") is not True or fugu_reply.get("ok") is not True:
        return _receipt(ok=False, error="unsuccessful provider response", **shared)
    families = {
        str(openrouter_reply.get("family", "")),
        str(fugu_reply.get("family", "")),
    }
    if "" in families or len(families) < 2:
        return _receipt(
            ok=False,
            error="mocked providers did not return two families",
            **shared,
        )
    return _receipt(ok=True, error="", **shared)


def _load_env_file(path: str) -> dict[str, str]:
    if not path:
        return {}
    return llm_call.load_env(Path(path))


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Woland live suite. Live mode is not authorized.")
    parser.add_argument("--mode", choices=["offline", "live"], required=True)
    parser.add_argument("--env-file", default="")
    parser.add_argument("--fallback-url", default="")
    args = parser.parse_args(argv)
    if not live_mode_authorized(args.mode):
        print("ERROR: --mode live is not authorized", file=sys.stderr)
        return 2
    receipt = run_offline(
        _load_env_file(args.env_file),
        _mock_openrouter,
        _mock_fugu,
        fallback_url=args.fallback_url,
    )
    print(json.dumps(receipt))
    if receipt["ok"]:
        return 0
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
