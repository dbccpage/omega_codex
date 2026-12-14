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

TRANSPORT_LOG: list[tuple[str, dict]] = []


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
    TRANSPORT_LOG.append(("openrouter", payload))
    return {"ok": True, "family": "openrouter", "model": payload.get("model", "")}


def _mock_fugu(payload: dict) -> dict:
    TRANSPORT_LOG.append(("fugu", payload))
    return {"ok": True, "family": "fugu", "model": payload.get("model", "")}


def run_offline(
    env: dict[str, str],
    openrouter_transport,
    fugu_transport,
    fallback_url: str = "",
) -> dict:
    """Run one offline bout, or return the fail-closed error when ``FUGU_BASE_URL`` is missing.

    ``fallback_url`` is never requested. When it is non-empty the bout is a failure
    and neither transport is called.
    """
    if str(fallback_url or "").strip():
        try:
            resolve_fugu_base(env)
        except RuntimeError as exc:
            return {
                "ok": False,
                "error": str(exc),
                "http_calls": 0,
                "transport_calls": 0,
                "fallback_rejected": True,
            }
        return {
            "ok": False,
            "error": "silent fallback URL is a failure",
            "http_calls": 0,
            "transport_calls": 0,
            "fallback_rejected": True,
        }
    try:
        base = resolve_fugu_base(env)
    except RuntimeError as exc:
        return {
            "ok": False,
            "error": str(exc),
            "http_calls": 0,
            "transport_calls": 0,
            "fallback_rejected": True,
        }
    openrouter_reply = openrouter_transport(
        {"provider": "openrouter", "model": "meta/muse-ember-1.1:free"}
    )
    fugu_reply = fugu_transport(
        {"provider": "fugu", "model": _fugu_entry()[3], "base": base}
    )
    families = {
        str(openrouter_reply.get("family", "")),
        str(fugu_reply.get("family", "")),
    }
    if "" in families or len(families) < 2:
        return {
            "ok": False,
            "error": "mocked providers did not return two families",
            "http_calls": 0,
            "transport_calls": len(TRANSPORT_LOG),
            "fallback_rejected": False,
        }
    return {
        "ok": True,
        "error": "",
        "http_calls": 0,
        "transport_calls": len(TRANSPORT_LOG),
        "fugu_base": base,
        "fallback_rejected": False,
    }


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
