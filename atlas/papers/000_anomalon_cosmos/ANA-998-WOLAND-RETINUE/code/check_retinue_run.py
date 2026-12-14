"""Check the shipped W-RUN gates against the predicates named in ANA-998.

AuthorityEffect: None. This script does not open a socket and does not call a model.
"""

from __future__ import annotations

import importlib.util
import sys
import urllib.request
from pathlib import Path


PAPER_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = PAPER_DIR.parents[3]
ANALYZE = REPO_ROOT / "experiments" / "anomalon" / "omega_engine_moscow" / "analyze_routine"
HELD_OUT = (
    "experiments/anomalon/omega_engine_moscow/woland/002_first_consolidation.md",
    "experiments/anomalon/omega_engine_moscow/woland/003_kwik_kwio_and_matryoshka_design.md",
)


def _load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"could not load {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def _refuse_http(*_args, **_kwargs):
    raise AssertionError("HTTP call occurred")


def main() -> int:
    urllib.request.urlopen = _refuse_http
    distill = _load("ana998_matryoshka_distill", ANALYZE / "matryoshka_distill.py")
    suite = _load("ana998_woland_live_suite", ANALYZE / "woland_live_suite.py")
    urllib.request.urlopen = _refuse_http
    suite.urllib.request.urlopen = _refuse_http
    suite.llm_call.urllib.request.urlopen = _refuse_http

    failures: list[str] = []

    def check(name: str, ok: bool) -> None:
        if not ok:
            failures.append(name)

    check("runner_version", distill.RUNNER_VERSION == "v1.3")
    check("exact_full_l4", distill.archive_gate_admitted("FULL", "l4") is True)
    check("trailing_completeness", distill.archive_gate_admitted("FULL ", "l4") is False)
    check("trailing_stop", distill.archive_gate_admitted("FULL", "l4 ") is False)
    for path in distill.WAVE0_PATHS:
        check(f"wave0_feeds:{path}", distill.wave0_feeds_extraction(path) is True)
    for path in HELD_OUT:
        check(f"held_out:{path}", distill.wave0_feeds_extraction(path) is False)
        check(f"held_out_absent:{path}", path not in distill.WAVE0_PATHS)

    pool = list(distill.DEFAULT_FREE_MODELS)
    chosen = distill.pick_different_family(pool[0], pool)
    check(
        "different_family",
        distill.model_family(chosen) != distill.model_family(pool[0]) and chosen in pool,
    )
    try:
        distill.pick_different_family("meta/muse-ember-1.1:free", ["meta/muse-ember-1.1:free", "meta/other"])
        check("same_family_refuses", False)
    except RuntimeError as exc:
        check("same_family_refuses", "M-08" in str(exc))

    check("live_unauthorized", suite.live_mode_authorized("live") is False)
    check("offline_authorized", suite.live_mode_authorized("offline") is True)
    check("live_main", suite.main(["--mode", "live"]) == 2)

    missing = suite.run_offline({}, suite._mock_openrouter, suite._mock_fugu, fallback_url="")
    check("missing_base_ok_false", missing["ok"] is False)
    check("missing_base_http", missing["http_calls"] == 0)
    check(
        "missing_base_error",
        missing["error"] == "fugu-ultra-v2.0: FUGU_BASE_URL is not set in .env",
    )
    fallback = suite.run_offline(
        {},
        suite._mock_openrouter,
        suite._mock_fugu,
        fallback_url="https://silent-fallback.invalid/v1",
    )
    check("fallback_rejected", fallback["ok"] is False and fallback["fallback_rejected"] is True)
    check("fallback_http", fallback["http_calls"] == 0)
    check("fallback_not_requested", "silent-fallback.invalid" not in fallback["error"])

    if failures:
        print("FAIL")
        for name in failures:
            print(name)
        return 1
    print("PASS ana998-retinue-run")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
