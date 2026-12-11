"""Gate: the OpenRouter wire (URL, HTTP client, SDK) lives in one place.

The URL is defined in ``providers/openai_compat.py``. HTTP to OpenRouter is made only by
``omega_engine_woland/infrastructure/providers/``. Every other Python module obtains a
transport or gateway from there, or refuses with a typed error. Exact retained
artifacts receive historical handling only after byte verification around the scan.
Other legacy code is listed in ``openrouter_call_site_debt.json``; that list may only shrink.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path

from omega_engine_operations.use_cases.cicd import challenge_harness_lints as lints

REPO = Path(__file__).resolve().parents[3]
URL_OWNER = "omega_engine_woland/infrastructure/providers/openai_compat.py"
HTTP_OWNER_PREFIX = "omega_engine_woland/infrastructure/providers/"
# Names HTTP client libraries as strings to forbid them; makes no request.
CHECKER = "omega_engine_pfp/infrastructure/architecture_fitness.py"
DEBT = Path(__file__).with_name("openrouter_call_site_debt.json")

_EXEMPT_PARTS = ("/tests/", "source_snapshot/", "frozen_sources/", "source_archive/", "recovered_sources/",
                 "adapted_sources/", "source_files/")
_HTTP_CLIENT = re.compile(
    r"urllib\.request\.urlopen|\burlopen\(|\brequests\.(?:get|post|Session)|\bhttpx\.|\bOpenAI\(|"
    r"\bAsyncOpenAI\(|^\s*(?:import|from)\s+(?:requests|httpx|openai)\b", re.M)


def _tracked_python() -> list[str]:
    out = subprocess.run(["git", "ls-files", "-z", "--", "*.py"], cwd=REPO, check=True,
                         capture_output=True, text=True).stdout
    return sorted(p for p in out.split("\0") if p and not Path(p).name.startswith("test_")
                  and not any(part in "/" + p for part in _EXEMPT_PARTS))


def offenders() -> dict[str, list[str]]:
    found: dict[str, list[str]] = {}
    for rel in _tracked_python():
        path = REPO / rel
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        low = text.lower()
        if "openrouter" not in low or rel == CHECKER:
            continue
        reasons = []
        if "openrouter.ai" in low and rel != URL_OWNER:
            reasons.append("URL_LITERAL")
        if _HTTP_CLIENT.search(text) and not rel.startswith(HTTP_OWNER_PREFIX):
            reasons.append("HTTP_CLIENT")
        if reasons:
            found[rel] = reasons
    return found


def live_offenders() -> dict[str, list[str]]:
    """Keep raw findings; disposition only exact artifacts verified around this scan."""
    historical = lints.historical_source_paths(REPO)
    found = offenders()
    if lints.historical_source_paths(REPO) != historical:
        raise lints.HistoricalCustodyError("historical inventory changed during call-site scan")
    return {path: reasons for path, reasons in found.items() if path not in historical}


def test_no_new_openrouter_call_site():
    debt = json.loads(DEBT.read_text(encoding="utf-8"))["files"]
    new = {p: r for p, r in live_offenders().items() if p not in debt}
    assert not new, f"OpenRouter call infrastructure outside omega_engine_woland providers: {new}"


def test_debt_list_only_shrinks():
    debt = json.loads(DEBT.read_text(encoding="utf-8"))["files"]
    found = live_offenders()
    stale = sorted(p for p in debt if p not in found)
    assert not stale, f"remove from openrouter_call_site_debt.json (no longer offending): {stale}"


RUST_OWNER_PREFIX = "omega_engine/crates_rs/omega_woland/src/providers/"


def test_rust_openrouter_url_only_in_omega_providers():
    out = subprocess.run(["git", "ls-files", "-z", "--", "*.rs"], cwd=REPO, check=True,
                         capture_output=True, text=True).stdout
    stray = sorted(
        p for p in out.split("\0")
        if p and not p.startswith(RUST_OWNER_PREFIX) and "/tests/" not in "/" + p
        and "openrouter.ai" in (REPO / p).read_text(encoding="utf-8", errors="replace").lower())
    assert not stray, f"OpenRouter URL in Rust outside omega_woland providers: {stray}"
