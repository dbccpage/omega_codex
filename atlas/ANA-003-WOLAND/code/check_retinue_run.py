"""Check the shipped W-RUN gates against the predicates named in ANA-998.

AuthorityEffect: None. This script does not open a socket and does not call a model.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import subprocess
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
INDEPENDENT_WAVE0 = (
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/001_the_omega_engine.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/textbook.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/the_white_barn.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/unified_narrative_system.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/unified_trace_system.md",
)
AUTHORITY_KEYS = (
    "required_tests_complete",
    "offline_scope_complete",
    "live_scope_authorized",
    "live_scope_complete",
    "archive_authorized",
    "w_run_allowed_archive",
)
LOCAL_EXECUTION = "not a committed-source W-RUN certificate"


def lean_fallback_rejected(fallback: str) -> bool:
    """The Lean rule is `fallback != ""`. It does not strip."""
    return fallback != ""


def _authority_assignment(clause: str) -> tuple[str, str] | None:
    if "=" not in clause:
        return None
    key, value = clause.split("=", 1)
    key = key.strip()
    value = value.strip()
    if not key or any(not (ch.isalnum() or ch == "_") for ch in key):
        return None
    if value not in {"true", "false", "[]"}:
        return None
    return key, value


def parse_authority_record(ledger: str) -> dict[str, str]:
    """One authority record. Prose lines are ignored. A duplicate key is an error."""
    record: dict[str, str] = {}
    for line in ledger.splitlines():
        clauses = [part.strip() for part in line.split(" AND ")] if " AND " in line else [line.strip()]
        assignments = []
        for clause in clauses:
            parsed = _authority_assignment(clause)
            if parsed is not None and (clause == line.strip() or " AND " in line):
                assignments.append(parsed)
        if " AND " in line and len(assignments) != len(clauses):
            raise ValueError("contradictory authority line")
        if " AND " not in line and _authority_assignment(line.strip()) is None:
            continue
        for key, value in assignments:
            if key in record:
                raise ValueError(f"duplicate authority field `{key}`")
            record[key] = value
    return record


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


def _git_bytes(args: list[str]) -> bytes:
    return subprocess.check_output(["git", *args], cwd=REPO_ROOT)


def _git_text(args: list[str]) -> str:
    return _git_bytes(args).decode("utf-8").strip()


def receipt_binding_failures(receipt: dict, *, command_exit: int | None = None) -> list[str]:
    """Accept a clean or dirty receipt. Refuse a certificate.

    A clean receipt is valid when `w_run_certificate` is not true and the bound
    commit, file digests, and command exit match this tree. `git_commit` is the
    tested commit. It is an ancestor of HEAD, including HEAD. The commit id
    cannot sit inside its own tree, so equality with HEAD is not required when
    a later commit adds this receipt.
    """
    failures: list[str] = []

    def bad(name: str) -> None:
        failures.append(name)

    if receipt.get("authority_effect") != "None":
        bad("receipt_authority_none")
    if receipt.get("w_run_certificate") is True:
        bad("receipt_not_certificate")

    dirty = receipt.get("dirty_worktree")
    if not isinstance(dirty, bool):
        bad("dirty_worktree_bool")

    commit = receipt.get("git_commit")
    commit_ok = (
        isinstance(commit, str)
        and len(commit) == 40
        and all(ch in "0123456789abcdef" for ch in commit)
    )
    if not commit_ok:
        bad("git_commit_sha")
        commit = None
    else:
        try:
            kind = _git_text(["cat-file", "-t", commit])
        except subprocess.CalledProcessError:
            kind = ""
        if kind != "commit":
            bad("bound_commit_exists")
            commit = None
        elif subprocess.call(
            ["git", "merge-base", "--is-ancestor", commit, "HEAD"],
            cwd=REPO_ROOT,
        ):
            bad("bound_commit_ancestor")

    try:
        status = _git_text(["status", "--porcelain"])
    except subprocess.CalledProcessError:
        status = "status-failed"
        bad("worktree_status")
    if isinstance(dirty, bool) and status != "status-failed":
        if dirty is False and status != "":
            bad("clean_receipt_on_dirty_tree")
        if dirty is True and status == "":
            bad("dirty_receipt_on_clean_tree")

    digests = receipt.get("dependency_digests")
    if not isinstance(digests, dict) or not digests:
        bad("dependency_digests")
    else:
        for path, digest in digests.items():
            if (
                not isinstance(path, str)
                or path.startswith("worktree-not-in-git:")
                or not isinstance(digest, str)
            ):
                bad(f"tracked_digest:{path}")
                continue
            if commit is None:
                bad(f"digest_commit:{path}")
                continue
            try:
                blob = _git_bytes(["cat-file", "blob", f"{commit}:{path}"])
            except subprocess.CalledProcessError:
                bad(f"digest_blob_missing:{path}")
                continue
            if hashlib.sha256(blob).hexdigest() != digest:
                bad(f"digest_commit:{path}")
            if subprocess.call(
                ["git", "diff", "--quiet", commit, "--", path],
                cwd=REPO_ROOT,
            ):
                bad(f"digest_checkout:{path}")

    registry = receipt.get("test_registry_digest")
    registry_rel = (
        "experiments/anomalon/omega_engine_moscow/analyze_routine/"
        "WOLAND_RETINUE_TEST_PLAN.json"
    )
    if not isinstance(registry, str) or commit is None:
        bad("test_registry_digest")
    else:
        try:
            registry_blob = _git_bytes(["cat-file", "blob", f"{commit}:{registry_rel}"])
        except subprocess.CalledProcessError:
            registry_blob = b""
        if hashlib.sha256(registry_blob).hexdigest() != registry:
            bad("test_registry_digest")

    command = receipt.get("command")
    exit_code = receipt.get("exit_code")
    if not isinstance(command, str) or not command.strip():
        bad("command_present")
        command = None
    if isinstance(exit_code, bool) or not isinstance(exit_code, int):
        bad("exit_code_int")
    elif command is not None:
        if command_exit is None:
            command_exit = subprocess.run(command, cwd=REPO_ROOT, shell=True).returncode
        if command_exit != exit_code:
            bad("exit_matches_command")
    return failures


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

    present_env = {"FUGU_BASE_URL": "https://mocks.invalid/v1"}
    bout = suite.run_offline(present_env, suite._mock_openrouter, suite._mock_fugu, fallback_url="")
    check("offline_bout_ok", bout["ok"] is True)
    check("offline_bout_http", bout["http_calls"] == 0)
    check("offline_bout_mocks", bout["mock_invocations"] == 2)
    check("offline_bout_dispatches", bout["provider_dispatches"] == 0)
    for sample in (" ", "https://silent-fallback.invalid/v1", ""):
        observed = suite.run_offline(
            present_env,
            suite._mock_openrouter,
            suite._mock_fugu,
            fallback_url=sample,
        )
        check(
            f"fallback_matches_lean:{sample!r}",
            (observed["fallback_rejected"] is True) == lean_fallback_rejected(sample),
        )
        check(f"fallback_http:{sample!r}", observed["http_calls"] == 0)
        if sample != "":
            check(f"fallback_no_mock:{sample!r}", observed["mock_invocations"] == 0)

    ledger_path = ANALYZE / "WOLAND_RETINUE_DONE.md"
    ledger_text = ledger_path.read_text(encoding="utf-8")
    try:
        record = parse_authority_record(ledger_text)
        check("ledger_parses", True)
    except ValueError:
        record = {}
        check("ledger_parses", False)
    for key in AUTHORITY_KEYS:
        check(f"ledger_key:{key}", key in record)
    check("ledger_archive_false", record.get("archive_authorized") == "false")
    check("ledger_allow_empty", record.get("w_run_allowed_archive") == "[]")
    check("ledger_required_tests_complete", record.get("required_tests_complete") == "true")
    check("ledger_offline_scope_complete", record.get("offline_scope_complete") == "true")
    for key in (
        "live_scope_authorized",
        "live_scope_complete",
    ):
        check(f"ledger_{key}_false", record.get(key) == "false")
    check("ledger_keys_unique", len(record) == len(set(record)))
    try:
        parse_authority_record(
            "archive_authorized = false\narchive_authorized = true\n"
        )
        check("contradictory_archive", False)
    except ValueError:
        check("contradictory_archive", True)
    try:
        parse_authority_record("archive_authorized = false AND archive_authorized = true")
        check("contradictory_archive_and", False)
    except ValueError:
        check("contradictory_archive_and", True)

    check("wave0_count", len(INDEPENDENT_WAVE0) == 5)
    check(
        "wave0_independent",
        tuple(sorted(distill.WAVE0_PATHS)) == tuple(sorted(INDEPENDENT_WAVE0)),
    )
    check("ledger_local_execution", LOCAL_EXECUTION in ledger_text)
    paper = (PAPER_DIR / "paper.md").read_text(encoding="utf-8")
    check("paper_local_execution", LOCAL_EXECUTION in paper)
    receipt_path = REPO_ROOT / "src" / "omega_engine" / "woland" / "receipts" / "w-run-closure.json"
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    for name in receipt_binding_failures(receipt):
        check(name, False)

    if failures:
        print("FAIL")
        for name in failures:
            print(name)
        return 1
    print("PASS ana998-retinue-run")
    print("reported local execution is " + LOCAL_EXECUTION)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
