"""The supplemental audit uses committed source bytes, not diff fragments."""

from types import SimpleNamespace

import pytest

from omega_engine_governance.infrastructure.cicd_process_flow import review_pr as review
from omega_engine_operating_system.adapters.rust_host import ffi
from omega_engine_operations.use_cases.cicd import host_tools
from omega_engine_operations.use_cases.symbol_game_runner.symbol_game_runner_use_case import (
    SymbolGameRunnerUseCase,
)
from omega_engine_pfp.infrastructure.adapters import exact_rust_adapter


def test_non_python_change_does_not_claim_native_valuation(monkeypatch, tmp_path):
    def git(_root, *args, **kwargs):
        return SimpleNamespace(stdout="" if "--name-only" in args else "a text diff", returncode=0)

    monkeypatch.setattr(review, "run_git", git)
    monkeypatch.setattr(
        host_tools,
        "ensure_symbol_game_host",
        lambda _root: (_ for _ in ()).throw(AssertionError("must not build")),
    )
    result = review.check_symbol_game_cochains(
        tmp_path, base_sha="a" * 40, head_sha="b" * 40, pr_number="1"
    )
    assert result["status"] == "PASS"
    assert result["terminal_status"] == "NO_APPLICABLE_PYTHON_INPUTS"
    assert result["rounds_completed"] == 0
    assert result["evidence_sha256"] is None


def test_candidate_sources_are_read_at_the_exact_head(monkeypatch, tmp_path):
    calls = []
    captured = {}
    source = "# preserved preamble\nx = 1\ny = 2\n"

    def git(_root, *args, **kwargs):
        calls.append(args)
        value = (
            "pkg/model.py\0" if "--name-only" in args else source if args[0] == "show" else "+y = 2"
        )
        return SimpleNamespace(stdout=value, returncode=0)

    def audit(self, **kwargs):
        captured.update(kwargs)
        return {"terminal_status": "EXACT_REPAIR", "evidence_sha256": "c" * 64}

    monkeypatch.setattr(review, "run_git", git)
    monkeypatch.setattr(host_tools, "ensure_symbol_game_host", lambda _root: tmp_path / "host")
    monkeypatch.setattr(ffi, "RustSymbolGameHost", lambda **kwargs: object())
    monkeypatch.setattr(exact_rust_adapter, "RustExactEngineAdapter", lambda **kwargs: object())
    monkeypatch.setattr(SymbolGameRunnerUseCase, "run_pr_diff_audit", audit)
    result = review.check_symbol_game_cochains(
        tmp_path, base_sha="a" * 40, head_sha="b" * 40, pr_number="1"
    )
    assert result["status"] == "PASS"
    assert ("show", "b" * 40 + ":pkg/model.py") in calls
    assert captured["source_files"] == {"pkg.model": source}
    assert captured["diff_text"] == "+y = 2"


def test_missing_source_object_remains_a_warning(monkeypatch, tmp_path):
    def git(_root, *args, **kwargs):
        if args[0] == "show":
            raise RuntimeError("missing candidate object")
        return SimpleNamespace(
            stdout="pkg/model.py\0" if "--name-only" in args else "diff", returncode=0
        )

    monkeypatch.setattr(review, "run_git", git)
    result = review.check_symbol_game_cochains(
        tmp_path, base_sha="a" * 40, head_sha="b" * 40, pr_number="1"
    )
    assert result["status"] == "WARN"
    assert "missing candidate object" in result["detail"]


def test_failed_diff_is_not_replaced_with_placeholder_evidence(monkeypatch, tmp_path):
    def unavailable(*args, **kwargs):
        raise RuntimeError("diff unavailable")

    monkeypatch.setattr(review, "run_git", unavailable)
    result = review.check_symbol_game_cochains(
        tmp_path, base_sha="a" * 40, head_sha="b" * 40, pr_number="1"
    )
    assert result["status"] == "WARN"
    assert result["evidence_sha256"] is None
    assert "diff unavailable" in result["detail"]


@pytest.mark.parametrize(
    "path_count, source_size, expected_reads", [(257, 0, 0), (4, 1_100_000, 2)]
)
def test_source_budget_stops_collection_early(
    monkeypatch, tmp_path, path_count, source_size, expected_reads
):
    reads = []

    def git(_root, *args, **kwargs):
        if args[0] == "show":
            reads.append(args[1])
            value = "#" * source_size
        else:
            value = (
                "\0".join(f"pkg/m{i}.py" for i in range(path_count))
                if "--name-only" in args
                else "diff"
            )
        return SimpleNamespace(stdout=value, returncode=0)

    monkeypatch.setattr(review, "run_git", git)
    result = review.check_symbol_game_cochains(
        tmp_path, base_sha="a" * 40, head_sha="b" * 40, pr_number="1"
    )
    assert result["status"] == "WARN"
    assert "SOURCE_CARRIER_BUDGET_EXCEEDED" in result["detail"]
    assert len(reads) == expected_reads
