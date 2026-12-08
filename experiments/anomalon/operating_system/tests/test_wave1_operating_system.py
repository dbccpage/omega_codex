"""Wave 1 verification suite for Topic 7 (operating_system).

Zero mocks. Exercises DECOMPOSITION_MANIFEST.yaml disk counts, RuntimeRequestV2 /
RuntimeOutcomeV2 / RuntimeRefusalV1 bounds (RQ-OS-01), OeosFfiSeamCatalogV1,
safe_relative_ic_path Windows safety + junction refusal, and fail-closed
SandboxPostureV1 (RQ-OS-02).

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util
import pathlib
import re
import subprocess
import sys

import pytest
import yaml

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
OS_DIR = REPO_ROOT / "experiments" / "anomalon" / "operating_system"
MANIFEST_PATH = OS_DIR / "DECOMPOSITION_MANIFEST.yaml"
CONTRACTS_PATH = OS_DIR / "contracts.py"


def _load_contracts():
    spec = importlib.util.spec_from_file_location("os_wave1_contracts", CONTRACTS_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


contracts = _load_contracts()


def _count_files(path: pathlib.Path, *, include_pycache: bool = False) -> int:
    if path.is_file():
        return 1
    files = [item for item in path.rglob("*") if item.is_file()]
    if include_pycache:
        return len(files)
    return len(
        [item for item in files if "__pycache__" not in item.parts and item.suffix != ".pyc"]
    )


def test_decomposition_manifest_schema_and_exact_disk_counts() -> None:
    manifest = yaml.safe_load(MANIFEST_PATH.read_text(encoding="utf-8"))
    assert manifest["schema_version"] == "moscow.wave1_decomposition_manifest.v1"
    assert manifest["topic"] == "operating_system"
    assert manifest["tier"] == "tier1"
    assert manifest["authority_effect"] == "None"
    assert manifest["genesis_effect"] == "None"
    assert set(manifest["terms"].keys()) == {"holds_on", "supplies_terms"}
    assert manifest["owned_woland_paths"] == []

    owned_paths = [entry["path"] for entry in manifest["owned_pfp_paths"]]
    assert owned_paths == [
        "experiments/pfp/ops/operating_system",
        "experiments/pfp/ops/operations",
        "experiments/pfp/pfp/ffi.py",
    ]

    decision_ids = {entry["id"] for entry in manifest["open_decisions"]}
    assert {"W-05", "OS-DEC-01", "OS-DEC-02"} <= decision_ids

    neg_ids = {entry["id"] for entry in manifest["negative_controls_retained"]}
    assert "omega_sandbox_isolation_unavailable" in neg_ids

    for section in (
        "owned_pfp_paths",
        "world_b_rust_owners",
        "world_c_rust_references",
        "read_only_dependencies",
    ):
        for entry in manifest[section]:
            target = REPO_ROOT / entry["path"]
            status = entry.get("status", "PRESENT_IN_LOCAL_COPY")
            if status == "ABSENT_IN_LOCAL_COPY":
                assert not target.exists(), entry["path"]
                assert entry["file_count"] == 0
                continue
            assert target.exists(), entry["path"]
            assert _count_files(target, include_pycache=False) == entry["file_count"], (
                f"file_count mismatch for {entry['path']}"
            )


def test_runtime_request_v2_and_outcome_v2_bounds_rq_os_01() -> None:
    for action in ("provider_http_file", "woland_support_file", "symbol_host_runtime"):
        req = contracts.RuntimeRequestV2(
            action=action,
            request_id=f"req-{action}-1",
            canonical_payload=b'{"ok":true}',
            terms_ref="terms:oeos:wave1",
        )
        assert req.schema == "omega.runtime.request.v2"
        assert req.action == action
        assert len(req.payload_sha256) == 64

    boundary_ok = contracts.RuntimeRequestV2(
        action="provider_http_file",
        request_id="req-exact-limit",
        canonical_payload=b"x" * contracts.RUNTIME_MAX_REQUEST_BYTES,
        terms_ref="terms:oeos:wave1",
    )
    assert len(boundary_ok.canonical_payload) == 65_536

    with pytest.raises(contracts.RuntimeContractError) as exc_info:
        contracts.RuntimeRequestV2(
            action="provider_http_file",
            request_id="req-too-large",
            canonical_payload=b"x" * (contracts.RUNTIME_MAX_REQUEST_BYTES + 1),
            terms_ref="terms:oeos:wave1",
        )
    assert exc_info.value.refusal.code == "HOST_RUNTIME_REQUEST_TOO_LARGE"
    assert exc_info.value.refusal.dispatch_phase == "PRE_DISPATCH_REFUSED"
    assert exc_info.value.refusal.authority_effect == "None"
    assert not exc_info.value.refusal.is_budget_chargeable

    req_obj, outcome_err = contracts.build_runtime_request_outcome(
        action="unknown_action",
        request_id="req-bad-action",
        canonical_payload=b"{}",
        terms_ref="terms:oeos:wave1",
    )
    assert req_obj is None
    assert outcome_err is not None and outcome_err.is_refused
    assert outcome_err.refusal is not None
    assert outcome_err.refusal.code == "HOST_RUNTIME_ACTION_DISALLOWED"
    assert outcome_err.refusal.dispatch_phase == "PRE_DISPATCH_REFUSED"

    req_empty, outcome_empty = contracts.build_runtime_request_outcome(
        action="woland_support_file",
        request_id="req-empty",
        canonical_payload=b"",
        terms_ref="terms:oeos:wave1",
    )
    assert req_empty is None
    assert outcome_empty is not None and outcome_empty.refusal is not None
    assert outcome_empty.refusal.code == "HOST_RUNTIME_REQUEST_INVALID"

    post_unknown = contracts.RuntimeRefusalV1(
        code="HOST_DISPATCH_TIMEOUT",
        dispatch_phase="POST_DISPATCH_UNKNOWN",
        detail="child timed out after request transmission",
    )
    assert post_unknown.is_budget_chargeable

    with pytest.raises(ValueError):
        contracts.RuntimeRefusalV1(
            code="BAD_PHASE",
            dispatch_phase="SENT_MAYBE",  # type: ignore[arg-type]
            detail="invalid phase",
        )

    ok_outcome = contracts.RuntimeOutcomeV2.from_result(b'{"status":"done"}')
    assert ok_outcome.is_ok and not ok_outcome.is_refused
    assert ok_outcome.authority_effect == "None"
    assert ok_outcome.receipt_sha256 is not None and len(ok_outcome.receipt_sha256) == 64

    with pytest.raises(ValueError):
        contracts.RuntimeOutcomeV2(
            status="OK",
            canonical_result=b"{}",
            receipt_sha256="not-hex",
        )


def test_oeos_ffi_seam_catalog_v1() -> None:
    catalog = contracts.OeosFfiSeamCatalogV1.default()
    assert catalog.authority_effect == "None"
    assert len(catalog.subprocess_paths) == 3
    assert {item.path_id for item in catalog.subprocess_paths} == {
        "woland_support_file",
        "provider_http_file",
        "symbol_host_runtime",
    }
    assert len(catalog.pyo3_modules) == 2
    assert {item.module_name for item in catalog.pyo3_modules} == {
        "omega_operad_theory_rs",
        "omega_mub",
    }


def test_safe_relative_ic_path_rejects_unsafe_and_reserved_names(
    tmp_path: pathlib.Path,
) -> None:
    valid = contracts.safe_relative_ic_path("_ic/odni/migration/activation.json")
    assert valid == pathlib.Path("_ic", "odni", "migration", "activation.json")

    invalid_paths = [
        "",
        "_ic/../secret.json",
        "_ic/./secret.json",
        "_ic\\odni\\file.json",
        "/_ic/odni/file.json",
        "_ic//odni/file.json",
        "_ic/odni/file.json/",
        "_ic/odni/C:stream.json",
        "_ic/odni/trailing.",
        "_ic/odni/trailing ",
        "_ic/odni/bad\x01name.json",
        "pfp/ffi.py",
    ]
    reserved_names = [
        "CON",
        "PRN",
        "AUX",
        "NUL",
        "con.txt",
        "nul.json",
        *[f"COM{i}" for i in range(1, 10)],
        *[f"LPT{i}.log" for i in range(1, 10)],
    ]
    for name in reserved_names:
        invalid_paths.append(f"_ic/odni/{name}")

    for bad in invalid_paths:
        with pytest.raises(contracts.IcCustodyPathRefusal) as exc_info:
            contracts.safe_relative_ic_path(bad)
        assert exc_info.value.code == "UNSAFE_PATH", bad

    real_ic_dir = tmp_path / "_ic" / "odni"
    real_ic_dir.mkdir(parents=True)
    checked = contracts.safe_relative_ic_path(
        "_ic/odni/manifest.json", repo_root=tmp_path
    )
    assert checked == (tmp_path.absolute() / "_ic" / "odni" / "manifest.json")

    if sys.platform == "win32":
        target_dir = tmp_path / "external_target"
        target_dir.mkdir()
        junction_parent = tmp_path / "_ic" / "junction_test"
        subprocess.run(
            ["cmd", "/c", "mklink", "/J", str(junction_parent), str(target_dir)],
            check=True,
            capture_output=True,
            text=True,
        )
        with pytest.raises(contracts.IcCustodyPathRefusal) as exc_info:
            contracts.safe_relative_ic_path(
                "_ic/junction_test/payload.json", repo_root=tmp_path
            )
        assert exc_info.value.code == "REPARSE_REFUSED"


def test_sandbox_posture_v1_fail_closed_rq_os_02() -> None:
    posture = contracts.SandboxPostureV1()
    assert posture.outcome == "IsolationUnavailable"
    assert posture.code == "ISOLATION_UNAVAILABLE"
    assert posture.posix_posture == "IsolationUnavailable"
    assert posture.windows_posture == "IsolationUnavailable"
    assert posture.job_objects_are_security_boundary is False
    assert posture.allows_child_spawn is False
    assert posture.authority_effect == "None"

    outcome = posture.evaluate_launch(["py", "-3.12", "-c", "print(1)"])
    assert outcome.is_refused
    assert outcome.refusal is not None
    assert outcome.refusal.code == "ISOLATION_UNAVAILABLE"
    assert outcome.refusal.dispatch_phase == "PRE_DISPATCH_REFUSED"
    assert outcome.refusal.authority_effect == "None"

    with pytest.raises(ValueError):
        contracts.SandboxPostureV1(allows_child_spawn=True)  # type: ignore[arg-type]


def test_wave1_artifacts_claim_hygiene_and_no_mocks() -> None:
    import ast

    forbidden = (
        "proves",
        "guarantees",
        "mathematically verifies",
        "fundamentally",
        "true intelligence",
        "impossible",
        "universal",
        "flawless",
        "perfectly",
        "clearly",
        "obviously",
        "simply",
        "merely",
        "weaponized",
        "admission",
    )
    for path in (MANIFEST_PATH, CONTRACTS_PATH):
        lower = path.read_text(encoding="utf-8").lower()
        for word in forbidden:
            assert re.search(rf"\b{re.escape(word)}\b", lower) is None, (
                f"forbidden word {word!r} in {path}"
            )

    for py_path in (CONTRACTS_PATH, pathlib.Path(__file__)):
        tree = ast.parse(py_path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert "unittest.mock" not in alias.name
            elif isinstance(node, ast.ImportFrom):
                assert "unittest.mock" not in (node.module or "")
                for alias in node.names:
                    assert alias.name != "MagicMock"
            elif isinstance(node, ast.Name):
                assert node.id != "MagicMock"
