"""Offline convergence verification tests across PFP, Anomalon, and TFQM."""

from __future__ import annotations

import copy
import json
import subprocess
import sys
from pathlib import Path

import pytest

from omega_engine_pfp.convergence.verify import (
    MANIFEST_PATH,
    PFP_COMMIT,
    TFQM_COMMIT,
    _verify_workflows_source_json,
    normalize_pfp_quantum_source,
    verify_convergence,
)


def test_convergence_manifest_passes_with_zero_mismatches() -> None:
    report = verify_convergence()
    assert report["ok"] is True, report["mismatches"]
    assert report["quantum_physics_parity"] == "202/202"
    assert report["mismatch_count"] == 0
    assert report["mismatches"] == []
    assert report["workflows_source_json"]["present"] is True


def test_manifest_pins_commits_divergences_and_lean4_bindings() -> None:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    pins = manifest["upstream_pins"]
    assert pins["proposal_fidelity_protocol_pfp"]["commit"] == PFP_COMMIT
    assert pins["theory_of_finite_quantum_mechanics"]["commit"] == TFQM_COMMIT

    reconciled = {
        item["module"]: item["classification"]
        for item in manifest["normalization_rules"]["reconciled_divergences"]
    }
    assert reconciled == {
        "mub/non_cyclic_falser.rs": "schema_namespace_rename",
        "product_defect_bound.rs": "schema_namespace_rename",
        "process_matrix.rs": "anomalon_strict_anti_clamp_ahead",
    }

    modules = manifest["quantum_physics_parity"]["modules"]
    assert len(modules) == 202
    bound = [m for m in modules if m["lean4_binding"] is not None]
    unbound = [m for m in modules if m["lean4_binding"] is None]
    assert len(bound) >= 25
    assert len(unbound) >= 1
    assert manifest["tfqm_lean4_toolchain_and_receipts"]["lean_toolchain"]["value"] == "leanprover/lean4:v4.35.0"
    assert len(manifest["pfp_evidence_digests"]["contract_scores"]) >= 100
    assert len(manifest["pfp_evidence_digests"]["mutation_receipts"]) >= 10


def test_normalization_preserves_orbital_identifier_and_maps_namespaces() -> None:
    sample = (
        'const SCHEMA: &str = "core.mub6.non_cyclic_falser.v2";\n'
        'const DEFECT: &str = "core.quantum_physics.product_defect.model.v1";\n'
        "use core_number_theory::rational::Rational;\n"
        "let core_1s_energy = 1;\n"
    )
    out = normalize_pfp_quantum_source(sample, "sample.rs")
    assert '"omega.mub6.non_cyclic_falser.v2"' in out
    assert '"omega.quantum_physics.product_defect.model.v1"' in out
    assert "omega_number_theory::rational::Rational" in out
    assert "core_1s_energy" in out


def test_tampered_digest_is_refused() -> None:
    manifest = copy.deepcopy(json.loads(MANIFEST_PATH.read_text(encoding="utf-8")))
    manifest["quantum_physics_parity"]["modules"][0]["anomalon_normalized_sha256"] = "0" * 64
    report = verify_convergence(manifest_data=manifest)
    assert report["ok"] is False
    assert report["mismatch_count"] >= 1


def test_workflow_manifest_is_read_from_the_selected_checkout(tmp_path: Path) -> None:
    source = tmp_path / "omega_engine_pfp" / "workflows" / "SOURCE.json"
    source.parent.mkdir(parents=True)
    source.write_text('{"source_commit": "selected-checkout", "files": []}', encoding="utf-8")

    mismatches: list[str] = []
    report = _verify_workflows_source_json(tmp_path, None, mismatches)

    assert report == {"present": True, "source_commit": "selected-checkout", "checked_files": 0}
    assert mismatches == []


def test_linked_control_files_are_refused(tmp_path: Path) -> None:
    target = tmp_path / "original.json"
    target.write_text('{"source_commit": "selected-checkout", "files": []}', encoding="utf-8")
    link = tmp_path / "omega_engine_pfp" / "workflows" / "SOURCE.json"
    link.parent.mkdir(parents=True)
    try:
        link.symlink_to(target)
    except OSError as exc:
        pytest.skip(f"cannot create a symlink on this host: {exc}")

    with pytest.raises(ValueError, match="control must be a regular file"):
        verify_convergence(manifest_path=link)

    mismatches: list[str] = []
    result = _verify_workflows_source_json(tmp_path, None, mismatches)
    assert result == {"present": False, "checked_files": 0}
    assert "control must be a regular file" in mismatches[0]


def test_cli_check_exits_zero() -> None:
    res = subprocess.run(
        [sys.executable, "-m", "omega_engine_pfp.convergence", "--check"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0, res.stdout + res.stderr
    assert "PASS" in res.stdout
    assert "quantum_physics=202/202" in res.stdout
