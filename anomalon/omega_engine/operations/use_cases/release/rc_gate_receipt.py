"""Measure G1–G5 and write the OEv1.0.0-rc.1 gate receipt.

The generator reads one detached checkout of HEAD. It does not invent a pass
when a command, a witness, or the native LGGR host is missing.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import re
import shlex
import sys
from pathlib import Path
from typing import Any

import yaml

from anomalon.omega_engine.operations.domain.release.errors import ReleaseMeasurementError
from anomalon.omega_engine.operations.domain.release.lggr import classify_gluing
from anomalon.omega_engine.operations.domain.release.models import (
    DeferredLists,
    GateResult,
    GateStatus,
    LggrAuditReport,
    RcGateReceipt,
    SurfaceReport,
    ToolchainInfo,
)
from anomalon.omega_engine.operations.domain.release.ports import (
    ILggrHost,
    IProcessExecutor,
    MeasurementPorts,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
RECEIPT_SCHEMA_VERSION = "omega.rc_gate_receipt.v1"
TARGET_VERSION = "1.0.0-rc.1"
SURFACES_RELATIVE = Path("anomalon/omega_engine/operations") / "domain" / "release" / "release_surfaces.yaml"
WITNESS_RELATIVE = Path("anomalon/omega_engine/operations") / "tests" / "cicd" / "test_gate_fire_witnesses.py"
# Modules holding test_fire_witness_<gate> functions. The challenge lint
# witnesses sit beside the lints they exercise.
WITNESS_MODULES = (
    WITNESS_RELATIVE,
    Path("anomalon/omega_engine/operations") / "tests" / "cicd" / "test_challenge_harness_lints.py",
)
_CITED_PATH = re.compile(r"`([a-zA-Z0-9_\-./]+\.(?:py|rs|yaml|toml|md))`")
_WITNESS_DEF = re.compile(r"^def (test_fire_witness_[A-Za-z0-9_]+)\(", re.MULTILINE)
_NOT_LINEAR = "not linear, not applied"


def load_surfaces_map(path: Path) -> dict[str, Any]:
    """Load the declared surface map YAML."""
    if not path.is_file():
        raise FileNotFoundError(f"Missing release surfaces map at {path}")
    data = yaml.safe_load(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ReleaseMeasurementError(f"Release surface map is not an object: {path}")
    return data


def measure_g1_owning_doc(surface_info: dict[str, Any], repo_root: Path) -> GateResult:
    """G1: the owning document exists, and every path it cites exists at HEAD."""
    owning_doc = surface_info.get("owning_document")
    if not owning_doc:
        return GateResult(
            gate_id="G1",
            status=GateStatus.FAIL,
            detail="no owning document specified for surface",
        )
    doc_path = repo_root / owning_doc
    if not doc_path.is_file():
        return GateResult(
            gate_id="G1",
            status=GateStatus.FAIL,
            detail=f"owning document not found: {owning_doc}",
            evidence_path=owning_doc,
        )

    missing: list[str] = []
    cited = _CITED_PATH.findall(doc_path.read_text(encoding="utf-8"))
    for cited_path in dict.fromkeys(cited):
        at_root = repo_root / cited_path
        beside_doc = doc_path.parent / cited_path
        if not at_root.exists() and not beside_doc.exists():
            missing.append(cited_path)

    if missing:
        return GateResult(
            gate_id="G1",
            status=GateStatus.FAIL,
            detail=f"owning document cites {len(missing)} missing module path(s) at HEAD: {missing[:3]}",
            evidence_path=owning_doc,
        )
    return GateResult(
        gate_id="G1",
        status=GateStatus.PASS,
        detail=f"owning document verified and {len(cited)} cited path(s) exist at HEAD",
        evidence_path=owning_doc,
    )


def measure_g2_fixture(
    surface_info: dict[str, Any], executor: IProcessExecutor, repo_root: Path
) -> GateResult:
    """G2: the documented fixture command exits 0."""
    return _command_gate(
        "G2",
        surface_info.get("fixture_command"),
        missing_detail="no documented fixture command specified for surface",
        pass_detail="fixture command executed successfully (exit 0)",
        fail_prefix="fixture command failed",
        executor=executor,
        cwd=repo_root,
        timeout=600,
    )


def measure_g3_trace_harness(
    surface_info: dict[str, Any], executor: IProcessExecutor, repo_root: Path
) -> GateResult:
    """G3: the receipt verifier exits 0. A non-zero exit fails the gate."""
    return _command_gate(
        "G3",
        surface_info.get("receipt_verifier"),
        missing_detail="no cross-surface trace or receipt verifier specified",
        pass_detail="receipt verifier completed successfully (exit 0)",
        fail_prefix="receipt verifier failed",
        executor=executor,
        cwd=repo_root,
        timeout=600,
    )


def measure_g4_runbook(
    surface_info: dict[str, Any], executor: IProcessExecutor, repo_root: Path
) -> GateResult:
    """G4: run the surface RUNBOOK. A missing runbook is not measurable, which is red."""
    runbook_path_str = surface_info.get("runbook_path")
    if not runbook_path_str:
        return GateResult(
            gate_id="G4",
            status=GateStatus.NOT_MEASURED,
            detail="surface has no RUNBOOK.md (not measurable)",
        )
    rb_path = repo_root / runbook_path_str
    if not rb_path.is_file():
        return GateResult(
            gate_id="G4",
            status=GateStatus.FAIL,
            detail=f"RUNBOOK.md not found at {runbook_path_str}",
            evidence_path=runbook_path_str,
        )
    command = (
        "python -m anomalon.omega_engine.operations.use_cases.cicd.runbook_execution "
        f"--runbook {runbook_path_str}"
    )
    ret, stdout, stderr = executor.run_command(
        [
            sys.executable,
            "-m",
            "anomalon.omega_engine.operations.use_cases.cicd.runbook_execution",
            "--runbook",
            runbook_path_str,
        ],
        cwd=repo_root,
        timeout=600,
    )
    if ret != 0:
        return GateResult(
            gate_id="G4",
            status=GateStatus.FAIL,
            detail=f"runbook execution failed with exit code {ret}: {_snippet(stdout, stderr)}",
            command=command,
            evidence_path=runbook_path_str,
        )
    return GateResult(
        gate_id="G4",
        status=GateStatus.PASS,
        detail="all runbook commands executed successfully",
        command=command,
        evidence_path=runbook_path_str,
    )


def measure_g5_no_blind_gates(surface_info: dict[str, Any], repo_root: Path) -> GateResult:
    """G5: each declared law-test id has a fire-witness function. No surface-name shortcut."""
    raw_ids = surface_info.get("fire_witness_ids") or []
    if not isinstance(raw_ids, list):
        return GateResult(
            gate_id="G5",
            status=GateStatus.FAIL,
            detail="fire_witness_ids must be a list of gate ids",
        )
    witness_posix = WITNESS_RELATIVE.as_posix()
    if not raw_ids:
        return GateResult(
            gate_id="G5",
            status=GateStatus.FAIL,
            detail="no fire_witness_ids declared for surface",
        )
    witness_path = repo_root / WITNESS_RELATIVE
    if not witness_path.is_file():
        return GateResult(
            gate_id="G5",
            status=GateStatus.FAIL,
            detail=f"fire witness module missing: {witness_posix}",
            evidence_path=witness_posix,
        )
    defined = _defined_witnesses(repo_root)
    missing = [witness_function_name(gate_id) for gate_id in raw_ids if witness_function_name(gate_id) not in defined]
    if missing:
        return GateResult(
            gate_id="G5",
            status=GateStatus.FAIL,
            detail=f"missing fire witness function(s): {missing}",
            evidence_path=witness_posix,
        )
    return GateResult(
        gate_id="G5",
        status=GateStatus.PASS,
        detail=f"fire witness functions present for {list(raw_ids)}",
        evidence_path=witness_posix,
    )


def measure_surface(
    surface_key: str,
    surface_info: dict[str, Any],
    executor: IProcessExecutor,
    repo_root: Path,
) -> SurfaceReport:
    """Measure G1–G5 for one surface."""
    is_policy = surface_info.get("is_policy_surface", True)
    if type(is_policy) is not bool:
        raise ReleaseMeasurementError(f"is_policy_surface for {surface_key} must be bool")
    return SurfaceReport(
        surface_key=surface_key,
        name=surface_info.get("name", surface_key),
        root_path=surface_info.get("root_path", ""),
        is_policy_surface=is_policy,
        g1_owning_doc=measure_g1_owning_doc(surface_info, repo_root),
        g2_fixture=measure_g2_fixture(surface_info, executor, repo_root),
        g3_trace_harness=measure_g3_trace_harness(surface_info, executor, repo_root),
        g4_runbook=measure_g4_runbook(surface_info, executor, repo_root),
        g5_no_blind_gates=measure_g5_no_blind_gates(surface_info, repo_root),
        notes=surface_info.get("notes", ""),
    )


def witness_function_name(gate_id: str) -> str:
    """Map ``cargo_impacted_crate_tests_v1`` to ``test_fire_witness_cargo_impacted_crate_tests``."""
    stem = re.sub(r"_v\d+$", "", gate_id)
    return f"test_fire_witness_{stem}"


def generate_rc_receipt(ports: MeasurementPorts) -> RcGateReceipt:
    """Measure the checkout from ``ports`` and return the receipt."""
    head_commit = ports.git.get_head_commit()
    commit_time = ports.git.get_commit_timestamp()
    tree = ports.checkout.materialize()
    try:
        return _measure_tree(tree, head_commit, commit_time, ports.executor, ports.lggr_host)
    finally:
        ports.checkout.release(tree)


def write_rc_receipt(receipt: RcGateReceipt, output_path: Path | None = None) -> tuple[Path, Path]:
    """Write sorted indented JSON and a SHA-256 sidecar of those exact bytes."""
    target = output_path or (
        REPO_ROOT / "anomalon/omega_engine/operations" / "evidence" / "release" / "oev1.0.0-rc.1" / "rc_gate_receipt.json"
    )
    target.parent.mkdir(parents=True, exist_ok=True)
    payload_json = json.dumps(receipt.to_dict(), indent=2, sort_keys=True) + "\n"
    target.write_text(payload_json, encoding="utf-8", newline="\n")
    digest = hashlib.sha256(payload_json.encode("utf-8")).hexdigest()
    sidecar = target.with_suffix(".json.sha256")
    sidecar.write_text(f"{digest}  {target.name}\n", encoding="utf-8", newline="\n")
    return target, sidecar


def verify_rc_receipt(receipt_path: Path) -> None:
    """Refuse when the sidecar digest is not the SHA-256 of the receipt bytes."""
    payload = receipt_path.read_bytes()
    sidecar = receipt_path.with_suffix(".json.sha256")
    if not sidecar.is_file():
        raise ReleaseMeasurementError(f"Missing receipt sidecar: {sidecar}")
    recorded = sidecar.read_text(encoding="utf-8").strip().split()
    digest = hashlib.sha256(payload).hexdigest()
    if len(recorded) != 2 or recorded[0] != digest or recorded[1] != receipt_path.name:
        raise ReleaseMeasurementError(f"Receipt sidecar does not match {receipt_path.name}")


def _measure_tree(
    tree: Path,
    head_commit: str,
    commit_time: str,
    executor: IProcessExecutor,
    lggr_host: ILggrHost,
) -> RcGateReceipt:
    surface_map = load_surfaces_map(tree / SURFACES_RELATIVE)
    policy_raw = surface_map.get("surfaces") or {}
    info_raw = surface_map.get("informational_surfaces") or {}
    policy = {key: measure_surface(key, info, executor, tree) for key, info in policy_raw.items()}
    informational = {key: measure_surface(key, info, executor, tree) for key, info in info_raw.items()}
    lggr_audit = _lggr_audit(tree, policy, lggr_host)
    blockers = _blockers(policy)
    return RcGateReceipt(
        schema_version=RECEIPT_SCHEMA_VERSION,
        operator_acceptance="NOT_GIVEN",
        rc_ready=len(blockers) == 0 and lggr_audit.audit_passed,
        target_version=TARGET_VERSION,
        head_commit=head_commit,
        commit_timestamp=commit_time,
        toolchain=_toolchain(executor, tree),
        policy_surfaces=policy,
        informational_surfaces=informational,
        lggr_audit=lggr_audit,
        deferred=_deferred_lists(),
        blockers=blockers,
    )


def _blockers(policy: dict[str, SurfaceReport]) -> list[dict[str, Any]]:
    blockers: list[dict[str, Any]] = []
    for key, surface in policy.items():
        if surface.is_surface_ready:
            continue
        reasons = {
            gate_id: gate.detail
            for gate_id, gate in surface.gate_results().items()
            if gate.status != GateStatus.PASS
        }
        blockers.append(
            {
                "surface": key,
                "name": surface.name,
                "failed_gates": list(reasons),
                "reasons": reasons,
            }
        )
    return blockers


def _lggr_audit(
    tree: Path,
    policy: dict[str, SurfaceReport],
    lggr_host: ILggrHost,
) -> LggrAuditReport:
    comparisons: list[dict[str, Any]] = []
    for key, surface in policy.items():
        e1, e2, eg = _comparison_bits(surface)
        verdict = classify_gluing(e1, e2, eg)
        host_error = lggr_host.confirm_classify(e1, e2, eg)
        comparisons.append(
            {
                "surface": key,
                **verdict,
                "host_confirmed": host_error is None,
                "host_error": host_error,
            }
        )
    has_lggr = any(row["has_local_green_global_red"] for row in comparisons)
    host_confirmed = all(row["host_confirmed"] for row in comparisons)
    return LggrAuditReport(
        d1_failure_modes_covered=_d1_failure_modes_covered(tree),
        lggr1_evaluator_defect={
            "policy_surface_comparisons": comparisons,
            "has_local_green_global_red": has_lggr,
            "host_confirmed": host_confirmed,
        },
        lggr5_soundness={gate_id: _NOT_LINEAR for gate_id in _required_gate_ids()},
        audit_passed=(not has_lggr) and host_confirmed,
    )


def _comparison_bits(surface: SurfaceReport) -> tuple[bool, bool, bool]:
    """e1 is G1∧G4∧G5, e2 is the G3 verifier, eg is the G2 fixture."""
    results = surface.gate_results()
    e1 = all(results[gate_id].status == GateStatus.PASS for gate_id in ("G1", "G4", "G5"))
    e2 = results["G3"].status == GateStatus.PASS
    eg = results["G2"].status == GateStatus.PASS
    return e1, e2, eg


def _d1_failure_modes_covered(tree: Path) -> bool:
    if not (tree / WITNESS_RELATIVE).is_file():
        return False
    defined = _defined_witnesses(tree)
    return all(witness_function_name(gate_id) in defined for gate_id in _required_gate_ids())


def _required_gate_ids() -> tuple[str, ...]:
    from anomalon.omega_engine.operations.domain.cicd import GateDisposition
    from anomalon.omega_engine.operations.domain.cicd.catalog import GATE_CATALOG_V3
    from anomalon.omega_engine.operations.infrastructure.cicd.gate_catalog_loader import (
        ensure_gate_catalog,
    )

    ensure_gate_catalog()
    return tuple(
        gate.gate_id
        for gate in GATE_CATALOG_V3
        if gate.disposition is GateDisposition.REQUIRED
    )


def _toolchain(executor: IProcessExecutor, repo_root: Path) -> ToolchainInfo:
    def version_of(cmd: list[str]) -> str | None:
        _code, stdout, stderr = executor.run_command(cmd, cwd=repo_root, timeout=30)
        output = (stdout or stderr).strip()
        return output.splitlines()[0] if output else None

    return ToolchainInfo(
        python_version=version_of([sys.executable, "--version"]) or sys.version.split()[0],
        cargo_version=version_of(["cargo", "--version"]),
        lake_version=version_of(["lake", "--version"]),
        pdflatex_version=version_of(["pdflatex", "--version"]),
        pandoc_version=version_of(["pandoc", "--version"]),
        lake_build_ddc=_lake_build(
            executor,
            repo_root / "research" / "omega_engine_discrete_deformation_calculus" / "lean4",
        ),
        lake_build_algos=_lake_build(
            executor,
            repo_root / "research" / "omega_engine_prime_algos" / "lean4",
        ),
    )


def _lake_build(executor: IProcessExecutor, package_dir: Path) -> str | None:
    if not package_dir.is_dir():
        return None
    code, _stdout, _stderr = executor.run_command(["lake", "build"], cwd=package_dir, timeout=600)
    return "SUCCESS" if code == 0 else f"FAIL({code})"


def _deferred_lists() -> DeferredLists:
    return DeferredLists(
        d2=[
            {"id": "D2-FOC-01", "description": "FOC second-stage repairs (a2 != 0) deferred to next minor"},
            {"id": "D2-XI-01", "description": "Xi density action deferred to next minor"},
            {"id": "D2-LGGR-01", "description": "LGGR IV and VI in the engine deferred to next minor"},
        ],
        d3=[
            {
                "id": "D3-ATLAS-01",
                "description": "10 cross-package references in coda_atlas root reconciliation deferred",
            }
        ],
        d5=[
            {
                "id": "D5-RUN-01",
                "description": "run-turn, run-bout, run, --prompt live execution unversioned until providers exist",
            },
            {
                "id": "D5-DDC-01",
                "description": "Holes 3-5 of DDC AUTHORITY_STATUS.md typed CallerAttested until external attestation boundary",
            },
        ],
        d6=[
            {
                "id": "D6-DDA-01",
                "description": "omega_contracts.v1.json lines 1729 & 1734 unreconciled DDA pins (discrete_deformation_algebra, mub_cochain) kept as RECONCILIATION_REQUIRED per human choice (a)",
            }
        ],
    )


def _command_gate(
    gate_id: str,
    command: object,
    *,
    missing_detail: str,
    pass_detail: str,
    fail_prefix: str,
    executor: IProcessExecutor,
    cwd: Path,
    timeout: int,
) -> GateResult:
    if not isinstance(command, str) or not command.strip():
        return GateResult(gate_id=gate_id, status=GateStatus.FAIL, detail=missing_detail)
    parts = shlex.split(command)
    if parts and parts[0] == "python":
        parts[0] = sys.executable
    code, stdout, stderr = executor.run_command(parts, cwd=cwd, timeout=timeout)
    if code != 0:
        return GateResult(
            gate_id=gate_id,
            status=GateStatus.FAIL,
            detail=f"{fail_prefix} with exit {code}: {_snippet(stdout, stderr)}",
            command=command,
        )
    return GateResult(gate_id=gate_id, status=GateStatus.PASS, detail=pass_detail, command=command)


def _snippet(stdout: str, stderr: str) -> str:
    text = (stderr or stdout).strip()
    limit = 400
    if len(text) <= limit:
        return text
    return text[:limit] + "..."


def _witness_function_names(source: str) -> set[str]:
    return set(_WITNESS_DEF.findall(source))


def _defined_witnesses(root: Path) -> set[str]:
    defined: set[str] = set()
    for rel in WITNESS_MODULES:
        path = root / rel
        if path.is_file():
            defined |= _witness_function_names(path.read_text(encoding="utf-8"))
    return defined


def main(argv: list[str] | None = None) -> int:
    import argparse

    from anomalon.omega_engine.operations.frontend.presenters.rc_receipt_presenter import RcReceiptPresenter
    from anomalon.omega_engine.operations.infrastructure.release.adapters import live_measurement_ports

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", "-o", default=None, help="Path to write rc_gate_receipt.json")
    parser.add_argument("--json", action="store_true", help="Output JSON payload to stdout")
    args = parser.parse_args(argv)
    try:
        receipt = generate_rc_receipt(live_measurement_ports(REPO_ROOT))
    except (ReleaseMeasurementError, FileNotFoundError) as exc:
        print(exc, file=sys.stderr)
        return 2
    return RcReceiptPresenter.render_and_save(receipt, Path(args.output) if args.output else None, args.json)


if __name__ == "__main__":
    sys.exit(main())


