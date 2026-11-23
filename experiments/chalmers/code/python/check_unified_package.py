"""Single offline verification gate for the consolidated experiments/chalmers package.

Standard library only, deterministic, zero floating-point operations, zero network calls.
Runs all preserved v1 and Reunion verifiers, both Wave 2 exact Python verifiers, AST
zero-float hygiene checks, direct standalone Lean 4.33.0 compilation and #print axioms
audits (never running lake build), unified claim-ledger and relative-link validation,
Claim Hygiene and Terms lexicon scans, and SHA-256 receipt verification.

Usage from repository root:
    py -3.12 experiments/chalmers/code/python/check_unified_package.py --write-receipt --verify-history
    py -3.12 experiments/chalmers/code/python/check_unified_package.py --verify-history
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import importlib.util
import json
import os
import platform
import re
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path
from types import ModuleType


def _load_sibling_module(mod_name: str) -> ModuleType:
    for key in (
        f"experiments.chalmers.code.python.{mod_name}",
        mod_name,
    ):
        existing = sys.modules.get(key)
        if existing is not None:
            return existing
    try:
        pkg = importlib.import_module(f"experiments.chalmers.code.python.{mod_name}")
        return pkg
    except ImportError:
        pass
    mod_path = Path(__file__).resolve().with_name(f"{mod_name}.py")
    spec = importlib.util.spec_from_file_location(mod_name, mod_path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load {mod_path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    try:
        spec.loader.exec_module(mod)
    except Exception:
        sys.modules.pop(mod_name, None)
        raise
    return mod


verify_ghz_receipt_file = _load_sibling_module("unified_ghz_bell_probe").verify_receipt_file
verify_sd_receipt_file = _load_sibling_module("sustained_difference_calculus").verify_receipt_file
_m1b_audit_mod = _load_sibling_module("continuing_correction_audit")
verify_m1b_receipt_file = _m1b_audit_mod.verify_receipt_file
verify_m1b_swarm_receipt_offline = _m1b_audit_mod.verify_m1b_swarm_receipt_offline
_m2_audit_mod = _load_sibling_module("closed_interferometer_regge_audit")
verify_m2_receipt_file = _m2_audit_mod.verify_receipt_file
verify_m2_swarm_receipt = _m2_audit_mod.verify_m2_swarm_receipt
_m5_harness_mod = _load_sibling_module("preregistered_tabletop_harness")
verify_m5_harness_receipt_file = _m5_harness_mod.verify_receipt_file
verify_m5_swarm_receipt_custody = _m5_harness_mod.verify_m5_swarm_receipt_custody

SCRIPT_PATH = Path(__file__).resolve()
CHALMERS_ROOT = SCRIPT_PATH.parents[2]
REPO_ROOT = SCRIPT_PATH.parents[4]
DEFAULT_RECEIPT_PATH = CHALMERS_ROOT / "evidence" / "unified_package_receipt.json"

ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound"})

REQUIRED_LEDGER_STATUSES = frozenset(
    {
        "REUSED",
        "LEAN4_CHECKED",
        "EXACT_PY_CHECKED",
        "BENCHMARK",
        "CANDIDATE",
        "EMPIRICAL_HYPOTHESIS",
        "OPEN_BRIDGE",
    }
)

LEAN_MODULES = (
    "experiments/chalmers/lean4/UnifiedPullbackObstruction.lean",
    "experiments/chalmers/lean4/GhzBellSeparation.lean",
    "experiments/chalmers/lean4/ReflectiveRevisionBoundary.lean",
    "experiments/chalmers/lean4/EnactedProcessCalculus.lean",
    "experiments/chalmers/lean4/Prop2DarkCopyResolution.lean",
    "experiments/chalmers/lean4/ContinuingCorrectionJunction.lean",
    "experiments/chalmers/lean4/ClosedInterferometerRegge.lean",
    "experiments/chalmers/lean4/PreregisteredTabletopSeal.lean",
    "experiments/chalmers/sources/qm_path_integral_projection/lean4/FiniteProjection.lean",
)

PRESERVED_STD_LEAN_MODULES = frozenset(
    {
        "experiments/chalmers/sources/qm_path_integral_projection/lean4/FiniteProjection.lean",
    }
)

QM_PATH_INTEGRAL_HISTORY_COMMIT = "cb6c5f298154d7af588a67f7db94a15546ff66a8"

QM_PATH_INTEGRAL_HISTORY_BLOBS = {
    "experiments/chalmers/sources/qm_path_integral_projection/code/finite_projection.py": "c98d20da6b44103d0c6bc93fafaddf9a6383f883",
    "experiments/chalmers/sources/qm_path_integral_projection/code/tests/test_finite_projection.py": "2e17b35f4328aee2782211f3919c107d2576e9f5",
    "experiments/chalmers/sources/qm_path_integral_projection/docs/sources.md": "5264c1c6d89b4828d0c00dd42033d066ad10817b",
    "experiments/chalmers/sources/qm_path_integral_projection/lean4/FiniteProjection.lean": "900e37520aee26e01be62f90a509cfe532be3ad1",
    "experiments/chalmers/sources/qm_path_integral_projection/paper.md": "ffb626c8bcc53a9961afc41605fc597fd69069cf",
    "experiments/chalmers/sources/qm_path_integral_projection/paper_change_log.md": "4455a400b6949c68a9bdb360e11e60848b9ea708",
    "experiments/chalmers/sources/qm_path_integral_projection/paper_claim_ledger.md": "1d66c25f88ee36e5469a32ec6eaef6644740a554",
}

ZERO_FLOAT_PYTHON_FILES = (
    "experiments/chalmers/code/python/unified_ghz_bell_probe.py",
    "experiments/chalmers/code/python/self_awareness_revision_audit.py",
    "experiments/chalmers/code/python/sustained_difference_calculus.py",
    "experiments/chalmers/code/python/prop2_dark_copy_audit.py",
    "experiments/chalmers/code/python/continuing_correction_audit.py",
    "experiments/chalmers/code/python/closed_interferometer_regge_audit.py",
    "experiments/chalmers/code/python/preregistered_tabletop_harness.py",
    "experiments/chalmers/code/python/check_unified_package.py",
)

CLAIM_HYGIENE_MARKDOWN_FILES = (
    "experiments/chalmers/paper.md",
    "experiments/chalmers/paper_claim_ledger.md",
    "experiments/chalmers/paper_change_log.md",
    "experiments/chalmers/README.md",
    "experiments/chalmers/reviews/README.md",
    "experiments/chalmers/code/rust/README.md",
    "experiments/chalmers/lean4/README.md",
    "experiments/chalmers/docs/unified_experiment_protocol.md",
    "experiments/chalmers/docs/ultimate_mystery_synthesis.md",
    "experiments/chalmers/docs/sustained_witnessed_difference_program.md",
    "experiments/chalmers/docs/prop2_dark_copy_resolution.md",
    "experiments/chalmers/docs/continuing_correction_and_junction.md",
    "experiments/chalmers/docs/closed_interferometer_and_multi_hinge_regge.md",
    "experiments/chalmers/docs/preregistered_tabletop_execution_guide.md",
    "experiments/chalmers/docs/monograph_completion_plan.md",
    "experiments/chalmers/packets/chalmers_stalk_adversary.yaml",
    "experiments/chalmers/packets/ultimate_mystery_four_pillar_audit.yaml",
    "experiments/chalmers/packets/enacted_process_presentation_audit.yaml",
)

LINK_CHECK_EXPLICIT_FILES = (
    "experiments/chalmers/paper.md",
    "experiments/chalmers/paper_claim_ledger.md",
    "experiments/chalmers/paper_change_log.md",
    "experiments/chalmers/README.md",
    "experiments/chalmers/lean4/README.md",
    "experiments/chalmers/reviews/README.md",
    "experiments/chalmers/code/rust/README.md",
    "experiments/chalmers/docs/sustained_witnessed_difference_program.md",
    "experiments/chalmers/docs/prop2_dark_copy_resolution.md",
    "experiments/chalmers/docs/continuing_correction_and_junction.md",
    "experiments/chalmers/docs/closed_interferometer_and_multi_hinge_regge.md",
    "experiments/chalmers/docs/preregistered_tabletop_execution_guide.md",
    "experiments/chalmers/docs/monograph_completion_plan.md",
)

TRACKED_PACKAGE_FILES = (
    "experiments/chalmers/paper.md",
    "experiments/chalmers/paper_claim_ledger.md",
    "experiments/chalmers/paper_change_log.md",
    "experiments/chalmers/README.md",
    "experiments/chalmers/reviews/README.md",
    "experiments/chalmers/code/rust/README.md",
    "experiments/chalmers/lean4/README.md",
    "experiments/chalmers/lean4/UnifiedPullbackObstruction.lean",
    "experiments/chalmers/lean4/GhzBellSeparation.lean",
    "experiments/chalmers/lean4/ReflectiveRevisionBoundary.lean",
    "experiments/chalmers/lean4/EnactedProcessCalculus.lean",
    "experiments/chalmers/lean4/Prop2DarkCopyResolution.lean",
    "experiments/chalmers/lean4/ContinuingCorrectionJunction.lean",
    "experiments/chalmers/lean4/ClosedInterferometerRegge.lean",
    "experiments/chalmers/lean4/PreregisteredTabletopSeal.lean",
    "experiments/chalmers/docs/unified_experiment_protocol.md",
    "experiments/chalmers/docs/ultimate_mystery_synthesis.md",
    "experiments/chalmers/docs/sustained_witnessed_difference_program.md",
    "experiments/chalmers/docs/prop2_dark_copy_resolution.md",
    "experiments/chalmers/docs/continuing_correction_and_junction.md",
    "experiments/chalmers/docs/closed_interferometer_and_multi_hinge_regge.md",
    "experiments/chalmers/docs/preregistered_tabletop_execution_guide.md",
    "experiments/chalmers/docs/monograph_completion_plan.md",
    "experiments/chalmers/docs/antibody_catalog.md",
    "experiments/chalmers/docs/correction_carriers.md",
    "experiments/chalmers/docs/Chalmers_condensed.md",
    "experiments/chalmers/packets/chalmers_stalk_adversary.yaml",
    "experiments/chalmers/packets/ultimate_mystery_four_pillar_audit.yaml",
    "experiments/chalmers/packets/enacted_process_presentation_audit.yaml",
    "experiments/chalmers/packets/prop2_dark_copy_escapes.yaml",
    "experiments/chalmers/packets/prop2_dark_copy_adversary.yaml",
    "experiments/chalmers/manifests/m1b_swarm_manifest.json",
    "experiments/chalmers/manifests/m2_sr_gr_holonomy_manifest.json",
    "experiments/chalmers/manifests/m3_unified_carrier_pi_manifest.json",
    "experiments/chalmers/manifests/m4_dark_copy_fork_manifest.json",
    "experiments/chalmers/manifests/m5_tabletop_harness_manifest.json",
    "experiments/chalmers/code/python/verify_paper.py",
    "experiments/chalmers/code/python/correction_carriers.py",
    "experiments/chalmers/code/python/classical_control.py",
    "experiments/chalmers/code/python/unified_ghz_bell_probe.py",
    "experiments/chalmers/code/python/self_awareness_revision_audit.py",
    "experiments/chalmers/code/python/sustained_difference_calculus.py",
    "experiments/chalmers/code/python/prop2_dark_copy_audit.py",
    "experiments/chalmers/code/python/continuing_correction_audit.py",
    "experiments/chalmers/code/python/closed_interferometer_regge_audit.py",
    "experiments/chalmers/code/python/preregistered_tabletop_harness.py",
    "experiments/chalmers/code/python/run_prop2_dark_copy_swarm.py",
    "experiments/chalmers/code/python/run_chalmers_derivation_swarm.py",
    "experiments/chalmers/code/python/promote_verified_swarm_packets.py",
    "experiments/chalmers/code/python/check_unified_package.py",
    "experiments/chalmers/evidence/unified_ghz_bell_probe_receipt.json",
    "experiments/chalmers/evidence/self_awareness_revision_audit_receipt.json",
    "experiments/chalmers/evidence/sustained_difference_calculus_receipt.json",
    "experiments/chalmers/evidence/prop2_dark_copy_audit_receipt.json",
    "experiments/chalmers/evidence/prop2_dark_copy_swarm_receipt.json",
    "experiments/chalmers/evidence/continuing_correction_audit_receipt.json",
    "experiments/chalmers/evidence/m1b_twolook_junction_swarm_receipt.json",
    "experiments/chalmers/evidence/closed_interferometer_regge_receipt.json",
    "experiments/chalmers/evidence/m2_sr_gr_holonomy_swarm_receipt.json",
    "experiments/chalmers/evidence/preregistered_tabletop_harness_receipt.json",
    "experiments/chalmers/evidence/m5_tabletop_seal_harness_swarm_receipt.json",
    "experiments/chalmers/evidence/unified_lean4_receipt.json",
    "experiments/chalmers/sources/chalmers_v1/paper_v1.md",
    "experiments/chalmers/sources/gerunds_reunion_astra/paper.md",
    "experiments/chalmers/sources/gerunds_reunion_astra/paper_claim_ledger.md",
    "experiments/chalmers/sources/gerunds_reunion_astra/tools/check_paper.py",
    *sorted(QM_PATH_INTEGRAL_HISTORY_BLOBS),
)

FORBIDDEN_CLAIM_HYGIENE_PATTERNS = (
    r"\bproves\b",
    r"\bprove\b",
    r"\bproved\b",
    r"\bproving\b",
    r"\bguarantees\b",
    r"\bmathematically\s+verifies\b",
    r"\bfundamentally\b",
    r"\btrue\s+intelligence\b",
    r"\bimpossible\b",
    r"\buniversal\b",
    r"\bflawless\b",
    r"\bperfectly\b",
    r"\bclearly\b",
    r"\bobviously\b",
    r"\bsimply\b",
    r"\bmerely\b",
    r"\bweaponized\b",
)

FORBIDDEN_TERMS_PATTERNS = (
    r"\badmission\b",
    r"\badmissions\b",
    r"\bpresupposition\b",
    r"\bpresuppositions\b",
    r"\bknown\s+condition\b",
    r"\bfirst\s+principles\b",
    r"\btranscendental\b",
)


class PackageGateError(RuntimeError):
    """Raised when any deterministic verification check fails."""


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_head(repo_root: Path) -> str:
    proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if proc.returncode != 0:
        raise PackageGateError(f"git rev-parse HEAD failed: {proc.stderr.strip()}")
    return proc.stdout.strip()


def run_checked_command(label: str, argv: list[str], cwd: Path) -> dict[str, object]:
    env = dict(os.environ)
    env["PYTHONUTF8"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"
    proc = subprocess.run(
        argv,
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if proc.returncode != 0:
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        tail = "\n".join(combined.splitlines()[-30:])
        raise PackageGateError(
            f"{label} failed with exit code {proc.returncode}:\n{tail}"
        )
    return {
        "label": label,
        "command": argv,
        "exit_code": proc.returncode,
        "stdout": proc.stdout,
        "stderr": proc.stderr,
    }


def check_zero_float_ast() -> dict[str, object]:
    forbidden_type_names = ("fl" + "oat", "complex")
    checked_files: list[str] = []
    for rel in ZERO_FLOAT_PYTHON_FILES:
        path = REPO_ROOT / rel
        if not path.exists():
            raise PackageGateError(f"Missing Python verifier for AST gate: {rel}")
        source = path.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=rel)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and (
                type(node.value).__name__ in forbidden_type_names
            ):
                raise PackageGateError(
                    f"Forbidden non-exact constant in {rel}:{getattr(node, 'lineno', '?')}: {node.value!r}"
                )
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                if node.func.id in forbidden_type_names:
                    raise PackageGateError(
                        f"Forbidden non-exact constructor call in {rel}:{getattr(node, 'lineno', '?')}"
                    )

        if rel.endswith("unified_ghz_bell_probe.py"):
            for top in tree.body:
                if isinstance(top, ast.ClassDef) and top.name == "UnifiedGhzBellProbeTests":
                    for method in top.body:
                        if (
                            isinstance(method, ast.FunctionDef)
                            and method.name == "test_zero_float_ast_gate"
                        ):
                            continue
                        for sub in ast.walk(method):
                            if isinstance(sub, ast.Name) and sub.id in forbidden_type_names:
                                raise PackageGateError(
                                    f"Forbidden non-exact identifier in {rel}:{getattr(sub, 'lineno', '?')}"
                                )
                elif isinstance(top, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    for sub in ast.walk(top):
                        if isinstance(sub, ast.Name) and sub.id in forbidden_type_names:
                            raise PackageGateError(
                                f"Forbidden non-exact identifier in {rel}:{getattr(sub, 'lineno', '?')}"
                            )
        else:
            for node in ast.walk(tree):
                if isinstance(node, ast.Name) and node.id in forbidden_type_names:
                    raise PackageGateError(
                        f"Forbidden non-exact identifier in {rel}:{getattr(node, 'lineno', '?')}"
                    )

        checked_files.append(rel)

    return {
        "files_checked": checked_files,
        "zero_non_exact_ast_nodes": True,
    }


def verify_wave2_python_receipts(
    sa_replay_tests_ran: int,
    sd_replay_tests_ran: int,
    m1b_replay_tests_ran: int,
    m2_replay_tests_ran: int,
    m5_replay_tests_ran: int,
) -> dict[str, object]:
    ghz_receipt_path = CHALMERS_ROOT / "evidence" / "unified_ghz_bell_probe_receipt.json"
    sa_receipt_path = (
        CHALMERS_ROOT / "evidence" / "self_awareness_revision_audit_receipt.json"
    )
    sd_receipt_path = (
        CHALMERS_ROOT / "evidence" / "sustained_difference_calculus_receipt.json"
    )
    if not ghz_receipt_path.exists():
        raise PackageGateError(f"Missing Wave 2A receipt: {ghz_receipt_path}")
    if not sa_receipt_path.exists():
        raise PackageGateError(f"Missing Wave 2B receipt: {sa_receipt_path}")
    if not sd_receipt_path.exists():
        raise PackageGateError(f"Missing Wave 7 receipt: {sd_receipt_path}")

    try:
        verify_ghz_receipt_file(ghz_receipt_path)
        verify_sd_receipt_file(sd_receipt_path)
    except ValueError as exc:
        raise PackageGateError(str(exc)) from exc

    sa_payload = json.loads(sa_receipt_path.read_text(encoding="utf-8"))
    if sa_payload.get("status") != "PASS":
        raise PackageGateError(
            "self_awareness_revision_audit_receipt.json status != PASS"
        )
    for legacy_key in ("tests_run", "tests_passed", "test_names"):
        if legacy_key in sa_payload:
            raise PackageGateError(
                f"Ambiguous legacy key {legacy_key!r} in self_awareness_revision_audit_receipt.json"
            )
    sa_src = REPO_ROOT / str(sa_payload.get("source_path", ""))
    if not sa_src.exists() or sha256_file(sa_src) != sa_payload.get("source_sha256"):
        raise PackageGateError(
            "SHA-256 mismatch in self_awareness_revision_audit_receipt.json"
        )
    gen_run = sa_payload.get("generation_tests_run")
    gen_passed = sa_payload.get("generation_tests_passed")
    post_chk = sa_payload.get("post_write_binding_check")
    replay_meta = sa_payload.get("full_suite_replay")
    if (
        gen_run != 8
        or gen_passed != 8
        or not isinstance(post_chk, dict)
        or post_chk.get("verified_target_after_write") is not True
        or not isinstance(replay_meta, dict)
        or replay_meta.get("executed_during_generation") is not False
        or replay_meta.get("total_test_count") != 10
        or replay_meta.get("replay_only_test_count") != 2
        or sa_replay_tests_ran != replay_meta.get("total_test_count")
    ):
        raise PackageGateError(
            "Invalid generation vs full-replay test accounting in self_awareness_revision_audit_receipt.json"
        )

    sd_payload = json.loads(sd_receipt_path.read_text(encoding="utf-8"))
    sd_gen_run = sd_payload.get("generation_tests_run")
    sd_gen_passed = sd_payload.get("generation_tests_passed")
    sd_post_chk = sd_payload.get("post_write_binding_check")
    sd_replay_meta = sd_payload.get("full_suite_replay")
    if (
        sd_gen_run != 7
        or sd_gen_passed != 7
        or not isinstance(sd_post_chk, dict)
        or sd_post_chk.get("verified_target_after_write") is not True
        or not isinstance(sd_replay_meta, dict)
        or sd_replay_meta.get("executed_during_generation") is not False
        or sd_replay_meta.get("total_test_count") != 9
        or sd_replay_meta.get("replay_only_test_count") != 2
        or sd_replay_tests_ran != sd_replay_meta.get("total_test_count")
    ):
        raise PackageGateError(
            "Invalid generation vs full-replay test accounting in sustained_difference_calculus_receipt.json"
        )

    prop2_receipt_path = CHALMERS_ROOT / "evidence" / "prop2_dark_copy_audit_receipt.json"
    if not prop2_receipt_path.exists():
        raise PackageGateError(f"Missing Wave 9 Prop. 2 audit receipt: {prop2_receipt_path}")
    prop2_payload = json.loads(prop2_receipt_path.read_text(encoding="utf-8"))
    if prop2_payload.get("status") != "PASS":
        raise PackageGateError("prop2_dark_copy_audit_receipt.json status != PASS")
    prop2_source_path = "experiments/chalmers/code/python/prop2_dark_copy_audit.py"
    prop2_src = REPO_ROOT / prop2_source_path
    if (
        prop2_payload.get("source_path") != prop2_source_path
        or sha256_file(prop2_src) != prop2_payload.get("source_sha256")
    ):
        raise PackageGateError(
            "SHA-256 mismatch in prop2_dark_copy_audit_receipt.json"
        )
    if prop2_payload.get("tests_passed") != 9 or prop2_payload.get("tests_run") != 9:
        raise PackageGateError(
            "Unexpected test count in prop2_dark_copy_audit_receipt.json"
        )

    m1b_receipt_path = (
        CHALMERS_ROOT / "evidence" / "continuing_correction_audit_receipt.json"
    )
    m1b_swarm_receipt_path = (
        CHALMERS_ROOT / "evidence" / "m1b_twolook_junction_swarm_receipt.json"
    )
    m2_receipt_path = (
        CHALMERS_ROOT / "evidence" / "closed_interferometer_regge_receipt.json"
    )
    m2_swarm_receipt_path = (
        CHALMERS_ROOT / "evidence" / "m2_sr_gr_holonomy_swarm_receipt.json"
    )
    m5_receipt_path = (
        CHALMERS_ROOT / "evidence" / "preregistered_tabletop_harness_receipt.json"
    )
    m5_swarm_receipt_path = (
        CHALMERS_ROOT / "evidence" / "m5_tabletop_seal_harness_swarm_receipt.json"
    )
    for label_name, rpath in (
        ("Wave 10 M1b audit receipt", m1b_receipt_path),
        ("Wave 10 M1b swarm receipt", m1b_swarm_receipt_path),
        ("Wave 10 M2 audit receipt", m2_receipt_path),
        ("Wave 10 M2 swarm receipt", m2_swarm_receipt_path),
        ("Wave 10 M5 audit receipt", m5_receipt_path),
        ("Wave 10 M5 swarm receipt", m5_swarm_receipt_path),
    ):
        if not rpath.exists():
            raise PackageGateError(f"Missing {label_name}: {rpath}")
        if b"\r" in rpath.read_bytes():
            raise PackageGateError(f"CR/CRLF byte detected in {rpath}")

    try:
        m1b_payload = verify_m1b_receipt_file(m1b_receipt_path)
        m1b_swarm_meta = verify_m1b_swarm_receipt_offline(
            m1b_swarm_receipt_path, REPO_ROOT
        )
        verify_m2_receipt_file(m2_receipt_path)
        m2_swarm_info = verify_m2_swarm_receipt(m2_swarm_receipt_path)
        verify_m5_harness_receipt_file(m5_receipt_path)
        m5_swarm_info = verify_m5_swarm_receipt_custody()
    except ValueError as exc:
        raise PackageGateError(str(exc)) from exc

    m1b_gen_run = m1b_payload.get("generation_tests_run")
    m1b_gen_passed = m1b_payload.get("generation_tests_passed")
    m1b_post_chk = m1b_payload.get("post_write_binding_check")
    m1b_replay_meta = m1b_payload.get("full_suite_replay")
    if (
        m1b_gen_run != 8
        or m1b_gen_passed != 8
        or not isinstance(m1b_post_chk, dict)
        or m1b_post_chk.get("verified_target_after_write") is not True
        or not isinstance(m1b_replay_meta, dict)
        or m1b_replay_meta.get("executed_during_generation") is not False
        or m1b_replay_meta.get("total_test_count") != 10
        or m1b_replay_meta.get("replay_only_test_count") != 2
        or m1b_replay_tests_ran != m1b_replay_meta.get("total_test_count")
    ):
        raise PackageGateError(
            "Invalid generation vs full-replay test accounting in continuing_correction_audit_receipt.json"
        )

    m2_payload = json.loads(m2_receipt_path.read_text(encoding="utf-8"))
    m2_gen_run = m2_payload.get("generation_tests_run")
    m2_gen_passed = m2_payload.get("generation_tests_passed")
    m2_post_chk = m2_payload.get("post_write_binding_check")
    m2_replay_meta = m2_payload.get("full_suite_replay")
    if (
        m2_gen_run != 5
        or m2_gen_passed != 5
        or not isinstance(m2_post_chk, dict)
        or m2_post_chk.get("verified_target_after_write") is not True
        or not isinstance(m2_replay_meta, dict)
        or m2_replay_meta.get("executed_during_generation") is not False
        or m2_replay_meta.get("total_test_count") != 7
        or m2_replay_meta.get("replay_only_test_count") != 2
        or m2_replay_tests_ran != m2_replay_meta.get("total_test_count")
    ):
        raise PackageGateError(
            "Invalid generation vs full-replay test accounting in closed_interferometer_regge_receipt.json"
        )

    m5_payload = json.loads(m5_receipt_path.read_text(encoding="utf-8"))
    m5_gen_run = m5_payload.get("generation_tests_run")
    m5_gen_passed = m5_payload.get("generation_tests_passed")
    m5_post_chk = m5_payload.get("post_write_binding_check")
    m5_replay_meta = m5_payload.get("full_suite_replay")
    if (
        m5_gen_run != 17
        or m5_gen_passed != 17
        or m5_payload.get("live_human_trials_claimed") != 0
        or m5_payload.get("live_hardware_trials_claimed") != 0
        or not isinstance(m5_post_chk, dict)
        or m5_post_chk.get("verified_target_after_write") is not True
        or not isinstance(m5_replay_meta, dict)
        or m5_replay_meta.get("executed_during_generation") is not False
        or m5_replay_meta.get("total_test_count") != 19
        or m5_replay_meta.get("replay_only_test_count") != 2
        or m5_replay_tests_ran != m5_replay_meta.get("total_test_count")
    ):
        raise PackageGateError(
            "Invalid generation vs full-replay test accounting in preregistered_tabletop_harness_receipt.json"
        )

    return {
        "ghz_receipt_sha256": sha256_file(ghz_receipt_path),
        "self_awareness_receipt_sha256": sha256_file(sa_receipt_path),
        "self_awareness_generation_tests_passed": int(gen_passed),
        "self_awareness_post_write_binding_verified": True,
        "self_awareness_full_replay_tests_passed": int(sa_replay_tests_ran),
        "sustained_difference_receipt_sha256": sha256_file(sd_receipt_path),
        "sustained_difference_generation_tests_passed": int(sd_gen_passed),
        "sustained_difference_post_write_binding_verified": True,
        "sustained_difference_full_replay_tests_passed": int(sd_replay_tests_ran),
        "prop2_audit_receipt_sha256": sha256_file(prop2_receipt_path),
        "prop2_audit_tests_passed": int(prop2_payload["tests_passed"]),
        "continuing_correction_receipt_sha256": sha256_file(m1b_receipt_path),
        "continuing_correction_generation_tests_passed": int(m1b_gen_passed),
        "continuing_correction_post_write_binding_verified": True,
        "continuing_correction_full_replay_tests_passed": int(m1b_replay_tests_ran),
        "m1b_swarm_receipt_sha256": str(m1b_swarm_meta["receipt_sha256"]),
        "m1b_swarm_verified_packets": int(m1b_swarm_meta["verified_count"]),
        "closed_interferometer_regge_receipt_sha256": sha256_file(m2_receipt_path),
        "closed_interferometer_regge_generation_tests_passed": int(m2_gen_passed),
        "closed_interferometer_regge_post_write_binding_verified": True,
        "closed_interferometer_regge_full_replay_tests_passed": int(m2_replay_tests_ran),
        "m2_swarm_receipt_sha256": str(m2_swarm_info["receipt_sha256"]),
        "m2_swarm_verified_packets": int(m2_swarm_info["verified_packets"]),
        "m5_harness_receipt_sha256": sha256_file(m5_receipt_path),
        "m5_harness_generation_tests_passed": int(m5_gen_passed),
        "m5_harness_post_write_binding_verified": True,
        "m5_harness_full_replay_tests_passed": int(m5_replay_tests_ran),
        "m5_swarm_receipt_sha256": sha256_file(m5_swarm_receipt_path),
        "m5_swarm_verified_packets": int(m5_swarm_info["verified_packets"]),
    }


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        out.append(ch)
        i += 1
    if block_depth != 0:
        raise PackageGateError("Unclosed block comment in Lean module")
    return "".join(out)


def check_standalone_lean_modules(
    write_lean_receipt: bool = False,
) -> dict[str, object]:
    ver_run = run_checked_command("lean --version", ["lean", "--version"], REPO_ROOT)
    lean_version_line = str(ver_run["stdout"]).strip()
    # Compare compiler identity across host triples. The historical receipt keeps
    # the platform on which its theorem census ran.
    lean_receipt_path = CHALMERS_ROOT / "evidence" / "unified_lean4_receipt.json"
    banner = re.compile(
        r"Lean \(version 4\.33\.0, [^,\s]+, commit ([0-9a-f]{40}), Release\)"
    )
    actual = banner.fullmatch(lean_version_line)
    if actual is None:
        raise PackageGateError(
            f"Expected Lean 4.33.0 release compiler, got {lean_version_line!r}"
        )

    modules_by_path: dict[str, dict[str, object]] = {}
    lean_receipt: dict[str, object] = {}
    if not write_lean_receipt:
        if not lean_receipt_path.is_file():
            raise PackageGateError(f"Missing Wave 2C Lean receipt: {lean_receipt_path}")
        lean_receipt = json.loads(lean_receipt_path.read_text(encoding="utf-8"))
        recorded_banner = lean_receipt.get("lean_version", "")
        recorded = (
            banner.fullmatch(recorded_banner)
            if isinstance(recorded_banner, str)
            else None
        )
        if recorded is None or actual.group(1) != recorded.group(1):
            raise PackageGateError(
                f"Lean compiler mismatch: got {lean_version_line!r}, recorded {recorded_banner!r}"
            )
        entries = lean_receipt.get("modules", [])
        modules_by_path = {entry["source_path"]: entry for entry in entries}
        if len(entries) != len(LEAN_MODULES) or set(modules_by_path) != set(
            LEAN_MODULES
        ):
            raise PackageGateError(
                "Lean receipt must cover exactly the standalone module paths"
            )

    module_summaries: list[dict[str, object]] = []
    receipt_module_entries: list[dict[str, object]] = []
    total_theorems = 0
    axiom_free_count = 0
    propext_only_count = 0
    propext_quot_count = 0

    for rel in LEAN_MODULES:
        path = REPO_ROOT / rel
        if not path.exists():
            raise PackageGateError(f"Missing standalone Lean module: {rel}")
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments(raw)

        imports = re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)", cleaned, flags=re.M)
        expected_imports = ["Std"] if rel in PRESERVED_STD_LEAN_MODULES else ["Init"]
        if imports != expected_imports:
            raise PackageGateError(
                f"{rel} must use 'import {expected_imports[0]}' only, found imports: {imports}"
            )

        for bad_tok in (r"\bsorry\b", r"\bsorryAx\b", r"\badmit\b", r"^\s*axiom\b"):
            if re.search(bad_tok, cleaned, flags=re.M):
                raise PackageGateError(
                    f"Forbidden token matching {bad_tok} found in {rel}"
                )

        ns_matches = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.]+)", cleaned, flags=re.M)
        if not ns_matches:
            raise PackageGateError(f"No namespace declaration found in {rel}")
        primary_ns = ns_matches[0]

        declared_theorems: list[str] = []
        active_ns: list[str] = []
        for line in cleaned.splitlines():
            ns_open = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*$", line)
            if ns_open:
                active_ns.append(ns_open.group(1))
                continue
            ns_end = re.match(r"^\s*end\s+([A-Za-z0-9_.]+)\s*$", line)
            if ns_end and active_ns:
                ended = ns_end.group(1)
                if active_ns[-1] == ended:
                    active_ns.pop()
                continue
            thm_match = re.match(
                r"^\s*(?:protected\s+)?theorem\s+([A-Za-z0-9_']+)\b", line
            )
            if thm_match:
                prefix = ".".join(active_ns)
                full_name = (
                    f"{prefix}.{thm_match.group(1)}" if prefix else thm_match.group(1)
                )
                declared_theorems.append(full_name)

        if not declared_theorems:
            raise PackageGateError(f"Zero theorems found in {rel}")

        run = run_checked_command(f"lean {rel}", ["lean", rel], REPO_ROOT)
        if str(run["stderr"]).strip():
            raise PackageGateError(
                f"Non-empty stderr from lean {rel}: {run['stderr']}"
            )

        printed_axioms: dict[str, list[str]] = {}
        stdout_lines: list[str] = []
        for out_line in str(run["stdout"]).splitlines():
            line_s = out_line.strip()
            if not line_s:
                continue
            if out_line.startswith("'") or not stdout_lines:
                stdout_lines.append(line_s)
            else:
                stdout_lines[-1] = f"{stdout_lines[-1]} {line_s}"
        for line_s in stdout_lines:
            m_none = re.fullmatch(
                r"'([^']+)' does not depend on any axioms", line_s
            )
            if m_none:
                printed_axioms[m_none.group(1)] = []
                continue
            m_some = re.fullmatch(
                r"'([^']+)' depends on axioms: \[([^\]]+)\]", line_s
            )
            if m_some:
                axs = [a.strip() for a in m_some.group(2).split(",") if a.strip()]
                printed_axioms[m_some.group(1)] = axs
                continue
            raise PackageGateError(
                f"Unexpected stdout line from lean {rel}: {line_s}"
            )

        if set(printed_axioms) != set(declared_theorems):
            raise PackageGateError(
                f"Printed axiom names differ from declared theorems in {rel}"
            )
        if not write_lean_receipt:
            census = modules_by_path[rel]["axiom_census"]
            expected_axioms = {
                row["theorem"]: sorted(row["axioms"]) for row in census
            }
            actual_axioms = {
                name: sorted(axioms) for name, axioms in printed_axioms.items()
            }
            if len(census) != len(expected_axioms) or expected_axioms != actual_axioms:
                raise PackageGateError(
                    f"Per-theorem axioms differ from the Lean receipt for {rel}"
                )

        for thm_name, axs in printed_axioms.items():
            disallowed = [a for a in axs if a not in ALLOWED_LEAN_AXIOMS]
            if disallowed:
                raise PackageGateError(
                    f"Disallowed axioms on {thm_name} in {rel}: {disallowed}"
                )
            ax_set = set(axs)
            if not ax_set:
                axiom_free_count += 1
            elif ax_set == {"propext"}:
                propext_only_count += 1
            elif ax_set == {"propext", "Quot.sound"}:
                propext_quot_count += 1
            else:
                propext_quot_count += 1

        total_theorems += len(declared_theorems)
        file_sha = sha256_file(path)
        module_summaries.append(
            {
                "path": rel,
                "namespace": primary_ns,
                "sha256": file_sha,
                "theorem_count": len(declared_theorems),
            }
        )
        receipt_module_entries.append(
            {
                "module": path.stem,
                "source_path": rel,
                "sha256": file_sha,
                "command": f"lean {rel}",
                "exit_code": 0,
                "imports": imports,
                "theorem_count": len(declared_theorems),
                "theorems": declared_theorems,
                "missing_axiom_prints": [],
                "disallowed_axioms": [],
                "axiom_census": [
                    {"theorem": t, "axioms": printed_axioms[t]}
                    for t in declared_theorems
                ],
                "print_axioms_stdout": stdout_lines,
            }
        )

    readme_rel = "experiments/chalmers/lean4/README.md"
    readme_sha = sha256_file(REPO_ROOT / readme_rel)
    if write_lean_receipt:
        lean_receipt_payload = {
            "AuthorityEffect": "None",
            "schema": "chalmers_unified_lean4_receipt_v1",
            "status": "PASS",
            "generated_at_utc": datetime.now(timezone.utc).strftime(
                "%Y-%m-%dT%H:%M:%SZ"
            ),
            "lean_version": lean_version_line,
            "build_mode": "standalone_direct_lean_import_init_only",
            "allowed_axioms": ["propext", "Quot.sound"],
            "readme_path": readme_rel,
            "readme_sha256": readme_sha,
            "totals": {
                "module_count": len(module_summaries),
                "theorem_count": total_theorems,
                "axiom_free_theorem_count": axiom_free_count,
                "propext_only_theorem_count": propext_only_count,
                "propext_and_quot_sound_theorem_count": propext_quot_count,
                "disallowed_axiom_theorem_count": 0,
                "all_exit_zero": True,
            },
            "modules": receipt_module_entries,
        }
        lean_receipt_path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(
            mode="w",
            encoding="utf-8",
            newline="\n",
            dir=lean_receipt_path.parent,
            prefix=f".{lean_receipt_path.name}.",
            suffix=".tmp",
            delete=False,
        ) as tmp_f:
            tmp_f.write(json.dumps(lean_receipt_payload, indent=2) + "\n")
            tmp_lean_path = Path(tmp_f.name)
        try:
            tmp_lean_path.replace(lean_receipt_path)
        finally:
            tmp_lean_path.unlink(missing_ok=True)
        lean_receipt = json.loads(lean_receipt_path.read_text(encoding="utf-8"))

    if lean_receipt.get("status") != "PASS":
        raise PackageGateError("unified_lean4_receipt.json status != PASS")
    if lean_receipt.get("readme_sha256") != readme_sha:
        raise PackageGateError(
            "lean4/README.md SHA-256 mismatch vs unified_lean4_receipt.json"
        )
    if int(lean_receipt.get("totals", {}).get("theorem_count", -1)) != total_theorems:
        raise PackageGateError("Theorem count mismatch vs unified_lean4_receipt.json")
    for mod_entry in lean_receipt.get("modules", []):
        mod_src = REPO_ROOT / str(mod_entry["source_path"])
        if sha256_file(mod_src) != mod_entry["sha256"]:
            raise PackageGateError(
                f"SHA-256 mismatch vs unified_lean4_receipt.json for {mod_entry['source_path']}"
            )

    return {
        "lean_version": {"version": "4.33.0", "commit": actual.group(1)},
        "module_count": len(module_summaries),
        "theorem_count": total_theorems,
        "axiom_free_theorem_count": axiom_free_count,
        "propext_only_theorem_count": propext_only_count,
        "propext_and_quot_sound_theorem_count": propext_quot_count,
        "disallowed_axiom_count": 0,
        "modules": module_summaries,
    }


def parse_and_validate_claim_ledger() -> tuple[list[dict[str, str]], dict[str, object]]:
    ledger_path = CHALMERS_ROOT / "paper_claim_ledger.md"
    if not ledger_path.exists():
        raise PackageGateError("Missing experiments/chalmers/paper_claim_ledger.md")
    lines = ledger_path.read_text(encoding="utf-8").splitlines()

    claims: list[dict[str, str]] = []
    seen_ids: set[str] = set()
    status_counts: dict[str, int] = {st: 0 for st in sorted(REQUIRED_LEDGER_STATUSES)}

    row_prefix_re = re.compile(r"^\|\s*(?:CH|GR|PI|QP|SD|UM)-")
    id_cell_re = re.compile(r"^((?:CH|GR|PI|QP|SD|UM)-[A-Z0-9-]+)\s+<a id=\"([^\"]+)\"></a>$")

    for line_no, line in enumerate(lines, 1):
        if not row_prefix_re.match(line):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split(" | ")]
        if len(cells) != 5 or any(not cell for cell in cells):
            raise PackageGateError(
                f"Malformed 5-column claim row at paper_claim_ledger.md:{line_no}: {line[:80]}"
            )
        id_cell, statement, status, evidence, defeater = cells
        m = id_cell_re.fullmatch(id_cell)
        if not m:
            raise PackageGateError(
                f"Invalid ID/anchor cell at paper_claim_ledger.md:{line_no}: {id_cell}"
            )
        claim_id, anchor_id = m.group(1), m.group(2)
        if anchor_id != claim_id.lower():
            raise PackageGateError(
                f"Anchor {anchor_id!r} != lowercase ID {claim_id.lower()!r} at line {line_no}"
            )
        if claim_id in seen_ids:
            raise PackageGateError(f"Duplicate claim ID in ledger: {claim_id}")
        if status not in REQUIRED_LEDGER_STATUSES:
            raise PackageGateError(
                f"Unknown status {status!r} on {claim_id} at line {line_no}"
            )
        if "*task:*" in statement:
            has_class = ("*class:*" in statement) or ("*classes:*" in statement)
            has_cost = ("*cost:*" in statement) or ("*score:*" in statement)
            if not (has_class and has_cost):
                raise PackageGateError(
                    f"Lower-bound row {claim_id} missing *class:* or *cost:*/score:* triple"
                )

        seen_ids.add(claim_id)
        status_counts[status] += 1
        claims.append(
            {
                "id": claim_id,
                "anchor": anchor_id,
                "claim": statement,
                "status": status,
                "evidence": evidence,
                "defeater": defeater,
            }
        )

    if not claims:
        raise PackageGateError("Zero claim rows found in paper_claim_ledger.md")

    missing_statuses = [
        st for st, cnt in status_counts.items() if cnt == 0
    ]
    if missing_statuses:
        raise PackageGateError(
            f"paper_claim_ledger.md missing required status categories: {missing_statuses}"
        )

    for prefix in ("CH-", "GR-", "PI-", "QP-", "SD-", "UM-"):
        if not any(c["id"].startswith(prefix) for c in claims):
            raise PackageGateError(
                f"paper_claim_ledger.md missing claim family {prefix}*"
            )

    return claims, {
        "claim_count": len(claims),
        "status_counts": status_counts,
    }


def gfm_heading_slug(heading_text: str) -> str:
    text = re.sub(r"<[^>]+>", "", heading_text)
    text = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", text)
    text = text.replace("`", "").replace("*", "").replace("_", "")
    text = text.strip().lower()
    cleaned_chars: list[str] = []
    for ch in text:
        if ch.isalnum() or ch in (" ", "-"):
            cleaned_chars.append(ch)
    return "".join(cleaned_chars).replace(" ", "-")


def collect_markdown_anchors(md_path: Path, check_unique_html_ids: bool) -> set[str]:
    text = md_path.read_text(encoding="utf-8")
    anchors: set[str] = set()
    seen_html_ids: set[str] = set()

    for m in re.finditer(r'<a\s+id="([^"]+)"\s*>\s*</a>', text):
        aid = m.group(1)
        if check_unique_html_ids and aid in seen_html_ids:
            rel = md_path.relative_to(REPO_ROOT).as_posix()
            raise PackageGateError(f"Duplicate <a id={aid!r}> anchor in {rel}")
        seen_html_ids.add(aid)
        anchors.add(aid)

    in_fence = False
    slug_counts: dict[str, int] = {}
    for line in text.splitlines():
        stripped = line.lstrip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            in_fence = not in_fence
            continue
        if in_fence:
            continue
        hm = re.match(r"^#{1,6}\s+(.+?)\s*$", line)
        if hm:
            base = gfm_heading_slug(hm.group(1))
            if not base:
                continue
            count = slug_counts.get(base, 0)
            slug_counts[base] = count + 1
            anchors.add(base if count == 0 else f"{base}-{count}")

    return anchors


def strip_fenced_code_blocks(md_text: str) -> str:
    out: list[str] = []
    in_fence = False
    for line in md_text.splitlines():
        stripped = line.lstrip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            in_fence = not in_fence
            out.append("")
            continue
        out.append("" if in_fence else line)
    return "\n".join(out)


def validate_markdown_links_and_anchors(
    pending_receipt_path: Path | None = None,
) -> dict[str, object]:
    docs_md_rels = sorted(
        p.relative_to(REPO_ROOT).as_posix()
        for p in (CHALMERS_ROOT / "docs").glob("*.md")
    )
    all_md_rels: list[str] = []
    for rel in (*LINK_CHECK_EXPLICIT_FILES, *docs_md_rels):
        if rel not in all_md_rels:
            all_md_rels.append(rel)

    anchor_cache: dict[Path, set[str]] = {}
    total_relative_links = 0

    link_re = re.compile(r"(?<!!)\[[^\]]+\]\(([^)]+)\)")

    for rel in all_md_rels:
        md_path = (REPO_ROOT / rel).resolve()
        if not md_path.exists():
            raise PackageGateError(f"Missing Markdown file for link validation: {rel}")
        anchor_cache[md_path] = collect_markdown_anchors(
            md_path, check_unique_html_ids=True
        )

        un_fenced = strip_fenced_code_blocks(md_path.read_text(encoding="utf-8"))
        for line_no, line in enumerate(un_fenced.splitlines(), 1):
            line_no_inline_code = re.sub(r"`[^`]*`", "CODE", line)
            for match in link_re.finditer(line_no_inline_code):
                raw_target = match.group(1).strip()
                if not raw_target or raw_target.startswith(
                    ("http://", "https://", "mailto:")
                ):
                    continue
                total_relative_links += 1
                path_part, has_hash, fragment = raw_target.partition("#")
                target_path = (
                    (md_path.parent / path_part).resolve()
                    if path_part
                    else md_path
                )
                if not target_path.exists() and target_path != pending_receipt_path:
                    raise PackageGateError(
                        f"Broken relative link in {rel}:{line_no} -> {raw_target}"
                    )
                if has_hash and fragment:
                    if target_path.suffix.lower() != ".md":
                        raise PackageGateError(
                            f"Unexpected anchor on non-Markdown target in {rel}:{line_no} -> {raw_target}"
                        )
                    if target_path not in anchor_cache:
                        anchor_cache[target_path] = collect_markdown_anchors(
                            target_path, check_unique_html_ids=False
                        )
                    if fragment not in anchor_cache[target_path]:
                        raise PackageGateError(
                            f"Missing target anchor #{fragment} in {rel}:{line_no} -> {raw_target}"
                        )

    return {
        "markdown_files_checked": all_md_rels,
        "relative_links_verified": total_relative_links,
    }


def scan_claim_hygiene_and_terms() -> dict[str, object]:
    for rel in CLAIM_HYGIENE_MARKDOWN_FILES:
        path = REPO_ROOT / rel
        if not path.exists():
            raise PackageGateError(f"Missing file for hygiene scan: {rel}")
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()

        for pat in FORBIDDEN_CLAIM_HYGIENE_PATTERNS:
            for m in re.finditer(pat, text, flags=re.IGNORECASE):
                line_idx = text[: m.start()].count("\n")
                snippet = lines[line_idx].strip() if line_idx < len(lines) else ""
                raise PackageGateError(
                    f"Claim Hygiene violation in {rel}:{line_idx + 1} ({m.group(0)!r}): {snippet}"
                )

        for pat in FORBIDDEN_TERMS_PATTERNS:
            for m in re.finditer(pat, text, flags=re.IGNORECASE):
                line_idx = text[: m.start()].count("\n")
                snippet = lines[line_idx].strip() if line_idx < len(lines) else ""
                raise PackageGateError(
                    f"Terms lexicon violation in {rel}:{line_idx + 1} ({m.group(0)!r}): {snippet}"
                )

    return {
        "files_scanned": list(CLAIM_HYGIENE_MARKDOWN_FILES),
        "claim_hygiene_pattern_count": len(FORBIDDEN_CLAIM_HYGIENE_PATTERNS),
        "terms_pattern_count": len(FORBIDDEN_TERMS_PATTERNS),
        "forbidden_claim_hygiene_hits": 0,
        "forbidden_terms_lexicon_hits": 0,
    }


def run_all_python_suites(verify_history: bool) -> dict[str, object]:
    py = sys.executable
    commands: list[tuple[str, list[str]]] = [
        (
            "verify_paper.py",
            [py, "experiments/chalmers/code/python/verify_paper.py", "-v"],
        ),
        (
            "correction_carriers.py",
            [py, "experiments/chalmers/code/python/correction_carriers.py"],
        ),
        (
            "classical_control.py",
            [py, "experiments/chalmers/code/python/classical_control.py"],
        ),
        (
            "reunion_replay.py",
            [
                py,
                "experiments/chalmers/sources/gerunds_reunion_astra/code/python/replay.py",
            ],
        ),
        (
            "reunion_unittest_suite",
            [
                py,
                "-m",
                "unittest",
                "discover",
                "-s",
                "experiments/chalmers/sources/gerunds_reunion_astra/code/python",
                "-p",
                "test_*.py",
                "-v",
            ],
        ),
    ]

    check_paper_cmd = [
        py,
        "experiments/chalmers/sources/gerunds_reunion_astra/tools/check_paper.py",
    ]
    if verify_history:
        check_paper_cmd.append("--verify-history")
    commands.append(("reunion_check_paper.py", check_paper_cmd))

    commands.extend(
        [
            (
                "qm_path_integral_projection_tests",
                [
                    py,
                    "-m",
                    "unittest",
                    "discover",
                    "-s",
                    "experiments/chalmers/sources/qm_path_integral_projection/code/tests",
                    "-v",
                ],
            ),
            (
                "unified_ghz_bell_probe.py",
                [
                    py,
                    "experiments/chalmers/code/python/unified_ghz_bell_probe.py",
                    "-v",
                ],
            ),
            (
                "self_awareness_revision_audit.py",
                [
                    py,
                    "experiments/chalmers/code/python/self_awareness_revision_audit.py",
                    "-v",
                ],
            ),
            (
                "sustained_difference_calculus.py",
                [
                    py,
                    "experiments/chalmers/code/python/sustained_difference_calculus.py",
                    "-v",
                ],
            ),
            (
                "prop2_dark_copy_audit.py",
                [
                    py,
                    "experiments/chalmers/code/python/prop2_dark_copy_audit.py",
                    "-v",
                ],
            ),
            (
                "continuing_correction_audit.py",
                [
                    py,
                    "experiments/chalmers/code/python/continuing_correction_audit.py",
                    "-v",
                ],
            ),
            (
                "closed_interferometer_regge_audit.py",
                [
                    py,
                    "experiments/chalmers/code/python/closed_interferometer_regge_audit.py",
                    "-v",
                ],
            ),
            (
                "preregistered_tabletop_harness.py",
                [
                    py,
                    "experiments/chalmers/code/python/preregistered_tabletop_harness.py",
                    "-v",
                ],
            ),
            (
                "run_prop2_dark_copy_swarm_verify",
                [
                    py,
                    "experiments/chalmers/code/python/run_prop2_dark_copy_swarm.py",
                    "--verify-receipt",
                ],
            ),
        ]
    )

    if verify_history:
        for rel, expected_blob in sorted(QM_PATH_INTEGRAL_HISTORY_BLOBS.items()):
            blob_res = run_checked_command(
                f"git-hash-object {rel}", ["git", "hash-object", rel], REPO_ROOT
            )
            actual_blob = str(blob_res["stdout"]).strip()
            if actual_blob != expected_blob:
                raise PackageGateError(
                    f"Historical cb6c5f298 blob mismatch for {rel}: got {actual_blob}, expected {expected_blob}"
                )

    executed: list[dict[str, object]] = []
    reunion_claim_rows_verified = 0
    self_awareness_replay_tests_ran = 0
    sustained_difference_replay_tests_ran = 0
    continuing_correction_replay_tests_ran = 0
    closed_interferometer_replay_tests_ran = 0
    m5_harness_replay_tests_ran = 0
    for label, argv in commands:
        res = run_checked_command(label, argv, REPO_ROOT)
        if label == "reunion_check_paper.py":
            m = re.search(r"Verified\s+(\d+)\s+claim rows", str(res["stdout"]))
            if m:
                reunion_claim_rows_verified = int(m.group(1))
        if label == "qm_path_integral_projection_tests":
            combined_out = f"{res['stdout']}\n{res['stderr']}"
            m_ran = re.search(r"Ran\s+(\d+)\s+tests\b", combined_out)
            if not m_ran or int(m_ran.group(1)) != 8 or "skipped" in combined_out.lower():
                raise PackageGateError(
                    f"Expected 8 non-skipped tests in qm_path_integral_projection tests, got:\n{combined_out[-300:]}"
                )
        if label == "self_awareness_revision_audit.py":
            combined_out = f"{res['stdout']}\n{res['stderr']}"
            m_ran = re.search(r"Ran\s+(\d+)\s+tests\b", combined_out)
            if not m_ran or int(m_ran.group(1)) != 10 or "skipped" in combined_out.lower():
                raise PackageGateError(
                    f"Expected 10 non-skipped tests in self_awareness_revision_audit.py replay, got:\n{combined_out[-300:]}"
                )
            self_awareness_replay_tests_ran = int(m_ran.group(1))
        if label == "sustained_difference_calculus.py":
            combined_out = f"{res['stdout']}\n{res['stderr']}"
            m_ran = re.search(r"Ran\s+(\d+)\s+tests\b", combined_out)
            if not m_ran or int(m_ran.group(1)) != 9 or "skipped" in combined_out.lower():
                raise PackageGateError(
                    f"Expected 9 non-skipped tests in sustained_difference_calculus.py replay, got:\n{combined_out[-300:]}"
                )
            sustained_difference_replay_tests_ran = int(m_ran.group(1))
        if label == "prop2_dark_copy_audit.py":
            combined_out = f"{res['stdout']}\n{res['stderr']}"
            m_ran = re.search(r"Ran\s+(\d+)\s+tests\b", combined_out)
            if not m_ran or int(m_ran.group(1)) != 9 or "skipped" in combined_out.lower():
                raise PackageGateError(
                    f"Expected 9 non-skipped tests in prop2_dark_copy_audit.py replay, got:\n{combined_out[-300:]}"
                )
        if label == "continuing_correction_audit.py":
            combined_out = f"{res['stdout']}\n{res['stderr']}"
            m_ran = re.search(r"Ran\s+(\d+)\s+tests\b", combined_out)
            if not m_ran or int(m_ran.group(1)) != 10 or "skipped" in combined_out.lower():
                raise PackageGateError(
                    f"Expected 10 non-skipped tests in continuing_correction_audit.py replay, got:\n{combined_out[-300:]}"
                )
            continuing_correction_replay_tests_ran = int(m_ran.group(1))
        if label == "closed_interferometer_regge_audit.py":
            combined_out = f"{res['stdout']}\n{res['stderr']}"
            m_ran = re.search(r"Ran\s+(\d+)\s+tests\b", combined_out)
            if not m_ran or int(m_ran.group(1)) != 7 or "skipped" in combined_out.lower():
                raise PackageGateError(
                    f"Expected 7 non-skipped tests in closed_interferometer_regge_audit.py replay, got:\n{combined_out[-300:]}"
                )
            closed_interferometer_replay_tests_ran = int(m_ran.group(1))
        if label == "preregistered_tabletop_harness.py":
            combined_out = f"{res['stdout']}\n{res['stderr']}"
            m_ran = re.search(r"Ran\s+(\d+)\s+tests\b", combined_out)
            if not m_ran or int(m_ran.group(1)) != 19 or "skipped" in combined_out.lower():
                raise PackageGateError(
                    f"Expected 19 non-skipped tests in preregistered_tabletop_harness.py replay, got:\n{combined_out[-300:]}"
                )
            m5_harness_replay_tests_ran = int(m_ran.group(1))
        executed.append(
            {
                "label": label,
                "command": " ".join(
                    ["py -3.12" if i == 0 else part for i, part in enumerate(argv)]
                ),
                "exit_code": 0,
            }
        )

    return {
        "suites_executed": len(executed),
        "verify_history_enabled": verify_history,
        "reunion_archive_claim_rows_verified": reunion_claim_rows_verified,
        "self_awareness_replay_tests_ran": self_awareness_replay_tests_ran,
        "sustained_difference_replay_tests_ran": sustained_difference_replay_tests_ran,
        "continuing_correction_replay_tests_ran": continuing_correction_replay_tests_ran,
        "closed_interferometer_replay_tests_ran": closed_interferometer_replay_tests_ran,
        "m5_harness_replay_tests_ran": m5_harness_replay_tests_ran,
        "suites": executed,
    }


def compute_tracked_sha256() -> dict[str, str]:
    digests: dict[str, str] = {}
    for rel in TRACKED_PACKAGE_FILES:
        path = REPO_ROOT / rel
        if not path.exists():
            raise PackageGateError(f"Tracked package file missing: {rel}")
        digests[rel] = sha256_file(path)
    return digests


def build_deterministic_summary(
    python_suites: dict[str, object],
    ast_gate: dict[str, object],
    wave2_receipts: dict[str, object],
    lean_gate: dict[str, object],
    ledger_summary: dict[str, object],
    link_summary: dict[str, object],
    hygiene_summary: dict[str, object],
) -> dict[str, object]:
    # Normalize suite summary independent of --verify-history flag toggle on check_paper.py
    return {
        "python_suites_count": python_suites["suites_executed"],
        "reunion_archive_claim_rows_verified": python_suites[
            "reunion_archive_claim_rows_verified"
        ],
        "zero_float_ast": ast_gate,
        "wave2_receipt_bindings": wave2_receipts,
        "standalone_lean4": lean_gate,
        "unified_claim_ledger": ledger_summary,
        "markdown_links_and_anchors": link_summary,
        "claim_hygiene_and_terms_gate": hygiene_summary,
    }


def format_receipt_display_path(receipt_path: Path) -> str:
    try:
        return receipt_path.resolve().relative_to(REPO_ROOT).as_posix()
    except ValueError:
        return "<custom_path>"


def has_raw_host_path(cmd: str) -> bool:
    if str(REPO_ROOT) in cmd or REPO_ROOT.as_posix() in cmd:
        return True
    if re.search(r"[A-Za-z]:[\\/]", cmd):
        return True
    return any(tok in cmd for tok in ("/tmp/", "/var/", "/Users/", "/home/"))


def verify_package_receipt_file(
    receipt_path: Path,
    tracked_sha256: dict[str, str],
    det_summary: dict[str, object],
) -> None:
    if not receipt_path.is_file():
        raise PackageGateError(f"Missing package receipt file: {receipt_path}")
    existing = json.loads(receipt_path.read_text(encoding="utf-8"))
    if (
        existing.get("AuthorityEffect") != "None"
        or existing.get("schema") != "omega_codex.chalmers.unified_package_receipt.v1"
        or existing.get("status") != "PASS"
    ):
        raise PackageGateError(f"{receipt_path} header/status invalid")
    cmd_line = existing.get("command_line")
    if not isinstance(cmd_line, str) or not cmd_line.strip():
        raise PackageGateError(f"{receipt_path} missing non-empty command_line")
    if has_raw_host_path(cmd_line):
        raise PackageGateError(
            f"{receipt_path} command_line leaks raw host path: {cmd_line!r}"
        )
    file_count = existing.get("tracked_file_count")
    if isinstance(file_count, bool) or file_count != len(tracked_sha256):
        raise PackageGateError(
            f"{receipt_path} tracked_file_count != {len(tracked_sha256)}"
        )
    if existing.get("tracked_sha256") != tracked_sha256:
        raise PackageGateError(f"Tracked file SHA-256 mismatch against {receipt_path}")
    expected_det = json.loads(json.dumps(det_summary))
    if existing.get("verification_summary") != expected_det:
        raise PackageGateError(f"Verification summary mismatch against {receipt_path}")


def write_package_receipt_atomic(
    receipt_path: Path,
    payload: dict[str, object],
    tracked_sha256: dict[str, str],
    det_summary: dict[str, object],
) -> None:
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        mode="w",
        encoding="utf-8",
        newline="\n",
        dir=receipt_path.parent,
        prefix=f".{receipt_path.name}.",
        suffix=".tmp",
        delete=False,
    ) as tmp_f:
        tmp_f.write(json.dumps(payload, indent=2) + "\n")
        tmp_path = Path(tmp_f.name)
    try:
        verify_package_receipt_file(tmp_path, tracked_sha256, det_summary)
        tmp_path.replace(receipt_path)
        verify_package_receipt_file(receipt_path, tracked_sha256, det_summary)
    finally:
        tmp_path.unlink(missing_ok=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--verify-history",
        action="store_true",
        help="Verify historical Git blobs in sources/gerunds_reunion_astra/tools/check_paper.py.",
    )
    parser.add_argument(
        "--write-receipt",
        nargs="?",
        const=str(DEFAULT_RECEIPT_PATH),
        default=None,
        help="Write (or overwrite) the unified package receipt JSON.",
    )
    parser.add_argument(
        "--write-lean-receipt",
        action="store_true",
        help="Regenerate evidence/unified_lean4_receipt.json from standalone Lean runs.",
    )
    parser.add_argument(
        "--claims-json",
        action="store_true",
        help="Print parsed unified claim rows as JSON after passing all gates.",
    )
    args = parser.parse_args(argv)

    try:
        if args.write_receipt is not None and not str(args.write_receipt).strip():
            raise PackageGateError("--write-receipt destination path must not be empty")
        pending_receipt = (
            Path(str(args.write_receipt).strip()).resolve()
            if args.write_receipt is not None
            else None
        )
        ast_gate = check_zero_float_ast()
        claims, ledger_summary = parse_and_validate_claim_ledger()
        link_summary = validate_markdown_links_and_anchors(
            pending_receipt_path=pending_receipt
        )
        hygiene_summary = scan_claim_hygiene_and_terms()
        python_suites = run_all_python_suites(verify_history=args.verify_history)
        wave2_receipts = verify_wave2_python_receipts(
            sa_replay_tests_ran=int(python_suites["self_awareness_replay_tests_ran"]),
            sd_replay_tests_ran=int(python_suites["sustained_difference_replay_tests_ran"]),
            m1b_replay_tests_ran=int(python_suites["continuing_correction_replay_tests_ran"]),
            m2_replay_tests_ran=int(python_suites["closed_interferometer_replay_tests_ran"]),
            m5_replay_tests_ran=int(python_suites["m5_harness_replay_tests_ran"]),
        )
        lean_gate = check_standalone_lean_modules(
            write_lean_receipt=bool(args.write_lean_receipt)
        )
        tracked_sha256 = compute_tracked_sha256()
        det_summary = build_deterministic_summary(
            python_suites=python_suites,
            ast_gate=ast_gate,
            wave2_receipts=wave2_receipts,
            lean_gate=lean_gate,
            ledger_summary=ledger_summary,
            link_summary=link_summary,
            hygiene_summary=hygiene_summary,
        )

        if pending_receipt is not None:
            receipt_path = pending_receipt
            display_out = format_receipt_display_path(receipt_path)
            cmd_parts = [
                "py -3.12",
                "experiments/chalmers/code/python/check_unified_package.py",
            ]
            if args.write_lean_receipt:
                cmd_parts.append("--write-lean-receipt")
            cmd_parts.append("--write-receipt")
            if receipt_path != DEFAULT_RECEIPT_PATH.resolve():
                cmd_parts.append(display_out)
            if args.verify_history:
                cmd_parts.append("--verify-history")
            payload = {
                "AuthorityEffect": "None",
                "schema": "omega_codex.chalmers.unified_package_receipt.v1",
                "status": "PASS",
                "generated_at_utc": datetime.now(timezone.utc).strftime(
                    "%Y-%m-%dT%H:%M:%SZ"
                ),
                "command_line": " ".join(cmd_parts),
                "git_commit": git_head(REPO_ROOT),
                "python_version": platform.python_version(),
                "verify_history_checked": bool(args.verify_history),
                "tracked_file_count": len(tracked_sha256),
                "tracked_sha256": tracked_sha256,
                "verification_summary": det_summary,
            }
            write_package_receipt_atomic(
                receipt_path=receipt_path,
                payload=payload,
                tracked_sha256=tracked_sha256,
                det_summary=det_summary,
            )
            validate_markdown_links_and_anchors(pending_receipt_path=None)
            receipt_mode_msg = f"Wrote receipt: {display_out}"
        else:
            if not DEFAULT_RECEIPT_PATH.exists():
                raise PackageGateError(
                    "Missing evidence/unified_package_receipt.json (run with --write-receipt to initialize)"
                )
            verify_package_receipt_file(
                DEFAULT_RECEIPT_PATH,
                tracked_sha256=tracked_sha256,
                det_summary=det_summary,
            )
            receipt_sha = sha256_file(DEFAULT_RECEIPT_PATH)
            receipt_mode_msg = (
                f"Verified existing receipt: evidence/unified_package_receipt.json "
                f"(sha256={receipt_sha[:16]}...)"
            )

    except PackageGateError as exc:
        sys.stderr.write(f"UNIFIED PACKAGE CHECK FAILED: {exc}\n")
        return 1

    if args.claims_json:
        print(json.dumps(claims, indent=2))
        return 0

    print("status: PASS")
    print(
        f"Python suites passed: {python_suites['suites_executed']}/{python_suites['suites_executed']} "
        f"(verify_history={args.verify_history}, "
        f"reunion_claims={python_suites['reunion_archive_claim_rows_verified']})"
    )
    print(
        f"Zero-float AST gate passed: {len(ast_gate['files_checked'])}/{len(ZERO_FLOAT_PYTHON_FILES)} Python verifiers"
    )
    print(
        f"Standalone Lean 4.33.0 passed: {lean_gate['module_count']} modules, "
        f"{lean_gate['theorem_count']} public theorems "
        f"({lean_gate['axiom_free_theorem_count']} [], "
        f"{lean_gate['propext_only_theorem_count']} [propext], "
        f"{lean_gate['propext_and_quot_sound_theorem_count']} [propext, Quot.sound], "
        f"0 Classical.choice, 0 sorryAx)"
    )
    print(
        f"Unified claim ledger verified: {ledger_summary['claim_count']} rows across "
        f"{len(ledger_summary['status_counts'])} statuses"
    )
    print(
        f"Markdown links & anchors verified: {link_summary['relative_links_verified']} "
        f"relative links across {len(link_summary['markdown_files_checked'])} files"
    )
    print(
        f"Claim Hygiene & Terms scan passed: 0 violations across "
        f"{len(hygiene_summary['files_scanned'])} newly authored/edited Markdown & YAML files"
    )
    print(f"Receipt custody: {receipt_mode_msg}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
