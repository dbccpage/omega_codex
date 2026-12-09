"""Stages 0 through 3 for paper review swarm.

AuthorityEffect: None.
"""

from __future__ import annotations

import os
import pathlib
import re
from typing import Any, Dict, List, Optional, Tuple

from ..checklist import CACHES, audit
from .common import _get_python_runner, _run_cmd
from .models import StageResult


def run_stage_0(paper_dir: pathlib.Path, monograph: pathlib.Path) -> StageResult:
    res = StageResult(0, "preflight_and_envelope_purity", "PASS")
    repo_root = paper_dir
    while repo_root.parent != repo_root:
        if (repo_root / ".git").exists():
            break
        repo_root = repo_root.parent

    # 1. Path length check (Win32 <= 250 chars)
    deep_paths: List[str] = []
    skipped = set(CACHES) | {"_recovered"}
    for current, directories, files in os.walk(paper_dir):
        directories[:] = [name for name in directories if name not in skipped]
        deep_paths.extend(
            str(pathlib.Path(current) / name)
            for name in (*directories, *files)
            if not name.endswith(".zip") and len(str(pathlib.Path(current) / name)) > 250
        )
    if deep_paths:
        res.errors.append(f"Win32 MAX_PATH depth violation: {len(deep_paths)} files exceed 250 characters.")
        res.status = "BLOCKED"

    # 2. Envelope cleanliness (no forbidden directories or files)
    forbidden_dirs = ["evidence", "reconstruction_v1", "dist", "rt"]
    for d in forbidden_dirs:
        if (paper_dir / d).is_dir():
            res.errors.append(f"Deposit impurity: forbidden directory '{d}' present in paper root.")
            res.status = "BLOCKED"

    # 3. Run paper_preflight.py if monograph exists
    if monograph.exists():
        preflight_script = repo_root / "anomalon/omega_engine/research_papers" / "use_cases" / "paper_iteration" / "paper_preflight.py"
        if not preflight_script.exists():
            preflight_script = repo_root / "anomalon/omega_engine/operations" / "use_cases" / "paper_iteration" / "paper_preflight.py"
        if preflight_script.exists():
            code, stdout, stderr = _run_cmd(
                [sys.executable, str(preflight_script), "--json", str(monograph)],
                cwd=repo_root,
            )
            try:
                pf_data = json.loads(stdout)
                for finding in pf_data.get("findings", []):
                    msg = f"[{finding.get('gate', 'unknown')}] {finding.get('message', '')} (line {finding.get('line', '?')})"
                    if finding.get("severity") == "BLOCK":
                        res.errors.append(msg)
                        res.status = "BLOCKED"
                    else:
                        res.warnings.append(msg)
                res.details["preflight_verdict"] = pf_data.get("verdict", "UNKNOWN")
            except Exception as e:
                if code != 0:
                    res.errors.append(f"paper_preflight failed (exit {code}): {stderr or stdout or e}")
                    res.status = "BLOCKED"
        else:
            res.warnings.append(f"Preflight script not found at {preflight_script}")
    else:
        res.errors.append(f"Monograph markdown not found at {monograph}")
        res.status = "BLOCKED"

    # 4. CFF schema type validation (ANTI-CFF-SCHEMA-VIOLATION)
    cff_path = paper_dir / "CITATION.cff"
    if cff_path.is_file():
        cff_text = cff_path.read_text(encoding="utf-8", errors="replace")
        cff_type_match = re.search(r"(?m)^type\s*:\s*(\S+)", cff_text)
        if cff_type_match:
            cff_type = cff_type_match.group(1).strip().strip('"').strip("'")
            if cff_type not in ("software", "dataset"):
                res.errors.append(
                    f"CITATION.cff top-level type must be 'software' or 'dataset', "
                    f"got '{cff_type}'. CFF 1.2.0 permits 'article' only under preferred-citation."
                )
                res.status = "BLOCKED"
            else:
                res.details["cff_type"] = cff_type
        else:
            res.warnings.append("CITATION.cff missing top-level 'type' field.")

    # 5. Deterministic Typed Gate Engine (26 fully-typed domain rules)
    try:
        from ..paper_gate_engine import PaperGateEngine
        gate_engine = PaperGateEngine()
        gate_receipt = gate_engine.evaluate_directory(paper_dir)
        res.details["typed_gate_rules"] = {
            "overall_status": gate_receipt.overall_status,
            "rules_evaluated": gate_receipt.total_rules_evaluated,
            "passed": gate_receipt.passed_rules_count,
            "failed": gate_receipt.failed_rules_count,
            "blockers": gate_receipt.blocker_count,
        }
        for r in gate_receipt.rule_results:
            for f in r.findings:
                msg = f"[{r.rule_id}] {f.message}"
                if f.line_number is not None:
                    msg += f" (line {f.line_number})"
                sev_name = getattr(f.severity, "name", str(f.severity))
                if sev_name in ("BLOCKER", "BLOCK"):
                    res.errors.append(msg)
                    res.status = "BLOCKED"
                elif sev_name in ("MAJOR", "WARN", "MINOR"):
                    res.warnings.append(msg)
    except Exception as exc:
        res.errors.append(f"Typed Gate Engine failed: {exc}")
        res.status = "BLOCKED"

    return res



# -----------------------------------------------------------------------------
# Stage 1: Mathematical Foundations, Dialect Firewall & Red-Team
# -----------------------------------------------------------------------------
def run_stage_1(paper_dir: pathlib.Path, monograph: pathlib.Path) -> StageResult:
    res = StageResult(1, "mathematical_foundations_and_dialect_firewall", "PASS")
    if not monograph.exists():
        res.status = "SKIPPED"
        return res

    body = monograph.read_text(encoding="utf-8", errors="replace")

    # Keep this lexical pass to conspicuous rhetorical shortcuts.  "Proves"
    # is ordinary theorem language, and "universal" names standard
    # mathematical constructions and the MUR component.  Claim scope and
    # hedged hype are examined by the preflight and claim-ledger gates.
    restricted_words = ["guarantees", "fundamentally", "merely", "obviously", "weaponized"]
    violations: List[str] = []
    for w in restricted_words:
        matches = list(re.finditer(rf"\b{w}\b", body, re.IGNORECASE))
        if matches:
            violations.append(f"Restricted word '{w}' found {len(matches)} time(s)")

    if violations:
        res.warnings.extend(violations)

    # Historical packages may still carry a companion ledger. Current public
    # packages use a manuscript mechanism inventory under the publication skill.
    ledgers = list(paper_dir.glob("*claim_ledger.md"))
    if ledgers:
        res.details["claim_ledger"] = ledgers[0].name

    # Swarm Member: Old Man ChatGPT Red Team (Seven Natural Science Adversarial Gates)
    try:
        from .old_man_red_team import OldManRedTeam
        elder = OldManRedTeam()
        omc_res = elder.audit_paper(paper_dir, monograph)
        res.details["old_man_verdict"] = omc_res.verdict
        res.details["old_man_dual_witness"] = omc_res.dual_witness_status
        res.details["old_man_report_md"] = omc_res.markdown_path
        res.details["old_man_report_jsonl"] = omc_res.jsonl_path
        res.details["old_man_survived"] = omc_res.what_survived

        if omc_res.verdict == "NO_GO":
            res.status = "FAIL"
            res.errors.extend([f"Old Man Red Team Blocker: {b}" for b in omc_res.decisive_blockers])
        elif omc_res.verdict == "GO_WITH_OBLIGATIONS":
            res.warnings.append(f"Old Man Red Team: GO_WITH_OBLIGATIONS (Dual: {omc_res.dual_witness_status})")
    except Exception as exc:
        res.status = "FAIL"
        res.errors.append(f"Old Man Red Team audit could not complete: {exc}")

    return res


# -----------------------------------------------------------------------------
# Stage 2: Formal Mechanization & Lean 4 Verification
# -----------------------------------------------------------------------------
def run_stage_2(paper_dir: pathlib.Path) -> StageResult:
    res = StageResult(2, "formal_lean4_mechanization", "PASS")
    lean_dir = paper_dir / "lean4"
    lakefile = lean_dir / "lakefile.lean"
    if not lakefile.exists():
        lakefile_toml = lean_dir / "lakefile.toml"
        if not lakefile_toml.exists():
            res.status = "NOT_APPLICABLE"
            res.details["note"] = "No local Lean 4 lakefile present; paper is purely computational/monographic."
            return res

    # If lakefile exists, run lake build
    code, stdout, stderr = _run_cmd(["lake", "build"], cwd=lean_dir, timeout=300)
    if code != 0:
        # On Windows, Git for Windows fails with "$GIT_DIR too big" on paths > 200 chars.
        # Check if an explicit short-path build mirror is configured via OMEGA_LEAN_MIRROR_DIR.
        mirror_env = os.environ.get("OMEGA_LEAN_MIRROR_DIR")
        if mirror_env and sys.platform == "win32":
            short_mirror = pathlib.Path(mirror_env)
            if short_mirror.is_dir() and (short_mirror / "lakefile.lean").is_file():
                for lean_file in lean_dir.glob("*.lean"):
                    (short_mirror / lean_file.name).write_bytes(lean_file.read_bytes())
                code_m, stdout_m, stderr_m = _run_cmd(["lake", "build"], cwd=short_mirror, timeout=300)
                if code_m == 0:
                    res.details["lake_build"] = f"PASS (short-path mirror {short_mirror})"
                    lake_temp = lean_dir / ".lake"
                    if lake_temp.exists():
                        import shutil
                        shutil.rmtree(lake_temp, ignore_errors=True)
                    return res

        res.errors.append(f"lake build failed (exit {code}); historical axiom reports cannot replace a current build: {(stdout + chr(10) + stderr)[-4000:]}")
        res.status = "FAIL"
    else:
        res.details["lake_build"] = "PASS"
    return res


# -----------------------------------------------------------------------------
# Stage 3: Exact Computational Engine & Techne Code Swarm
# -----------------------------------------------------------------------------
def run_stage_3(paper_dir: pathlib.Path) -> StageResult:
    res = StageResult(3, "techne_code_swarm_and_tests", "PASS")
    py_runner = [*_get_python_runner(), "-B"]
    has_target = False

    # 1. Figure generation check (fail-closed, must execute cleanly and generate assets)
    fig_script = paper_dir / "code" / "generate_figures.py"
    if fig_script.is_file():
        has_target = True
        code, stdout, stderr = _run_cmd([*py_runner, str(fig_script.resolve())], cwd=paper_dir)
        if code != 0:
            res.errors.append(f"Figure generation failed in code/generate_figures.py (exit {code}): {stderr.strip() or stdout.strip()}")
            res.status = "FAIL"
        else:
            res.details["generate_figures"] = "PASS"

    # 2. Package consistency verifier check if present
    verify_pkg = paper_dir / "code" / "verify_package.py"
    if verify_pkg.is_file():
        has_target = True
        code, stdout, stderr = _run_cmd([*py_runner, str(verify_pkg.resolve())], cwd=paper_dir)
        if code != 0:
            res.errors.append(f"Package verifier failed in code/verify_package.py (exit {code}): {stderr.strip() or stdout.strip()}")
            res.status = "FAIL"
        else:
            res.details["verify_package"] = "PASS"

    # 3. Unit and regression test execution
    tests_dir = paper_dir / "code" / "tests"
    if tests_dir.is_dir():
        has_target = True
        test_files = sorted(tests_dir.glob("test_*.py"))
        if not test_files:
            res.status = "FAIL"
            res.errors.append("code/tests/ contains no test_*.py files")
        summaries = {}
        for test_file in test_files:
            code, stdout, stderr = _run_cmd(
                [*py_runner, "-m", "pytest", str(test_file.resolve()), "-q", "-p", "no:cacheprovider"],
                cwd=paper_dir, timeout=300,
            )
            summaries[test_file.name] = stdout.strip().splitlines()[-1] if stdout else f"exit {code}"
            if code != 0:
                res.errors.append(f"pytest failed in {test_file.name} (exit {code}): {stderr.strip() or stdout.strip()}")
                res.status = "FAIL"
        res.details["pytest_files"] = summaries

    # 4. Ruff lint check with evidence reproducibility
    code_dir = paper_dir / "code"
    if code_dir.is_dir():
        has_target = True
        code_r, stdout_r, stderr_r = _run_cmd([*py_runner, "-m", "ruff", "check", "--no-cache", str(code_dir.resolve())], cwd=paper_dir)
        ruff_ver_code, ruff_ver_out, _ = _run_cmd([*py_runner, "-m", "ruff", "version"], cwd=paper_dir)
        ruff_version = ruff_ver_out.strip() if ruff_ver_code == 0 else "unknown"
        if code_r != 0:
            res.errors.append(f"ruff check failed (exit {code_r}, ruff {ruff_version}): {stderr_r.strip() or stdout_r.strip()}")
            res.status = "FAIL"
        else:
            res.details["ruff"] = {"status": "PASS", "version": ruff_version, "exit_code": code_r}

    # A file-wide string match cannot establish either a mutable dataclass
    # field or a zero-row solver failure. The package tests above execute
    # certificate mutation and zero-dimensional boundary cases directly.

    if not has_target:
        res.status = "NOT_APPLICABLE"
        res.details["note"] = "No local code/tests, generate_figures.py, or verify_package.py found."

    return res

