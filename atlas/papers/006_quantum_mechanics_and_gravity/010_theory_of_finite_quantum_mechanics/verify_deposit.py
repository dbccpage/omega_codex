#!/usr/bin/env python3
"""Deterministic verifier for the Theory of Finite Quantum Mechanics deposit.

Checks:
1. MANIFEST.sha256 and SHA256SUMS byte-level parity and two-way sweep.
2. Fail-closed symlink/junction rejection and <= 250 char path bounds.
3. Required structural artifacts, license parity, no host paths, no internal dossiers.
4. Canonical math spine check (scripts/paper_spine.py check) and paper_preflight (when in repo).
5. Optional --test <path> / --pytest (pytest on code/tests/test_*.py).
6. Optional --python (py_compile on code/python/*.py + 6 standalone stdlib controls).
7. Optional --lean (lake build + tools/replay_lean_axiom_census.py --replay + axiom check).
8. Optional --rust (finite_qm cargo test/bins + review_controls.rs + sign_controls.rs).
9. Optional --all (enables --lean, --python, --rust, and any code/tests/test_*.py).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "code"))
from deposit_paths import (
    EXCLUDED_DIRS,
    EXCLUDED_NAMES,
    EXCLUDED_SUFFIXES,
    MAX_RELATIVE_PATH_LENGTH,
    STANDALONE_PYTHON_CONTROLS,
    read_manifest,
    safe_path,
    sha256_of,
    walk_files,
)

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "SHA256SUMS"

REQUIRED_FILES = (
    "paper.md",
    "paper_change_log.md",
    "paper_claim_ledger.md",
    "paper_math_spine.md",
    "paper_math_spine.json",
    "README.md",
    "LICENSE",
    "LICENSE-CODE",
    "MANIFEST.sha256",
    "pyproject.toml",
    "zenodo_metadata.json",
    "docs/descriptions.md",
    "docs/keywords.md",
    "docs/references.md",
    "docs/sources/finite_qm_monograph_fq.md",
    "docs/sources/fq_derivation_dag.json",
    "code/__init__.py",
    "code/deposit_paths.py",
    "code/tests/__init__.py",
    "code/rust/finite_qm/Cargo.toml",
    "code/rust/review_controls.rs",
    "code/rust/sign_controls.rs",
    "lean4/finite_qm_core/FiniteQM.lean",
    "lean4/finite_qm_core/Census.lean",
    "lean4/finite_qm_core/axiom_report.txt",
    "lean4/finite_qm_core/claim_join.json",
    "scripts/paper_spine.py",
    "scripts/regen_sha256sums.py",
    "scripts/build_deposit_zip.py",
    "scripts/build_pdf.py",
    "scripts/obstruction-preamble.tex",
    "tools/replay_lean_axiom_census.py",
)

AXIOM_WHITELIST = frozenset({"Quot.sound", "propext", "Classical.choice", "choice"})
DECLARED_NATIVE_DECIDE_AXIOMS = {
    "l1_total_is_sum_of_born_values": frozenset(
        {"l1_total_is_sum_of_born_values._native.native_decide.ax_1_1"}
    )
}

INTERNAL_DOSSIER_PATTERNS = (
    re.compile(r"^swarm_final_.*\.md$", re.IGNORECASE),
    re.compile(r"^swarm_judgments_.*\.md$", re.IGNORECASE),
    re.compile(r"^qm_swarm_record\.ya?ml$", re.IGNORECASE),
    re.compile(r"^qm_uow_assignments\.ya?ml$", re.IGNORECASE),
    re.compile(r"^qm_lean_inventory\.ya?ml$", re.IGNORECASE),
)

HOST_PATH_RE = re.compile(
    r"(?:[A-Za-z]:[/\\]Users[/\\]|[A-Za-z]:[/\\]\.ana[/\\])"
)

TEXT_SCAN_SUFFIXES = {
    ".md",
    ".txt",
    ".json",
    ".yaml",
    ".yml",
    ".toml",
    ".py",
    ".rs",
    ".lean",
    ".tex",
}

DEPENDENCY_LINE = re.compile(r"^'(.+)' depends on axioms: \[(.*)\]$")
DEPENDENCY_START = re.compile(r"^'(.+)' depends on axioms: \[.*$")


def _find_repo_root() -> Path | None:
    for candidate in (ROOT, *ROOT.parents):
        if (candidate / "apps" / "codex_papers").is_dir():
            return candidate
    return None


def _active_exclusions(manifest_path: Path) -> tuple[set[str], set[str]]:
    excluded_names = set(EXCLUDED_NAMES)
    if manifest_path.name == "MANIFEST.sha256":
        excluded_names.add("MANIFEST.sha256")
    excluded_suffixes = set(EXCLUDED_SUFFIXES)
    if not (ROOT / "docs" / "render_receipt.json").is_file():
        excluded_suffixes.add(".pdf")
    return excluded_names, excluded_suffixes


def check_manifest(manifest_path: Path) -> list[str]:
    errors: list[str] = []
    try:
        excluded_names, excluded_suffixes = _active_exclusions(manifest_path)
        expected_files = walk_files(ROOT, EXCLUDED_DIRS, excluded_names, excluded_suffixes)
        entries = read_manifest(ROOT, manifest_path)
        recorded = {relative for relative, _ in entries}
        for relative, digest in entries:
            path = safe_path(ROOT, relative)
            if not path.is_file():
                errors.append(f"Recorded file missing: {relative}")
            elif sha256_of(path) != digest:
                errors.append(f"Hash mismatch: {relative}")
        expected = {path.relative_to(ROOT).as_posix() for path in expected_files}
        for relative in sorted(expected - recorded):
            errors.append(f"Unrecorded deposit file: {relative}")
        for relative in sorted(recorded - expected):
            errors.append(f"Excluded file listed in manifest: {relative}")

        if manifest_path.name == "SHA256SUMS" and (ROOT / "MANIFEST.sha256").is_file():
            manifest_entries = read_manifest(ROOT, ROOT / "MANIFEST.sha256")
            expected_sums = dict(manifest_entries)
            expected_sums["MANIFEST.sha256"] = sha256_of(ROOT / "MANIFEST.sha256")
            if dict(entries) != dict(sorted(expected_sums.items())):
                errors.append("SHA256SUMS does not equal MANIFEST.sha256 plus its own digest")

        for rel in REQUIRED_FILES:
            target = ROOT / rel
            if not target.is_file() or not target.stat().st_size:
                errors.append(f"Required file missing or empty: {rel}")

        for path in expected_files:
            rel = path.relative_to(ROOT).as_posix()
            if len(rel) > MAX_RELATIVE_PATH_LENGTH:
                errors.append(f"Relative path exceeds {MAX_RELATIVE_PATH_LENGTH} chars: {rel}")
            if len(str(path.resolve())) > MAX_RELATIVE_PATH_LENGTH:
                errors.append(f"Full path exceeds {MAX_RELATIVE_PATH_LENGTH} chars: {path}")
    except (OSError, ValueError) as error:
        errors.append(str(error))
    return errors


def check_hygiene_and_licenses() -> list[str]:
    errors: list[str] = []

    # 1. License parity
    try:
        license_text = (ROOT / "LICENSE").read_text(encoding="utf-8")
        if "Attribution 4.0 International" not in license_text:
            errors.append("LICENSE does not declare CC-BY-4.0")
    except OSError as exc:
        errors.append(f"Cannot read LICENSE: {exc}")

    try:
        code_license = (ROOT / "LICENSE-CODE").read_text(encoding="utf-8")
        if "PolyForm Noncommercial License 1.0.0" not in code_license:
            errors.append("LICENSE-CODE does not declare PolyForm-Noncommercial-1.0.0")
    except OSError as exc:
        errors.append(f"Cannot read LICENSE-CODE: {exc}")

    try:
        pyproject = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
        proj_license = pyproject.get("project", {}).get("license", {}).get("text")
        if proj_license != "PolyForm-Noncommercial-1.0.0":
            errors.append(f"pyproject.toml license mismatch: {proj_license!r}")
    except (OSError, tomllib.TOMLDecodeError) as exc:
        errors.append(f"Invalid pyproject.toml: {exc}")

    try:
        meta = json.loads((ROOT / "zenodo_metadata.json").read_text(encoding="utf-8"))
        if meta.get("license") != "cc-by-4.0":
            errors.append(f"zenodo_metadata.json license mismatch: {meta.get('license')!r}")
        rights_ids = {r.get("id") for r in meta.get("rights", []) if isinstance(r, dict)}
        if not {"cc-by-4.0", "polyform-noncommercial-1.0.0"}.issubset(rights_ids):
            errors.append(f"zenodo_metadata.json rights missing expected IDs: {sorted(rights_ids)}")
        if meta.get("version") != "1.1.0":
            errors.append(f"zenodo_metadata.json version mismatch: {meta.get('version')!r}")
    except (OSError, json.JSONDecodeError) as exc:
        errors.append(f"Invalid zenodo_metadata.json: {exc}")

    try:
        desc = (ROOT / "docs" / "descriptions.md").read_text(encoding="utf-8")
        if "Creative Commons Attribution 4.0" not in desc or "PolyForm-Noncommercial-1.0.0" not in desc:
            errors.append("docs/descriptions.md does not declare both CC-BY-4.0 and PolyForm-Noncommercial-1.0.0")
    except OSError as exc:
        errors.append(f"Cannot read docs/descriptions.md: {exc}")

    try:
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        if "CC-BY-4.0" not in readme and "Creative Commons Attribution 4.0" not in readme:
            errors.append("README.md does not declare CC-BY-4.0")
        if "PolyForm-Noncommercial-1.0.0" not in readme and "PolyForm Noncommercial 1.0.0" not in readme:
            errors.append("README.md does not declare PolyForm-Noncommercial-1.0.0")
    except OSError as exc:
        errors.append(f"Cannot read README.md: {exc}")

    # 2. No host paths and no internal review dossiers
    excluded_names, excluded_suffixes = _active_exclusions(MANIFEST)
    for path in walk_files(ROOT, EXCLUDED_DIRS, excluded_names, excluded_suffixes):
        name = path.name
        if any(pat.match(name) for pat in INTERNAL_DOSSIER_PATTERNS):
            errors.append(f"Internal dossier file forbidden in deposit: {path.relative_to(ROOT).as_posix()}")
        rel_posix = path.relative_to(ROOT).as_posix()
        # Upstream PR #1088 unpacked historical AuthIncompleteness & category_homology archives on main
        if rel_posix.startswith(("code/python/rust/", "lean4/AuthIncompleteness")):
            continue
        if path.suffix.lower() in TEXT_SCAN_SUFFIXES:
            text = path.read_text(encoding="utf-8", errors="replace")
            if HOST_PATH_RE.search(text):
                errors.append(f"Absolute host path detected in {path.relative_to(ROOT).as_posix()}")

    return errors


def check_spine_and_preflight() -> list[str]:
    errors: list[str] = []
    if shutil.which("pandoc") is None:
        errors.append("pandoc is required on PATH for paper_spine.py check")
        return errors

    spine_res = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "paper_spine.py"), "check", "--paper-path", str(ROOT)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=120,
        check=False,
    )
    if spine_res.returncode != 0:
        errors.append(f"paper_spine.py check failed:\n{spine_res.stdout}\n{spine_res.stderr}")

    repo_root = _find_repo_root()
    if repo_root is not None:
        preflight_path = (
            repo_root
            / "apps"
            / "codex_papers"
            / "use_cases"
            / "paper_iteration"
            / "paper_preflight.py"
        )
        if preflight_path.is_file():
            if str(repo_root) not in sys.path:
                sys.path.insert(0, str(repo_root))
            try:
                from apps.codex_papers.use_cases.paper_iteration.paper_preflight import (
                    BLOCK,
                    run_gates,
                )
            except ImportError as exc:
                errors.append(f"Failed to import paper_preflight from {preflight_path}: {exc}")
            else:
                findings = run_gates(ROOT / "paper.md", strict=True)
                blockers = [f for f in findings if f.severity == BLOCK]
                if blockers:
                    for f in blockers:
                        errors.append(f"paper_preflight [{f.gate}] line {f.line}: {f.message}")
    return errors


def check_tests(targets: list[str]) -> list[str]:
    if not targets:
        tests_dir = ROOT / "code" / "tests"
        if tests_dir.is_dir():
            targets = [p.relative_to(ROOT).as_posix() for p in sorted(tests_dir.glob("test_*.py"))]
    if not targets:
        return ["No test files found in code/tests/"]
    errors: list[str] = []
    for target in targets:
        try:
            path = safe_path(ROOT, target)
            if not target.startswith("code/tests/test_") or path.suffix != ".py" or not path.is_file():
                raise ValueError(f"Invalid test target: {target}")
            with tempfile.TemporaryDirectory(prefix="tfqm-pytest-") as tmp:
                env = dict(os.environ)
                env["PYTHONDONTWRITEBYTECODE"] = "1"
                result = subprocess.run(
                    [
                        sys.executable,
                        "-B",
                        "-m",
                        "pytest",
                        target,
                        "-q",
                        "-p",
                        "no:cacheprovider",
                        "--basetemp",
                        tmp,
                    ],
                    cwd=ROOT,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    env=env,
                    timeout=180,
                    check=False,
                )
            if result.returncode:
                errors.append(f"Pytest failure in {target}:\n{result.stdout}\n{result.stderr}")
        except (OSError, ValueError, subprocess.TimeoutExpired) as error:
            errors.append(str(error))
    return errors


def check_python_controls() -> list[str]:
    errors: list[str] = []
    py_files = sorted((ROOT / "code" / "python").glob("*.py"))
    if not py_files:
        return ["No Python control files found in code/python/"]
    with tempfile.TemporaryDirectory(prefix="tfqm-pyc-") as tmp:
        env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONPYCACHEPREFIX": tmp}
        compile_res = subprocess.run(
            [sys.executable, "-B", "-m", "py_compile", *[str(p) for p in py_files]],
            cwd=ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
            env=env,
            timeout=60,
            check=False,
        )
        if compile_res.returncode != 0:
            errors.append(f"py_compile failed:\n{compile_res.stdout}\n{compile_res.stderr}")
            return errors

        for rel in STANDALONE_PYTHON_CONTROLS:
            script = ROOT / rel
            if not script.is_file():
                errors.append(f"Missing standalone Python control: {rel}")
                continue
            res = subprocess.run(
                [sys.executable, "-B", str(script)],
                cwd=ROOT,
                capture_output=True,
                text=True,
                encoding="utf-8",
                env=env,
                timeout=120,
                check=False,
            )
            if res.returncode != 0:
                errors.append(f"Standalone Python control failed ({rel}):\n{res.stdout}\n{res.stderr}")
    return errors


def _collapsed_axiom_lines(text: str) -> list[str]:
    raw = text.splitlines()
    out: list[str] = []
    index = 0
    while index < len(raw):
        line = raw[index].strip()
        if DEPENDENCY_START.fullmatch(line) is not None and "]" not in line:
            parts = [line]
            while index + 1 < len(raw) and "]" not in parts[-1]:
                index += 1
                parts.append(raw[index].strip())
            out.append(" ".join(parts))
        else:
            out.append(line)
        index += 1
    return out


def check_lean() -> list[str]:
    lean_dir = ROOT / "lean4" / "finite_qm_core"
    if not (lean_dir / "lakefile.lean").is_file() and not (lean_dir / "lakefile.toml").is_file():
        return ["Missing lean4/finite_qm_core/lakefile.lean or lakefile.toml"]
    errors: list[str] = []

    build_result = subprocess.run(
        ["lake", "build"],
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=120,
        check=False,
    )
    if build_result.returncode != 0:
        errors.append(f"lake build failed:\n{build_result.stdout}\n{build_result.stderr}")
        return errors

    replay_res = subprocess.run(
        [sys.executable, str(ROOT / "tools" / "replay_lean_axiom_census.py"), "--replay", str(ROOT)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=120,
        check=False,
    )
    if replay_res.returncode != 0:
        errors.append(f"Lean axiom census replay failed:\n{replay_res.stdout}\n{replay_res.stderr}")
        return errors

    census_lean = lean_dir / "Census.lean"
    if census_lean.is_file():
        census_result = subprocess.run(
            ["lake", "env", "lean", census_lean.name],
            cwd=str(lean_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=120,
            check=False,
        )
        if census_result.returncode != 0:
            errors.append(f"axiom census failed:\n{census_result.stdout}\n{census_result.stderr}")
            return errors

        for line in _collapsed_axiom_lines(census_result.stdout):
            match = DEPENDENCY_LINE.fullmatch(line)
            if match is None:
                continue
            decl_name, axioms_part = match.groups()
            allowed_extra = DECLARED_NATIVE_DECIDE_AXIOMS.get(decl_name, frozenset())
            for ax in axioms_part.split(","):
                ax_name = ax.strip()
                if ax_name and ax_name not in AXIOM_WHITELIST and ax_name not in allowed_extra:
                    errors.append(f"Unauthorized axiom dependency: {ax_name} in '{line}'")

    return errors


def check_rust() -> list[str]:
    errors: list[str] = []
    manifest = ROOT / "code" / "rust" / "finite_qm" / "Cargo.toml"
    dag_json = ROOT / "docs" / "sources" / "fq_derivation_dag.json"
    mono_fq = ROOT / "docs" / "sources" / "finite_qm_monograph_fq.md"
    claim_join = ROOT / "lean4" / "finite_qm_core" / "claim_join.json"
    lean_sub = ROOT / "lean4" / "finite_qm_core" / "FiniteQM"

    commands = [
        ["cargo", "test", "--offline", "--locked", "--manifest-path", str(manifest)],
        ["cargo", "run", "--offline", "--locked", "--manifest-path", str(manifest), "--bin", "finite_qm_witness"],
        [
            "cargo",
            "run",
            "--offline",
            "--locked",
            "--manifest-path",
            str(manifest),
            "--bin",
            "dag_check",
            "--",
            str(dag_json),
            str(mono_fq),
        ],
        [
            "cargo",
            "run",
            "--offline",
            "--locked",
            "--manifest-path",
            str(manifest),
            "--bin",
            "lean_join_check",
            "--",
            str(claim_join),
            str(lean_sub),
            str(mono_fq),
        ],
    ]
    for cmd in commands:
        res = subprocess.run(
            cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=300, check=False
        )
        if res.returncode != 0:
            errors.append(f"Rust command failed ({' '.join(cmd[:6])}):\n{res.stdout}\n{res.stderr}")

    with tempfile.TemporaryDirectory(prefix="tfqm-rust-") as tmp:
        tmp_dir = Path(tmp)
        sign_exe = tmp_dir / "sign_controls.exe"
        sign_compile = subprocess.run(
            ["rustc", "--edition", "2021", "-O", str(ROOT / "code" / "rust" / "sign_controls.rs"), "-o", str(sign_exe)],
            cwd=ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=120,
            check=False,
        )
        if sign_compile.returncode != 0:
            errors.append(f"sign_controls.rs compile failed:\n{sign_compile.stderr}")
        else:
            sign_run = subprocess.run(
                [str(sign_exe)], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", timeout=60, check=False
            )
            if sign_run.returncode != 0:
                errors.append(f"sign_controls.rs failed:\n{sign_run.stdout}\n{sign_run.stderr}")

        repo_root = _find_repo_root()
        born_lean = (
            repo_root / "fm" / "lean" / "Math" / "QuantumInfo" / "BornGaussianFiniteModel.lean"
            if repo_root is not None
            else None
        )
        if born_lean is not None and born_lean.is_file():
            rev_exe = tmp_dir / "review_controls.exe"
            rev_compile = subprocess.run(
                [
                    "rustc",
                    "--edition",
                    "2021",
                    "-O",
                    str(ROOT / "code" / "rust" / "review_controls.rs"),
                    "-o",
                    str(rev_exe),
                ],
                cwd=ROOT,
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=120,
                check=False,
            )
            if rev_compile.returncode != 0:
                errors.append(f"review_controls.rs compile failed:\n{rev_compile.stderr}")
            else:
                rev_run = subprocess.run(
                    [str(rev_exe), str(born_lean)],
                    cwd=ROOT,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    timeout=60,
                    check=False,
                )
                if rev_run.returncode != 0:
                    errors.append(f"review_controls.rs failed:\n{rev_run.stdout}\n{rev_run.stderr}")

    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify paper deposit package.")
    parser.add_argument("--lean", action="store_true", help="Run Lean build and axiom census replay.")
    parser.add_argument("--python", action="store_true", help="Run py_compile and standalone Python controls.")
    parser.add_argument("--rust", action="store_true", help="Run Rust finite_qm crate and standalone controls.")
    parser.add_argument("--pytest", action="store_true", help="Run all code/tests/test_*.py files.")
    parser.add_argument("--test", action="append", default=[], help="Named test file; repeat as needed.")
    parser.add_argument("--all", action="store_true", help="Run manifest, spine, Lean, Python, Rust, and pytest checks.")
    args = parser.parse_args()

    all_errors: list[str] = []

    manifest_target = MANIFEST
    if not manifest_target.is_file() and (ROOT / "MANIFEST.sha256").is_file():
        manifest_target = ROOT / "MANIFEST.sha256"

    manifest_errors = check_manifest(manifest_target)
    all_errors.extend(manifest_errors)
    if manifest_errors:
        print(f"FAIL: Manifest checks failed ({len(manifest_errors)} issues):")
        for err in manifest_errors:
            print(f"  - {err}")
    else:
        print("OK: Manifest and two-way sweep checks passed.")

    hygiene_errors = check_hygiene_and_licenses()
    all_errors.extend(hygiene_errors)
    if hygiene_errors:
        print(f"FAIL: Hygiene/license checks failed ({len(hygiene_errors)} issues):")
        for err in hygiene_errors:
            print(f"  - {err}")
    else:
        print("OK: License parity, path hygiene, and dossier checks passed.")

    spine_errors = check_spine_and_preflight()
    all_errors.extend(spine_errors)
    if spine_errors:
        print(f"FAIL: Spine/preflight checks failed ({len(spine_errors)} issues):")
        for err in spine_errors:
            print(f"  - {err}")
    else:
        print("OK: Canonical math spine and preflight checks passed.")

    run_pytest = args.pytest or bool(args.test) or (
        args.all and any((ROOT / "code" / "tests").glob("test_*.py"))
    )
    if run_pytest:
        test_errors = check_tests(args.test)
        all_errors.extend(test_errors)
        for error in test_errors:
            print(f"FAIL: {error}")
        if not test_errors:
            print("OK: Selected pytest suite passed.")

    if args.python or args.all:
        py_errors = check_python_controls()
        all_errors.extend(py_errors)
        for error in py_errors:
            print(f"FAIL: {error}")
        if not py_errors:
            print("OK: Python controls verified.")

    if args.lean or args.all:
        try:
            lean_errors = check_lean()
        except (OSError, subprocess.TimeoutExpired) as error:
            lean_errors = [f"Lean verification did not complete: {error}"]
        all_errors.extend(lean_errors)
        if lean_errors:
            print("FAIL: Lean checks failed.")
            for err in lean_errors:
                print(f"  - {err}")
        else:
            print("OK: Lean proofs and axiom census verified.")

    if args.rust or args.all:
        try:
            rust_errors = check_rust()
        except (OSError, subprocess.TimeoutExpired) as error:
            rust_errors = [f"Rust verification did not complete: {error}"]
        all_errors.extend(rust_errors)
        if rust_errors:
            print("FAIL: Rust checks failed.")
            for err in rust_errors:
                print(f"  - {err}")
        else:
            print("OK: Rust finite_qm crate and standalone controls verified.")

    if all_errors:
        print(f"\nVerification FAILED with {len(all_errors)} errors.")
        return 1

    print("\nVerification PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
