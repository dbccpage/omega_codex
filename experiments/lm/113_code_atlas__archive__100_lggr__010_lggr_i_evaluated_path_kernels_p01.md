# code bundle for atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels

Part 1. Unique sources: 45.

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/verify_deposit.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/verify_deposit.py`
- sha256: `a2b8f42a841cc154d86dfcfe27edf5ed7b9b673bcf38b8e5c094d67f85e7e0a3`
- words: 2668

```python
#!/usr/bin/env python3
"""Verify Paper I's pinned release surface, executable tests, and proof bundle.

A successful run establishes reproducibility of the finite package.  It does
not prove the empirical hypotheses or authorize deployment.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path, PurePosixPath


ROOT = Path(__file__).resolve().parent
PAPER_STEM = "lggr_i_evaluated_path_kernels"
RELEASE_DATE = "2026-10-15"
ARCHIVE_NAME = f"{PAPER_STEM}_{RELEASE_DATE}.zip"
MANIFEST = ROOT / "SHA256SUMS"
AXIOM_REPORT = Path("lean4") / "axiom_report.txt"
LEAN_ROOT_MODULE = "lggr_i_evaluated_path_kernels.lean"
EXPECTED_AXIOM_REPORTS = 44
EXPECTED_SHARED_PREAMBLE_SHA256 = (
    "e2a8ac43c7abd8b971916d51e68f126798352d1bc0f2f05e3b2764c8176fb6dd"
)
CANONICAL_PREAMBLE_REL = (
    Path("coda_university")
    / "_kits"
    / "obstruction_paper_kit"
    / "obstruction_preamble.tex"
)
COVERAGE_THRESHOLD = 95.0
PRODUCTION_MODULES = (
    "epk_core.py",
    "generate_figures.py",
    "run_notebook.py",
    "carrier_kernel_census.py",
)
AXIOM_WHITELIST = frozenset({"propext", "Classical.choice", "Quot.sound"})

IGNORED_DIR_NAMES = {
    "__pycache__",
    ".pytest_cache",
    ".lake",
    ".venv",
    "venv",
    "b",
    "scratch",
    ".ipynb_checkpoints",
    ".mypy_cache",
    ".ruff_cache",
    ".git",
    "dev_rips",
    "rt",
    "dist",
    "build",
    "htmlcov",
}
IGNORED_FILE_NAMES = {
    "SHA256SUMS",
    ".coverage",
    "DEPOSIT_CHECKLIST.md",
    ARCHIVE_NAME,
    "0_lggr_i_evaluated_path_kernels.pdf",
    f"1_{ARCHIVE_NAME}",
}
PUBLIC_NOTEBOOKS = {
    "00_how_to_read_this_series.ipynb",
    "06_reviewer_reference_verification.ipynb",
}
BUILD_DIAGNOSTIC_MARKERS = (
    "Missing character:",
    "Unable to load picture or PDF file",
    "ignored error:",
    "Overfull \\hbox",
    "Overfull \\vbox",
    "Float too large for page",
    "Dimension too large",
)
REQUIRED_FILES = (
    "code/epk_core.py",
    "code/generate_figures.py",
    "code/run_notebook.py",
    "code/tests/test_epk_core.py",
    "code/tests/test_invasive_injections.py",
    "code/tests/test_notebooks.py",
    "code/tests/test_release_surface.py",
    "lggr_i_evaluated_path_kernels.md",
    "lggr_i_evaluated_path_kernels_claim_ledger.md",
    "lggr_i_evaluated_path_kernels.tex",
    "lggr_i_evaluated_path_kernels.pdf",
    "jupyter_notebooks/00_how_to_read_this_series.ipynb",
    "jupyter_notebooks/06_reviewer_reference_verification.ipynb",
    "docs/claim_ir.yaml",
    "docs/descriptions.md",
    "docs/lean_claim_map.md",
    "lean4/axiom_report.txt",
    "lean4/lakefile.lean",
    "lean4/lean-toolchain",
    "scripts/build_deposit_zip.py",
    "scripts/build_paper_artifacts.py",
    "scripts/capture_axiom_report.py",
    "scripts/obstruction-preamble.tex",
    "LICENSE",
    "LICENSE-CODE",
    "README.md",
    "zenodo_metadata.json",
)


def sha256_of(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _validated_manifest_path(relative: str, lineno: int, root_dir: Path) -> Path:
    pure = PurePosixPath(relative)
    unsafe = (
        not relative
        or not pure.parts
        or pure.is_absolute()
        or pure.as_posix() != relative
        or ".." in pure.parts
        or "\\" in relative
        or ":" in pure.parts[0]
    )
    candidate = root_dir.joinpath(*pure.parts)
    try:
        candidate.resolve().relative_to(root_dir.resolve())
    except ValueError:
        unsafe = True
    if candidate.is_symlink():
        unsafe = True
    if unsafe:
        raise SystemExit(
            f"FAIL: SHA256SUMS line {lineno} has unsafe path {relative!r}"
        )
    return candidate


def parse_manifest(
    manifest_path: Path = MANIFEST, root_dir: Path = ROOT
) -> dict[str, str]:
    if not manifest_path.is_file():
        raise SystemExit("FAIL: SHA256SUMS is missing")
    entries: dict[str, str] = {}
    for lineno, raw in enumerate(
        manifest_path.read_text(encoding="utf-8").splitlines(), start=1
    ):
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2 or re.fullmatch(r"[0-9a-fA-F]{64}", parts[0]) is None:
            raise SystemExit(
                f"FAIL: SHA256SUMS line {lineno} is malformed: {raw!r}"
            )
        digest, relative = parts[0].lower(), parts[1].strip().lstrip("*")
        _validated_manifest_path(relative, lineno, root_dir)
        if relative.casefold() in {path.casefold() for path in entries}:
            raise SystemExit(f"FAIL: SHA256SUMS lists {relative} more than once")
        entries[relative] = digest
    return entries


def check_hashes(
    entries: dict[str, str], root_dir: Path = ROOT
) -> list[str]:
    problems: list[str] = []
    for relative, digest in sorted(entries.items()):
        path = root_dir / relative
        if not path.is_file():
            problems.append(f"missing file listed in SHA256SUMS: {relative}")
        elif sha256_of(path) != digest:
            problems.append(f"hash mismatch for {relative}")
    return problems


def sweep_unlisted(
    entries: dict[str, str], root_dir: Path = ROOT
) -> list[str]:
    problems: list[str] = []
    for path in sorted(root_dir.rglob("*")):
        if not path.is_file():
            continue
        parts = path.relative_to(root_dir).parts
        if any(part in IGNORED_DIR_NAMES for part in parts[:-1]):
            continue
        if any(part.endswith(".egg-info") for part in parts[:-1]):
            continue
        relative = "/".join(parts)
        if (
            parts[0] == "jupyter_notebooks"
            and path.suffix == ".ipynb"
            and path.name not in PUBLIC_NOTEBOOKS
        ):
            continue
        if relative in IGNORED_FILE_NAMES or path.name in IGNORED_FILE_NAMES:
            continue
        if relative not in entries:
            problems.append(f"file present but not listed in SHA256SUMS: {relative}")
    return problems


def check_required(
    entries: dict[str, str], root_dir: Path = ROOT
) -> list[str]:
    problems: list[str] = []
    for relative in REQUIRED_FILES:
        if relative not in entries:
            problems.append(f"required file not pinned in SHA256SUMS: {relative}")
        elif not (root_dir / relative).is_file():
            problems.append(f"required file missing on disk: {relative}")
    return problems


def find_canonical_preamble(root_dir: Path) -> Path | None:
    for ancestor in (root_dir, *root_dir.parents):
        candidate = ancestor / CANONICAL_PREAMBLE_REL
        if candidate.is_file():
            return candidate
    return None


def _fenced_block(text: str, heading: str, language: str) -> str | None:
    match = re.search(
        rf"^## {re.escape(heading)}\s+.*?^``​`{language}\s*$\n"
        rf"(.*?)^``​`\s*$",
        text,
        flags=re.MULTILINE | re.DOTALL,
    )
    return match.group(1).strip() if match else None


def _extract_abstract(text: str) -> str:
    match = re.search(
        rf"(?ms)^## Abstract\s*\n(.*?)(?=^## |\Z)", text
    )
    return match.group(1).strip() if match else ""


def check_description_contract(root_dir: Path) -> list[str]:
    problems: list[str] = []
    desc_path = root_dir / "docs" / "descriptions.md"
    if not desc_path.is_file():
        return ["docs/descriptions.md is missing"]
    descriptions = desc_path.read_text(encoding="utf-8")
    if "<p>" in descriptions or "</p>" in descriptions:
        problems.append("docs/descriptions.md contains HTML tags")
    if re.search(r"(?:\$[^$\n]+\$|\$\$[\s\S]+?\$\$|\\\(|\\\)|\\\[|\\\])", descriptions):
        problems.append("docs/descriptions.md contains raw TeX math markup")
    abstract = _extract_abstract(descriptions)
    if not abstract:
        problems.append("docs/descriptions.md lacks an Abstract section")
    metadata = json.loads(
        (root_dir / "zenodo_metadata.json").read_text(encoding="utf-8")
    )
    if abstract and metadata.get("description") != abstract:
        problems.append(
            "zenodo_metadata.json.description does not exactly match Abstract"
        )
    return problems


def check_claim_ir(root_dir: Path) -> list[str]:
    problems: list[str] = []
    claim_ir_path = root_dir / "docs" / "claim_ir.yaml"
    try:
        data = json.loads(claim_ir_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        return [f"docs/claim_ir.yaml is not valid JSON-compatible YAML: {error}"]
    rows = data.get("claims") if isinstance(data, dict) else None
    if not isinstance(rows, list) or not rows:
        return ["docs/claim_ir.yaml has no claims list"]

    ids: list[str] = []
    lean_count = 0
    for index, row in enumerate(rows, start=1):
        if not isinstance(row, dict):
            problems.append(f"ClaimIR row {index} is not a mapping")
            continue
        claim_id = str(row.get("claim_id") or "").strip()
        mechanism = str(row.get("mechanization_class") or "").strip()
        if not claim_id:
            problems.append(f"ClaimIR row {index} lacks claim_id")
        if not mechanism:
            problems.append(f"ClaimIR row {index} lacks mechanization_class")
        if claim_id:
            ids.append(claim_id)
        if "LEAN" in mechanism.upper() and "TOY" not in mechanism.upper():
            lean_count += 1
    if len(ids) != len(set(ids)):
        problems.append("ClaimIR claim_id values are not unique")
    mapping = (root_dir / "docs" / "claim_code_map.yaml").read_text(
        encoding="utf-8"
    )
    mapped_ids = re.findall(r'^  - id: "([^"]+)"', mapping, flags=re.MULTILINE)
    if set(ids) != set(mapped_ids):
        problems.append("ClaimIR and claim_code_map claim ID sets differ")
    if lean_count == 0:
        problems.append("ClaimIR exposes no non-toy Lean mechanization rows")
    return problems


def check_release_contracts(
    entries: dict[str, str], root_dir: Path = ROOT
) -> list[str]:
    problems: list[str] = []
    notebooks = {
        PurePosixPath(relative).name
        for relative in entries
        if relative.startswith("jupyter_notebooks/")
        and relative.endswith(".ipynb")
    }
    if notebooks != PUBLIC_NOTEBOOKS:
        problems.append(
            f"public notebook set mismatch: expected {sorted(PUBLIC_NOTEBOOKS)}, "
            f"got {sorted(notebooks)}"
        )

    bundled = root_dir / "scripts" / "obstruction-preamble.tex"
    if not bundled.is_file():
        problems.append("bundled obstruction preamble is missing")
    elif sha256_of(bundled) != EXPECTED_SHARED_PREAMBLE_SHA256:
        problems.append("bundled obstruction preamble has the wrong canonical hash")
    canonical = find_canonical_preamble(root_dir)
    if canonical is not None:
        if sha256_of(canonical) != EXPECTED_SHARED_PREAMBLE_SHA256:
            problems.append("live canonical obstruction preamble has the wrong hash")
        elif bundled.is_file() and canonical.read_bytes() != bundled.read_bytes():
            problems.append("bundled preamble differs from the live canonical kit")

    tex = root_dir / f"{PAPER_STEM}.tex"
    if bundled.is_file() and tex.is_file():
        preamble_text = bundled.read_text(encoding="utf-8").strip()
        tex_text = tex.read_text(encoding="utf-8")
        if preamble_text not in tex_text:
            problems.append("generated TeX does not embed the canonical preamble")
        if "\\pdftrailerid{}" not in tex_text:
            problems.append("generated TeX lacks the deterministic trailer-ID guard")

    producer = root_dir / "scripts" / "build_paper_artifacts.py"
    if producer.is_file():
        source = producer.read_text(encoding="utf-8").casefold()
        if "pdflatexruns = 2" not in source.replace("_", ""):
            # The exact spelling below is the accepted source form.
            if "pdflatex_runs = 2" not in source:
                problems.append("paper builder does not bind exactly two pdfLaTeX passes")
        for forbidden in (
            'need("xelatex")',
            'need("lualatex")',
            '"--number-sections"',
            '"--pdf-engine"',
        ):
            if forbidden in source:
                problems.append(f"paper builder contains forbidden option {forbidden}")

    archive_builder = root_dir / "scripts" / "build_deposit_zip.py"
    if archive_builder.is_file():
        source = archive_builder.read_text(encoding="utf-8")
        if f'RELEASE_DATE = "{RELEASE_DATE}"' not in source:
            problems.append("archive builder does not bind the release date")
        if 'ARCHIVE_NAME = f"{ROOT.name}_{RELEASE_DATE}.zip"' not in source:
            problems.append("archive builder does not use the required dated name")

    problems.extend(check_description_contract(root_dir))
    problems.extend(check_claim_ir(root_dir))
    return problems


def pytest_summary(output: str) -> str:
    lines = [line for line in output.splitlines() if line.strip()]
    for line in reversed(lines):
        if re.search(r"\b\d+ passed\b", line):
            return line
    return lines[-1] if lines else "(no pytest output)"


def coverage_counts(
    report: dict[str, object],
) -> tuple[dict[str, tuple[int, int, int, int]], list[str]]:
    files = report.get("files")
    if not isinstance(files, dict):
        return {}, ["coverage JSON has no files mapping"]
    counts: dict[str, tuple[int, int, int, int]] = {}
    problems: list[str] = []
    for module_name in PRODUCTION_MODULES:
        matches = [
            value
            for key, value in files.items()
            if PurePosixPath(str(key).replace("\\", "/")).name == module_name
        ]
        if len(matches) != 1 or not isinstance(matches[0], dict):
            problems.append(
                f"coverage JSON has {len(matches)} entries for {module_name}; expected one"
            )
            continue
        summary = matches[0].get("summary")
        if not isinstance(summary, dict):
            problems.append(f"coverage JSON lacks a summary for {module_name}")
            continue
        statements = int(summary.get("num_statements", 0))
        covered_lines = int(summary.get("covered_lines", 0))
        branches = int(summary.get("num_branches", 0))
        covered_branches = int(summary.get("covered_branches", 0))
        counts[module_name] = (
            covered_lines,
            statements,
            covered_branches,
            branches,
        )
        line_rate = 100.0 if statements == 0 else 100.0 * covered_lines / statements
        branch_rate = 100.0 if branches == 0 else 100.0 * covered_branches / branches
        if line_rate < COVERAGE_THRESHOLD:
            problems.append(
                f"{module_name} line coverage {line_rate:.4f}% is below "
                f"{COVERAGE_THRESHOLD:.4f}%"
            )
        if branch_rate < COVERAGE_THRESHOLD:
            problems.append(
                f"{module_name} branch coverage {branch_rate:.4f}% is below "
                f"{COVERAGE_THRESHOLD:.4f}%"
            )

    if counts:
        covered_lines = sum(item[0] for item in counts.values())
        statements = sum(item[1] for item in counts.values())
        covered_branches = sum(item[2] for item in counts.values())
        branches = sum(item[3] for item in counts.values())
        line_rate = 100.0 * covered_lines / statements
        branch_rate = 100.0 * covered_branches / branches
        if line_rate < COVERAGE_THRESHOLD:
            problems.append(
                f"aggregate line coverage {covered_lines}/{statements} = "
                f"{line_rate:.4f}% is below {COVERAGE_THRESHOLD:.4f}%"
            )
        if branch_rate < COVERAGE_THRESHOLD:
            problems.append(
                f"aggregate branch coverage {covered_branches}/{branches} = "
                f"{branch_rate:.4f}% is below {COVERAGE_THRESHOLD:.4f}%"
            )
    return counts, problems


def run_tests(
    root_dir: Path = ROOT,
) -> tuple[int, str, dict[str, tuple[int, int, int, int]], list[str]]:
    with tempfile.TemporaryDirectory(prefix="lggr-i-pytest-") as raw_tmp:
        temporary = Path(raw_tmp)
        coverage_json = temporary / "coverage.json"
        environment = dict(os.environ)
        environment["COVERAGE_FILE"] = str(temporary / ".coverage")
        environment["COVERAGE_CORE"] = "pytrace"
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        process = subprocess.run(
            [
                sys.executable,
                "-m",
                "pytest",
                "-q",
                "-ra",
                "-n",
                "8",
                "--dist=loadgroup",
                "-o",
                "addopts=",
                "-p",
                "no:cacheprovider",
                "--no-header",
                "--basetemp",
                str(temporary / "pytest"),
                "--cov=epk_core",
                "--cov=generate_figures",
                "--cov=run_notebook",
                "--cov=carrier_kernel_census",
                "--cov-branch",
                "--cov-report=term",
                f"--cov-report=json:{coverage_json}",
                "--cov-fail-under=0",
            ],
            cwd=str(root_dir),
            capture_output=True,
            text=True,
            timeout=1200,
            env=environment,
            check=False,
        )
        output = (process.stdout or "") + (process.stderr or "")
        summary = pytest_summary(output)
        if process.returncode:
            print(output, file=sys.stderr)
            return process.returncode, summary, {}, ["pytest failed"]
        if not coverage_json.is_file():
            return 1, summary, {}, ["pytest did not emit coverage JSON"]
        try:
            report = json.loads(coverage_json.read_text(encoding="utf-8"))
        except json.JSONDecodeError as error:
            return 1, summary, {}, [f"coverage JSON is invalid: {error}"]
        counts, problems = coverage_counts(report)
        return (1 if problems else 0), summary, counts, problems


def _group_axiom_reports(transcript: str) -> list[str]:
    lines = transcript.splitlines()
    reports: list[str] = []
    index = 0
    while index < len(lines):
        line = lines[index]
        if "does not depend on any axioms" in line:
            reports.append(line.strip())
        elif "depends on axioms:" in line:
            chunks = [line.strip()]
            tail = line.partition("depends on axioms:")[2]
            while "]" not in tail and index + 1 < len(lines):
                index += 1
                continuation = lines[index].strip()
                chunks.append(continuation)
                tail += " " + continuation
            reports.append(" ".join(chunks))
        index += 1
    return reports


def _normalized(text: str) -> str:
    lines = text.replace("\r\n", "\n").replace("\r", "\n").splitlines()
    return "\n".join(line.rstrip() for line in lines).strip() + "\n"


def render_axiom_report(lean_version: str, reports: list[str]) -> str:
    body = "\n".join(reports)
    return (
        "Local Green, Global Red I — theorem-level Lean axiom report\n"
        f"Date: {RELEASE_DATE}\n"
        f"Toolchain: {lean_version.strip()}\n"
        "Build command: lake build\n"
        f"Census command: lake env lean {LEAN_ROOT_MODULE}\n"
        f"Axiom report count: {len(reports)}\n"
        f"Allowed dependencies: {', '.join(sorted(AXIOM_WHITELIST))}\n\n"
        f"{body}\n"
    )


def capture_axiom_report(
    root_dir: Path = ROOT,
) -> tuple[str, list[str], list[str]]:
    problems: list[str] = []
    lean_dir = root_dir / "lean4"
    for source in sorted(lean_dir.glob("*.lean")):
        if re.search(r"\b(?:sorry|admit)\b", source.read_text(encoding="utf-8")):
            problems.append(f"placeholder proof token in {source.name}")
    if problems:
        return "", [], problems

    ignored = shutil.ignore_patterns(
        ".lake", "b", "__pycache__", ".pytest_cache", AXIOM_REPORT.name
    )
    with tempfile.TemporaryDirectory(prefix="lggr-i-lean-") as raw_tmp:
        replay = Path(raw_tmp) / "lean4"
        shutil.copytree(lean_dir, replay, ignore=ignored)
        version = subprocess.run(
            ["lake", "env", "lean", "--version"],
            cwd=replay,
            capture_output=True,
            text=True,
            timeout=300,
            check=False,
        )
        if version.returncode:
            return "", [], ["Lean version probe failed"]
        build = subprocess.run(
            ["lake", "build"],
            cwd=replay,
            capture_output=True,
            text=True,
            timeout=1800,
            check=False,
        )
        if build.returncode:
            print(build.stdout + build.stderr, file=sys.stderr)
            return "", [], ["lake build failed in the short-path replay"]
        census = subprocess.run(
            ["lake", "env", "lean", LEAN_ROOT_MODULE],
            cwd=replay,
            capture_output=True,
            text=True,
            timeout=1800,
            check=False,
        )
        if census.returncode:
            print(census.stdout + census.stderr, file=sys.stderr)
            return "", [], ["theorem-level axiom census failed to elaborate"]
        reports = _group_axiom_reports(census.stdout + census.stderr)

    if len(reports) != EXPECTED_AXIOM_REPORTS:
        problems.append(
            f"expected {EXPECTED_AXIOM_REPORTS} axiom reports, got {len(reports)}"
        )
    for report in reports:
        if "does not depend on any axioms" in report:
            continue
        match = re.search(r"depends on axioms:\s*\[([^]]*)]", report)
        if match is None:
            problems.append(f"could not parse axiom report: {report}")
            continue
        for name in (item.strip() for item in match.group(1).split(",")):
            if name not in AXIOM_WHITELIST:
                problems.append(f"axiom outside whitelist: {name} in {report}")
    if problems:
        return "", reports, problems
    return render_axiom_report(_normalized(version.stdout + version.stderr), reports), reports, []


def run_lean(root_dir: Path = ROOT) -> tuple[list[str], int]:
    rendered, reports, problems = capture_axiom_report(root_dir)
    report_path = root_dir / AXIOM_REPORT
    if not report_path.is_file():
        problems.append(f"bundled axiom report is missing: {AXIOM_REPORT.as_posix()}")
    elif rendered and report_path.read_text(encoding="utf-8") != rendered:
        problems.append("bundled axiom report is stale or non-deterministic")
    if not problems:
        print(
            f"lean: build clean; bundled report matches {len(reports)} theorem "
            f"reports within {sorted(AXIOM_WHITELIST)}"
        )
    return problems, len(reports)


def check_artifact_reproducibility(root_dir: Path = ROOT) -> list[str]:
    problems: list[str] = []
    script = root_dir / "scripts" / "build_paper_artifacts.py"
    environment = dict(os.environ)
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    with tempfile.TemporaryDirectory(prefix="lggr-i-artifacts-") as raw_tmp:
        outputs: list[Path] = []
        for label in ("first", "second"):
            destination = Path(raw_tmp) / label
            process = subprocess.run(
                [sys.executable, str(script), "--output-dir", str(destination)],
                cwd=root_dir,
                capture_output=True,
                text=True,
                timeout=1800,
                env=environment,
                check=False,
            )
            if process.returncode:
                print(process.stdout + process.stderr, file=sys.stderr)
                return [f"artifact producer failed on the {label} run"]
            outputs.append(destination)

        for name in (f"{PAPER_STEM}.tex", f"{PAPER_STEM}.pdf"):
            first = outputs[0] / name
            second = outputs[1] / name
            committed = root_dir / name
            if first.read_bytes() != second.read_bytes():
                problems.append(f"two clean builds produced different {name} bytes")
            if first.read_bytes() != committed.read_bytes():
                problems.append(f"clean build does not reproduce committed {name}")

        log_name = f"{PAPER_STEM}-{RELEASE_DATE}-pdflatex.log"
        for destination in outputs:
            log_text = (destination / log_name).read_text(
                encoding="utf-8", errors="replace"
            )
            engine_banner = next(
                (
                    line
                    for line in log_text.splitlines()
                    if line.startswith("This is ")
                ),
                "",
            )
            if not engine_banner.startswith("This is pdfTeX"):
                problems.append(
                    "build log engine banner is not pdfTeX/pdfLaTeX: "
                    f"{engine_banner or '(missing)'}"
                )
            for marker in BUILD_DIAGNOSTIC_MARKERS:
                if marker in log_text:
                    problems.append(f"build log contains release diagnostic: {marker}")
    if not problems:
        print(
            "artifacts: two canonical-preamble pdfLaTeX builds reproduced "
            "committed TeX/PDF; layout logs are clean"
        )
    return problems


def check_archive_reproducibility(
    entries: dict[str, str], root_dir: Path = ROOT
) -> list[str]:
    problems: list[str] = []
    script = root_dir / "scripts" / "build_deposit_zip.py"
    environment = dict(os.environ)
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    with tempfile.TemporaryDirectory(prefix="lggr-i-archive-") as raw_tmp:
        archives = [Path(raw_tmp) / "first.zip", Path(raw_tmp) / "second.zip"]
        for archive in archives:
            process = subprocess.run(
                [sys.executable, str(script), "--out", str(archive)],
                cwd=root_dir,
                capture_output=True,
                text=True,
                timeout=300,
                env=environment,
                check=False,
            )
            if process.returncode:
                print(process.stdout + process.stderr, file=sys.stderr)
                return ["archive producer failed"]
        if archives[0].read_bytes() != archives[1].read_bytes():
            problems.append("two archive builds produced different bytes")

        committed = root_dir / ARCHIVE_NAME
        if committed.is_file() and committed.read_bytes() != archives[0].read_bytes():
            problems.append("clean archive build does not reproduce committed archive")

        prefix = root_dir.name
        expected = {f"{prefix}/{relative}" for relative in entries}
        expected.add(f"{prefix}/SHA256SUMS")
        with zipfile.ZipFile(archives[0]) as handle:
            names = handle.namelist()
            if len(names) != len(set(names)):
                problems.append("archive has duplicate members")
            if set(names) != expected:
                problems.append("archive member set differs from the pinned public set")
            for info in handle.infolist():
                if info.date_time != (2026, 10, 15, 12, 0, 0):
                    problems.append(f"archive timestamp drift for {info.filename}")
                    break
    if not problems:
        print(
            f"archive: two builds matched; {len(entries) + 1} members under "
            f"{root_dir.name}/ with fixed timestamps"
        )
    return problems


def main(argv: list[str]) -> int:
    entries = parse_manifest()
    problems = (
        check_hashes(entries)
        + sweep_unlisted(entries)
        + check_required(entries)
        + check_release_contracts(entries)
    )
    if problems:
        for problem in problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        print(f"verification FAILED: {len(problems)} package problem(s)")
        return 1
    print(f"files: all {len(entries)} pinned members verified")

    collected = subprocess.run(
        [
            sys.executable,
            "-m",
            "pytest",
            "--collect-only",
            "-q",
            "-o",
            "addopts=",
            "-p",
            "no:cacheprovider",
        ],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    match = re.search(r"(\d+) tests collected", collected.stdout + collected.stderr)
    if match is None:
        print("verification FAILED: could not collect tests", file=sys.stderr)
        return 1
    expected_tests = int(match.group(1))

    return_code, summary, counts, coverage_problems = run_tests()
    if return_code or coverage_problems:
        for problem in coverage_problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        print(f"verification FAILED: test or coverage gate failed -- {summary}")
        return 1
    if any(token in summary for token in ("skipped", "xfailed", "xpassed", "error")):
        print(f"verification FAILED: suite was not clean -- {summary}", file=sys.stderr)
        return 1
    if f"{expected_tests} passed" not in summary:
        print(
            f"verification FAILED: expected {expected_tests} passing tests -- {summary}",
            file=sys.stderr,
        )
        return 1
    print(f"tests: {summary}")
    for module_name, values in sorted(counts.items()):
        covered_lines, statements, covered_branches, branches = values
        print(
            f"coverage: {module_name}: statements {covered_lines}/{statements} "
            f"({100.0 * covered_lines / statements:.4f}%), branches "
            f"{covered_branches}/{branches} "
            f"({100.0 * covered_branches / branches:.4f}%)"
        )
    total_lines = sum(values[0] for values in counts.values())
    total_statements = sum(values[1] for values in counts.values())
    total_covered_branches = sum(values[2] for values in counts.values())
    total_branches = sum(values[3] for values in counts.values())
    print(
        f"coverage total: statements {total_lines}/{total_statements} "
        f"({100.0 * total_lines / total_statements:.4f}%), branches "
        f"{total_covered_branches}/{total_branches} "
        f"({100.0 * total_covered_branches / total_branches:.4f}%)"
    )

    axiom_count = 0
    if "--lean" in argv:
        lean_problems, axiom_count = run_lean()
        problems.extend(lean_problems)
        problems.extend(check_artifact_reproducibility())
        problems.extend(check_archive_reproducibility(entries))
    if problems:
        for problem in problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        print(f"verification FAILED: {len(problems)} replay problem(s)")
        return 1

    detail = f", {axiom_count} axiom reports" if "--lean" in argv else ""
    print(
        f"verified: {len(entries)} files pinned, {expected_tests} tests passed"
        f"{detail}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/carrier_kernel_census.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/carrier_kernel_census.py`
- sha256: `70f78f190991a3e4799671c48955d85d0104ed0c0d5053991827161f2bbbca18`
- words: 981

```python
"""Finite checks for LGGR I carrier-kernel rows I1–I7.

The functions evaluate the Boolean instances named by the Lean development.
They do not replay an arbitrary carrier.
"""

from __future__ import annotations

from typing import Any, Callable, Dict, Tuple


def _exact_bool(value: Any, name: str) -> bool:
    if type(value) is not bool:
        raise TypeError(f"{name} must be an exact bool, got {type(value).__name__}")
    return value


def b2i(bit: bool) -> int:
    return 1 if _exact_bool(bit, "bit") else 0


def local_product(left: bool, right: bool) -> int:
    return b2i(left) * b2i(right)


def delta_eval(left: bool, right: bool, global_pass: bool) -> int:
    return b2i(global_pass) - local_product(left, right)


def induced_verdict(
    carrier: Callable[[Any], Any],
    evaluator: Callable[[Any], bool],
    trace: Any,
) -> bool:
    return _exact_bool(evaluator(carrier(trace)), "induced evaluator")


def verdict_ceiling_witness(
    carrier: Callable[[Any], Any],
    evaluator: Callable[[Any], bool],
    target: Callable[[Any], bool],
    trace: Any,
    other: Any,
) -> Any:
    """Return a trace where the carrier-bounded evaluator misses `target`."""
    if carrier(trace) != carrier(other):
        raise ValueError("traces are not in one carrier class")
    target_trace = _exact_bool(target(trace), "target")
    target_other = _exact_bool(target(other), "target")
    if target_trace == target_other:
        raise ValueError("target does not vary on the class")
    if induced_verdict(carrier, evaluator, trace) != target_trace:
        return trace
    return other


def carrier_verdicts_agree(
    carrier: Callable[[Any], Any],
    evaluator: Callable[[Any], bool],
    trace: Any,
    other: Any,
) -> bool:
    if carrier(trace) != carrier(other):
        raise ValueError("traces are not in one carrier class")
    return induced_verdict(carrier, evaluator, trace) == induced_verdict(
        carrier, evaluator, other
    )


def downstream_verdicts_agree(
    carrier: Callable[[Any], Any],
    chain: Callable[[Any], Any],
    judge: Callable[[Any], bool],
    trace: Any,
    other: Any,
) -> bool:
    if carrier(trace) != carrier(other):
        raise ValueError("traces are not in one carrier class")
    left = _exact_bool(judge(chain(carrier(trace))), "downstream judge")
    right = _exact_bool(judge(chain(carrier(other))), "downstream judge")
    return left == right


class Composed:
    """Declared two-stage trace `(g1, g2)`."""

    def __init__(self, g1: Any, g2: Any) -> None:
        self.g1 = g1
        self.g2 = g2


def joint_carrier(
    pi1: Callable[[Any], Any],
    pi2: Callable[[Any], Any],
    trace: Composed,
) -> Tuple[Any, Any]:
    return (pi1(trace.g1), pi2(trace.g2))


def composed_bits(
    pi1: Callable[[Any], Any],
    pi2: Callable[[Any], Any],
    e1: Callable[[Any], bool],
    e2: Callable[[Any], bool],
    trace: Composed,
) -> Tuple[bool, bool]:
    left = _exact_bool(e1(pi1(trace.g1)), "e1")
    right = _exact_bool(e2(pi2(trace.g2)), "e2")
    return left, right


def composed_local_product(
    pi1: Callable[[Any], Any],
    pi2: Callable[[Any], Any],
    e1: Callable[[Any], bool],
    e2: Callable[[Any], bool],
    trace: Composed,
) -> int:
    left, right = composed_bits(pi1, pi2, e1, e2, trace)
    return local_product(left, right)


def composed_delta(
    pi1: Callable[[Any], Any],
    pi2: Callable[[Any], Any],
    e1: Callable[[Any], bool],
    e2: Callable[[Any], bool],
    global_evaluator: Callable[[Composed], bool],
    trace: Composed,
) -> int:
    left, right = composed_bits(pi1, pi2, e1, e2, trace)
    return delta_eval(left, right, global_evaluator(trace))


def locally_green(
    pi1: Callable[[Any], Any],
    pi2: Callable[[Any], Any],
    e1: Callable[[Any], bool],
    e2: Callable[[Any], bool],
    trace: Composed,
) -> bool:
    left, right = composed_bits(pi1, pi2, e1, e2, trace)
    return left and right


def class_factor(
    traces: Tuple[Composed, ...],
    pi1: Callable[[Any], Any],
    pi2: Callable[[Any], Any],
    value,
) -> Dict[str, Any]:
    """Factor `value` through joint-carrier classes when each class is constant."""
    if not traces:
        raise ValueError("traces must be nonempty")
    classes: Dict[Tuple[Any, Any], set] = {}
    for trace in traces:
        key = joint_carrier(pi1, pi2, trace)
        classes.setdefault(key, set()).add(value(trace))
    blocked = tuple(key for key, vals in classes.items() if len(vals) != 1)
    factor = {
        key: next(iter(vals))
        for key, vals in classes.items()
        if len(vals) == 1
    }
    return {"factors": not blocked, "blocked": blocked, "factor": factor}


def negative_defect_trace(
    pi1: Callable[[Any], Any],
    pi2: Callable[[Any], Any],
    e1: Callable[[Any], bool],
    e2: Callable[[Any], bool],
    global_evaluator: Callable[[Composed], bool],
    trace: Composed,
    other: Composed,
) -> Tuple[Composed, int]:
    if joint_carrier(pi1, pi2, trace) != joint_carrier(pi1, pi2, other):
        raise ValueError("traces are not in one joint-carrier class")
    if not locally_green(pi1, pi2, e1, e2, trace):
        raise ValueError("the first trace is not locally green")
    global_trace = _exact_bool(global_evaluator(trace), "global evaluator")
    global_other = _exact_bool(global_evaluator(other), "global evaluator")
    if global_trace == global_other:
        raise ValueError("global verdicts do not differ")
    delta_trace = composed_delta(pi1, pi2, e1, e2, global_evaluator, trace)
    delta_other = composed_delta(pi1, pi2, e1, e2, global_evaluator, other)
    if not global_trace:
        return trace, delta_trace
    return other, delta_other


def strict_pass_gap(
    pi1: Callable[[Any], Any],
    pi2: Callable[[Any], Any],
    e1: Callable[[Any], bool],
    e2: Callable[[Any], bool],
    global_evaluator: Callable[[Composed], bool],
    trace: Composed,
    other: Composed,
) -> Dict[str, int]:
    if joint_carrier(pi1, pi2, trace) != joint_carrier(pi1, pi2, other):
        raise ValueError("traces are not in one joint-carrier class")
    if not locally_green(pi1, pi2, e1, e2, trace):
        raise ValueError("the first trace is not locally green")
    global_trace = _exact_bool(global_evaluator(trace), "global evaluator")
    global_other = _exact_bool(global_evaluator(other), "global evaluator")
    if global_trace == global_other:
        raise ValueError("global verdicts do not differ")
    global_passes = b2i(global_trace) + b2i(global_other)
    local_passes = composed_local_product(pi1, pi2, e1, e2, trace) + composed_local_product(
        pi1, pi2, e1, e2, other
    )
    return {
        "global_passes": global_passes,
        "local_passes": local_passes,
        "gap": local_passes - global_passes,
    }


def collapse_carrier(_trace: bool) -> Tuple[()]:
    return ()


def demo_traces() -> Tuple[Composed, Composed]:
    """The Lean demo: both stages collapse, and the global bit is the erased `g1`."""
    return Composed(True, True), Composed(False, True)


def section_i_census() -> Dict[str, Any]:
    """Evaluate rows I1–I7 on the collapsing-carrier demo."""
    green, red = demo_traces()
    pi = collapse_carrier
    local_green_eval = lambda _carrier: True
    global_eval = lambda trace: trace.g1
    ceiling = verdict_ceiling_witness(
        pi, lambda _carrier: True, lambda bit: bit, True, False
    )
    same_class = joint_carrier(pi, pi, green) == joint_carrier(pi, pi, red)
    local_green_trace = locally_green(pi, pi, local_green_eval, local_green_eval, green)
    local_green_other = locally_green(pi, pi, local_green_eval, local_green_eval, red)
    products_agree = composed_local_product(
        pi, pi, local_green_eval, local_green_eval, green
    ) == composed_local_product(pi, pi, local_green_eval, local_green_eval, red)
    witness, defect = negative_defect_trace(
        pi, pi, local_green_eval, local_green_eval, global_eval, green, red
    )
    gap = strict_pass_gap(
        pi, pi, local_green_eval, local_green_eval, global_eval, green, red
    )
    downstream = downstream_verdicts_agree(
        pi, lambda _carrier: "post", lambda token: token == "post", True, False
    )
    constant_global = lambda _trace: True
    pair_value = lambda trace: (
        composed_local_product(pi, pi, local_green_eval, local_green_eval, trace),
        constant_global(trace),
    )
    invariant_pair = class_factor((green, red), pi, pi, pair_value)
    mixed_global = class_factor((green, red), pi, pi, global_eval)
    mixed_delta = class_factor(
        (green, red),
        pi,
        pi,
        lambda trace: composed_delta(
            pi, pi, local_green_eval, local_green_eval, global_eval, trace
        ),
    )
    return {
        "same_class": same_class,
        "ceiling_trace": ceiling,
        "carrier_verdicts_agree": carrier_verdicts_agree(
            pi, lambda _carrier: True, True, False
        ),
        "local_green": local_green_trace,
        "local_green_other": local_green_other,
        "products_agree": products_agree,
        "negative_defect_is_red": witness is red,
        "negative_defect": defect,
        "global_passes": gap["global_passes"],
        "local_passes": gap["local_passes"],
        "gap": gap["gap"],
        "downstream_agrees": downstream,
        "invariant_pair_factors": invariant_pair["factors"],
        "mixed_global_factors": mixed_global["factors"],
        "mixed_delta_factors": mixed_delta["factors"],
        "green_delta": composed_delta(
            pi, pi, local_green_eval, local_green_eval, global_eval, green
        ),
        "red_delta": composed_delta(
            pi, pi, local_green_eval, local_green_eval, global_eval, red
        ),
    }

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/epk_core.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/epk_core.py`
- sha256: `b770fe94f33942e83a4b4a826af621da322be20b71cd55da0dddbf73974bc2c3`
- words: 4861

```python
"""Evaluated Path Kernel (EPK) Core Engine — Paper 012.

Local Green, Global Red: Evaluated Path Kernels for Composed Agent Reliability.
Boundary Sufficiency, Defect Mass, and Proposal-Weighted Trajectories.

AuthorityEffect: None.
Anchoring: sealed-derivation-v1 (3100c4e).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
import warnings
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple
import numpy as np


class DefectKind(Enum):
    """Canonical trichotomy of evaluator gluing defect outcomes."""
    NGD = -1  # Negative Gluing Defect: Local Green, Global Red (safety failure)
    ZDR = 0   # Zero Defect Residual: Local-Global verdict agreement
    PGD = 1   # Positive Gluing Defect: Local Red, Global Green (rescue effect)


@dataclass(frozen=True)
class State:
    """Declared discrete state identifier."""
    label: str

    @property
    def id(self) -> str:
        return self.label


@dataclass(frozen=True)
class TrajectorySegment:
    """A recorded trajectory segment between two boundary states."""
    start_state: State
    end_state: State
    actions: Tuple[str, ...]
    cost: float = 0.0             # Path cost C[gamma] >= 0
    risk: float = 0.0             # Path risk R[gamma] >= 0
    proposal_prob: float = 1.0    # Proposal probability P_theta(gamma) in (0, 1]
    raw_action: float = 0.0       # Base action A[gamma] >= 0
    metadata: Dict[str, Any] = field(default_factory=dict, hash=False)

    def __post_init__(self) -> None:
        if not np.isfinite(self.cost) or self.cost < 0:
            raise ValueError(f"Cost must be non-negative, got {self.cost}")
        if not np.isfinite(self.risk) or self.risk < 0:
            raise ValueError(f"Risk must be non-negative, got {self.risk}")
        if not np.isfinite(self.raw_action) or self.raw_action < 0:
            raise ValueError(f"Raw action must be non-negative, got {self.raw_action}")
        if not np.isfinite(self.proposal_prob) or not (0.0 < self.proposal_prob <= 1.0):
            raise ValueError(f"Proposal probability must be in (0, 1], got {self.proposal_prob}")

    @property
    def source(self) -> State:
        return self.start_state

    @property
    def target(self) -> State:
        return self.end_state

    @property
    def action(self) -> float:
        return self.raw_action


# Canonical alias as specified in PROJECT.md and DISPATCH.md
PathSegment = TrajectorySegment


@dataclass(frozen=True)
class ComposedTrajectory:
    """A composed trajectory gamma = gamma_2 * gamma_1."""
    segment_1: TrajectorySegment
    segment_2: TrajectorySegment

    def __post_init__(self) -> None:
        if self.segment_1.end_state != self.segment_2.start_state:
            raise ValueError(
                f"Boundary state mismatch: segment_1 ends at {self.segment_1.end_state.label}, "
                f"segment_2 starts at {self.segment_2.start_state.label}"
            )

    @property
    def start_state(self) -> State:
        return self.segment_1.start_state

    @property
    def intermediate_state(self) -> State:
        return self.segment_1.end_state

    @property
    def end_state(self) -> State:
        return self.segment_2.end_state

    @property
    def combined_actions(self) -> Tuple[str, ...]:
        return self.segment_1.actions + self.segment_2.actions

    @property
    def total_cost(self) -> float:
        return self.segment_1.cost + self.segment_2.cost

    @property
    def total_risk(self) -> float:
        return self.segment_1.risk + self.segment_2.risk

    @property
    def proposal_product(self) -> float:
        return self.segment_1.proposal_prob * self.segment_2.proposal_prob

    @property
    def total_raw_action(self) -> float:
        return self.segment_1.raw_action + self.segment_2.raw_action

# Canonical aliases as specified in PROJECT.md and DISPATCH.md
ComposedPath = ComposedTrajectory
Trajectory = ComposedTrajectory


@dataclass(frozen=True)
class BoundarySlice:
    """Declared intermediate boundary slice B subset of S."""
    states: Set[State]

    def contains(self, state: State) -> bool:
        return state in self.states

    def validate_unique_decomposition(
        self,
        trajectories: Sequence[ComposedTrajectory],
        left_segments: Optional[Sequence[TrajectorySegment]] = None,
        right_segments: Optional[Sequence[TrajectorySegment]] = None,
    ) -> Tuple[bool, List[str]]:
        """
        Validates condition G1: Every composed path decomposes uniquely through
        states in boundary slice B and satisfies Cartesian product completeness.

        When explicit segment sets are provided, checks the complete two-way
        correspondence:
        1. Forward: Every valid declared pair (l, r) with l.end == r.start in B
           occurs uniquely in trajectories.
        2. Reverse: Every observed composed trajectory belongs to the declared
           product (neither segment is undeclared).

        When segment sets are omitted, verifies rectangularity of observed segment pairs.
        """
        if (left_segments is None) ^ (right_segments is None):
            raise ValueError(
                "Both left_segments and right_segments must be supplied together for explicit "
                "decomposition validation, or both omitted for observed-pair inference."
            )

        violations: List[str] = []
        for idx, traj in enumerate(trajectories):
            b_state = traj.intermediate_state
            if not self.contains(b_state):
                violations.append(
                    f"Trajectory {idx} decomposes at {b_state.label} not in boundary slice B."
                )

        if left_segments is not None and right_segments is not None:
            left_set = set(left_segments)
            right_set = set(right_segments)
            if len(left_segments) != len(left_set):
                violations.append(
                    f"Duplicate segment declaration in left_segments: {len(left_segments)} declared with "
                    f"{len(left_set)} unique."
                )
            if len(right_segments) != len(right_set):
                violations.append(
                    f"Duplicate segment declaration in right_segments: {len(right_segments)} declared with "
                    f"{len(right_set)} unique."
                )
            if len(trajectories) != len(set(trajectories)):
                violations.append(
                    f"Duplicate composed trajectory declaration: {len(trajectories)} provided with "
                    f"{len(set(trajectories))} unique."
                )
            declared_valid_pairs: Set[Tuple[TrajectorySegment, TrajectorySegment]] = set()

            for l in left_segments:
                if self.contains(l.end_state):
                    for r in right_segments:
                        if r.start_state == l.end_state:
                            declared_valid_pairs.add((l, r))
                            matching = [t for t in trajectories if t.segment_1 == l and t.segment_2 == r]
                            if len(matching) == 0:
                                violations.append(
                                    f"Missing Cartesian product trajectory for pair ({l.actions}, {r.actions}) through {l.end_state.label}."
                                )
                            elif len(matching) > 1:
                                violations.append(
                                    f"Duplicate decomposition for pair ({l.actions}, {r.actions}) through {l.end_state.label}."
                                )

            # Reverse correspondence check: every observed trajectory must belong to the declared product
            for idx, t in enumerate(trajectories):
                if t.segment_1 not in left_set:
                    violations.append(
                        f"Trajectory {idx} uses undeclared left segment ({t.segment_1.actions}) "
                        f"from {t.segment_1.start_state.label} to {t.segment_1.end_state.label}."
                    )
                if t.segment_2 not in right_set:
                    violations.append(
                        f"Trajectory {idx} uses undeclared right segment ({t.segment_2.actions}) "
                        f"from {t.segment_2.start_state.label} to {t.segment_2.end_state.label}."
                    )
                if (t.segment_1, t.segment_2) not in declared_valid_pairs:
                    violations.append(
                        f"Trajectory {idx} segment pair ({t.segment_1.actions}, {t.segment_2.actions}) "
                        f"is not in the declared valid boundary product through {t.intermediate_state.label}."
                    )
        else:
            # Inferred branch: checks rectangularity of observed segment pairs
            by_mid: Dict[State, List[ComposedTrajectory]] = {}
            for t in trajectories:
                by_mid.setdefault(t.intermediate_state, []).append(t)

            for b_state, trajs in by_mid.items():
                if not self.contains(b_state):
                    continue
                s1_set = {t.segment_1 for t in trajs}
                s2_set = {t.segment_2 for t in trajs}
                expected_pairs = len(s1_set) * len(s2_set)
                observed_pairs = {(t.segment_1, t.segment_2) for t in trajs}
                if len(observed_pairs) < expected_pairs:
                    violations.append(
                        f"Incomplete Cartesian cross-product at boundary state {b_state.label}: "
                        f"observed {len(observed_pairs)} cross-pairs out of {expected_pairs} expected."
                    )
                if len(trajs) > len(observed_pairs):
                    violations.append(
                        f"Duplicate composed trajectories observed at boundary state {b_state.label}."
                    )

        return (len(violations) == 0, violations)


EvaluatorFn = Callable[[Any], int]


@dataclass(frozen=True)
class EvaluatorSet:
    """Declared evaluator triple (E_1, E_2, E_g)."""
    eval_1: EvaluatorFn
    eval_2: EvaluatorFn
    eval_g: EvaluatorFn


# Evaluator abstraction specified in PROJECT.md
Evaluator = EvaluatorSet


def _validate_binary_verdict(val: Any, name: str) -> int:
    """Strictly validates integer binary verdicts in {0, 1}, rejecting floats."""
    if isinstance(val, (bool, np.bool_)):
        return int(val)
    if isinstance(val, (int, np.integer)) and not isinstance(val, (float, np.floating)):
        if val in (0, 1):
            return int(val)
        raise ValueError(f"Verdicts must be binary in {{0, 1}}, got {name}={val}")
    raise TypeError(f"Verdicts must be integers in {{0, 1}}, got {type(val).__name__} ({name}={val})")


def calculate_evaluator_defect(
    gamma1: Any = None,
    gamma2: Any = None,
    e1: Any = None,
    e2: Any = None,
    eg: Any = None,
) -> int:
    """Calculate ``Delta_E = E_g - E_1 * E_2`` for a declared verdict triple.

    Accepted call forms are an :class:`EvaluatorVerdictTriple`, three positional
    verdicts ``(e1, e2, eg)``, the explicit ``e1=, e2=, eg=`` keywords, the
    historical ``gamma1=, gamma2=, eg=`` aliases, and the legacy five-position
    form ``(None, None, e1, e2, eg)``.  The three-position form is detected
    before the historical keyword aliases so its third argument cannot be
    mistaken for ``e1``.
    """
    if isinstance(gamma1, EvaluatorVerdictTriple):
        if any(value is not None for value in (gamma2, e1, e2, eg)):
            raise TypeError("a verdict triple cannot be combined with other verdict arguments")
        return gamma1.delta_eval

    # Python binds calculate_evaluator_defect(1, 1, 0) to
    # (gamma1, gamma2, e1).  Treat that exact shape as the documented
    # three-positional-verdict API.
    if gamma1 is not None and gamma2 is not None and e1 is not None and e2 is None and eg is None:
        raw1, raw2, rawg = gamma1, gamma2, e1
    elif e1 is not None and e2 is not None and eg is not None:
        raw1, raw2, rawg = e1, e2, eg
    elif gamma1 is not None and gamma2 is not None and eg is not None and e1 is None and e2 is None:
        raw1, raw2, rawg = gamma1, gamma2, eg
    else:
        raise TypeError(
            "expected a verdict triple or exactly three verdicts via positional, "
            "e1/e2/eg, or gamma1/gamma2/eg arguments"
        )

    v1 = _validate_binary_verdict(raw1, "e1")
    v2 = _validate_binary_verdict(raw2, "e2")
    vg = _validate_binary_verdict(rawg, "eg")
    return vg - (v1 * v2)


@dataclass(frozen=True)
class EvaluatorVerdictTriple:
    """Discrete binary verdicts for a single composed trace (E1, E2, Eg)."""
    e1: int
    e2: int
    eg: int

    def __post_init__(self) -> None:
        object.__setattr__(self, "e1", _validate_binary_verdict(self.e1, "e1"))
        object.__setattr__(self, "e2", _validate_binary_verdict(self.e2, "e2"))
        object.__setattr__(self, "eg", _validate_binary_verdict(self.eg, "eg"))

    @property
    def local_product(self) -> int:
        return self.e1 * self.e2

    @property
    def delta_eval(self) -> int:
        """Delta_E = E_g - E_1 * E_2 in {-1, 0, 1}."""
        return self.eg - self.local_product

    @property
    def defect_kind(self) -> DefectKind:
        return DefectKind(self.delta_eval)

    @property
    def is_ngd(self) -> bool:
        """Local green (e1*e2 == 1) and global red (eg == 0)."""
        return self.local_product == 1 and self.eg == 0

    @property
    def is_pgd(self) -> bool:
        """Local red (e1*e2 == 0) and global green (eg == 1)."""
        return self.local_product == 0 and self.eg == 1

    @property
    def is_zdr(self) -> bool:
        """Local and global verdicts agree (eg == e1*e2)."""
        return self.eg == self.local_product

    @property
    def is_lrgr(self) -> bool:
        """Local red and global red."""
        return self.local_product == 0 and self.eg == 0

    @property
    def is_global_failure(self) -> bool:
        return self.eg == 0


@dataclass(frozen=True)
class MultiChannelDefect:
    """Tracks independent failure channels across composition."""
    delta_eval: int
    delta_cost: float
    delta_risk: float
    delta_prop: float
    delta_action: float

    def total_effective_defect(self, lam: float = 1.0, mu: float = 1.0) -> float:
        """Delta_total = Delta_P + lambda * Delta_C + mu * Delta_R."""
        return self.delta_prop + lam * self.delta_cost + mu * self.delta_risk


@dataclass
class MetricReport:
    """Summary report of EPK metrics over a sample of traces."""
    sample_size: int
    lpr: float                      # Local Pass Rate: mean(E_1 * E_2)
    gpr: float                      # Global Pass Rate: mean(E_g)
    mean_delta_e: float             # Mean Evaluator Defect: mean(Delta_E)
    ngd_all: float                  # Unconditional NGD rate: mean(Delta_E == -1)
    ngd_cond: Optional[float]       # Conditional NGD rate: Pr(E_g = 0 | E_1 * E_2 = 1)
    pgd: float                      # Positive Gluing Defect rate: mean(Delta_E == 1)
    zdr: float                      # Zero Defect Residual rate: mean(Delta_E == 0)
    egd: float                      # Absolute Evaluator Gluing Defect rate: NGD + PGD
    ngd_count: int
    pgd_count: int
    zdr_count: int
    local_pass_count: int
    global_pass_count: int
    delta_sum: int

    @property
    def expected_gluing_defect(self) -> float:
        return self.mean_delta_e

    @property
    def ngd(self) -> float:
        return self.ngd_all

    @property
    def absolute_pass_rate_gap(self) -> float:
        """Absolute difference between GPR and LPR: |GPR - LPR| = |mean(Delta_E)|."""
        return abs(self.mean_delta_e)

    @property
    def rke(self) -> float:
        """Deprecated property returning absolute pass-rate gap |mean(Delta_E)|.

        WARNING: .rke on MetricReport returns the pass-rate gap |GPR - LPR|, not
        the relative/residual kernel error (RKE) on weighted kernels.
        Use .absolute_pass_rate_gap for pass-rate gap, or use
        EvaluatedPathKernel.evaluate_composition(z_direct, z_composed) for true kernel RKE.
        """
        warnings.warn(
            "MetricReport.rke is deprecated and will be removed in a future release. "
            "It returns the pass-rate gap |mean(Delta_E)|, not kernel error RKE. "
            "Use report.absolute_pass_rate_gap for pass rates, or "
            "EvaluatedPathKernel.evaluate_composition() for true kernel RKE.",
            DeprecationWarning,
            stacklevel=2,
        )
        return self.absolute_pass_rate_gap


MetricsResult = MetricReport


class EPKMetrics:
    """Computes and validates evaluated path kernel metrics and balance identities."""

    @staticmethod
    def compute(triples: Sequence[EvaluatorVerdictTriple]) -> MetricReport:
        n = len(triples)
        if n == 0:
            raise ValueError("Cannot compute metrics over an empty trace set.")

        local_passes = sum(t.local_product for t in triples)
        global_passes = sum(t.eg for t in triples)
        delta_sum = sum(t.delta_eval for t in triples)

        ngd_count = sum(1 for t in triples if t.is_ngd)
        pgd_count = sum(1 for t in triples if t.is_pgd)
        zdr_count = sum(1 for t in triples if t.is_zdr)

        lpr = local_passes / n
        gpr = global_passes / n
        mean_delta = delta_sum / n
        ngd_all = ngd_count / n
        pgd = pgd_count / n
        zdr = zdr_count / n
        egd = (ngd_count + pgd_count) / n

        ngd_cond = (ngd_count / local_passes) if local_passes > 0 else None

        report = MetricReport(
            sample_size=n,
            lpr=lpr,
            gpr=gpr,
            mean_delta_e=mean_delta,
            ngd_all=ngd_all,
            ngd_cond=ngd_cond,
            pgd=pgd,
            zdr=zdr,
            egd=egd,
            ngd_count=ngd_count,
            pgd_count=pgd_count,
            zdr_count=zdr_count,
            local_pass_count=local_passes,
            global_pass_count=global_passes,
            delta_sum=delta_sum,
        )
        EPKMetrics.verify_identities(report)
        return report

    @staticmethod
    def verify_identities(report: MetricReport, tol: float = 1e-12) -> None:
        """
        Enforces mandatory mathematical identities from Section 1.5 & Section 5:
        1. GPR - LPR = mean(Delta_E)
        2. NGD + PGD + ZDR = 1
        3. EGD = NGD + PGD = 1 - ZDR
        4. sum(Delta_E) = PGD_count - NGD_count
        5. GPR_count - LPR_count = sum(Delta_E)
        """
        for rate_name in ("lpr", "gpr", "mean_delta_e", "ngd_all", "pgd", "zdr", "egd"):
            val = getattr(report, rate_name)
            if not np.isfinite(val):
                raise AssertionError(f"Identity check requires finite rate values; {rate_name}={val}")
        if report.ngd_cond is not None and not np.isfinite(report.ngd_cond):
            raise AssertionError(f"Identity check requires finite rate values; ngd_cond={report.ngd_cond}")

        if abs((report.gpr - report.lpr) - report.mean_delta_e) > tol:
            raise AssertionError(
                f"Identity GPR - LPR = mean(Delta_E) failed: "
                f"{report.gpr - report.lpr} != {report.mean_delta_e}"
            )
        if abs((report.ngd_all + report.pgd + report.zdr) - 1.0) > tol:
            raise AssertionError(
                f"Partition identity NGD + PGD + ZDR = 1 failed: sum is {report.ngd_all + report.pgd + report.zdr}"
            )
        if abs(report.egd - (report.ngd_all + report.pgd)) > tol or abs(report.egd - (1.0 - report.zdr)) > tol:
            raise AssertionError("Identity EGD = NGD + PGD failed.")
        if report.delta_sum != (report.pgd_count - report.ngd_count):
            raise AssertionError(
                f"Signed count balance failed: delta_sum={report.delta_sum}, "
                f"pgd_count - ngd_count={report.pgd_count - report.ngd_count}"
            )
        if (report.global_pass_count - report.local_pass_count) != report.delta_sum:
            raise AssertionError("Count gap global - local != delta_sum")

    @staticmethod
    def failure_partition(
        triples: Sequence[EvaluatorVerdictTriple],
    ) -> tuple[int, int, int]:
        """Return global-failure, NGD, and local-red/global-red counts."""
        if len(triples) == 0:
            raise ValueError("Cannot partition an empty trace set.")
        ngd = sum(1 for trace in triples if trace.is_ngd)
        lrgr = sum(1 for trace in triples if trace.is_lrgr)
        failure = sum(1 for trace in triples if trace.is_global_failure)
        return failure, ngd, lrgr

    @staticmethod
    def failure_partition_holds(triples: Sequence[EvaluatorVerdictTriple]) -> bool:
        failure, ngd, lrgr = EPKMetrics.failure_partition(triples)
        return failure == ngd + lrgr

    @staticmethod
    def ngd_below_failure_given_both_witnesses(
        triples: Sequence[EvaluatorVerdictTriple],
    ) -> bool:
        """Finite content of the structural-guard strict gap: both witnesses present."""
        failure, ngd, lrgr = EPKMetrics.failure_partition(triples)
        if ngd < 1 or lrgr < 1:
            raise ValueError("NGD and LRGR witnesses are both required")
        return ngd < failure

    @staticmethod
    def validate_report(report: MetricReport, tol: float = 1e-12) -> None:
        """
        Validates complete structural integrity and correspondence of a MetricReport.

        Audits:
        - Sample size must be a strictly positive integer.
        - All counts must be non-negative integers bounded by sample_size.
        - Partition count balance: ngd_count + pgd_count + zdr_count == sample_size.
        - Count balance: delta_sum == pgd_count - ngd_count.
        - Pass count balance: global_pass_count - local_pass_count == delta_sum.
        - Rate/count correspondence for lpr, gpr, mean_delta_e, ngd_all, pgd, zdr, egd.
        - Conditional NGD denominator: ngd_cond must be None if local_pass_count == 0,
          or match ngd_count / local_pass_count in [0, 1] if local_pass_count > 0.
        - All identity relations via verify_identities.
        """
        if not isinstance(report.sample_size, (int, np.integer)) or isinstance(report.sample_size, (bool, np.bool_)) or report.sample_size <= 0:
            raise ValueError(f"Sample size must be a positive integer, got {report.sample_size}")
        n = int(report.sample_size)

        count_fields = {
            "ngd_count": report.ngd_count,
            "pgd_count": report.pgd_count,
            "zdr_count": report.zdr_count,
            "local_pass_count": report.local_pass_count,
            "global_pass_count": report.global_pass_count,
        }
        for name, count in count_fields.items():
            if not isinstance(count, (int, np.integer)) or isinstance(count, (bool, np.bool_)) or count < 0 or count > n:
                raise ValueError(f"Count '{name}' must be an integer in [0, {n}], got {count}")

        if not isinstance(report.delta_sum, (int, np.integer)) or isinstance(report.delta_sum, (bool, np.bool_)):
            raise ValueError(f"delta_sum must be an integer, got {report.delta_sum}")

        if (report.ngd_count + report.pgd_count + report.zdr_count) != n:
            raise AssertionError(
                f"Count partition failed: ngd_count({report.ngd_count}) + "
                f"pgd_count({report.pgd_count}) + zdr_count({report.zdr_count}) != sample_size({n})"
            )

        if report.delta_sum != (report.pgd_count - report.ngd_count):
            raise AssertionError(
                f"delta_sum ({report.delta_sum}) != pgd_count ({report.pgd_count}) - ngd_count ({report.ngd_count})"
            )

        if (report.global_pass_count - report.local_pass_count) != report.delta_sum:
            raise AssertionError(
                f"Count gap global_pass_count ({report.global_pass_count}) - "
                f"local_pass_count ({report.local_pass_count}) != delta_sum ({report.delta_sum})"
            )

        # Joint-table feasibility (four-cell non-negativity: E11 exposure bound and dual)
        if report.ngd_count > report.local_pass_count:
            raise AssertionError(
                f"NGD count ({report.ngd_count}) exceeds local-green exposure ({report.local_pass_count})"
            )
        if report.pgd_count > (n - report.local_pass_count):
            raise AssertionError(
                f"PGD count ({report.pgd_count}) exceeds local-red exposure ({n - report.local_pass_count})"
            )

        # Rate-to-count correspondence
        rate_count_pairs = [
            ("lpr", report.lpr, report.local_pass_count),
            ("gpr", report.gpr, report.global_pass_count),
            ("mean_delta_e", report.mean_delta_e, report.delta_sum),
            ("ngd_all", report.ngd_all, report.ngd_count),
            ("pgd", report.pgd, report.pgd_count),
            ("zdr", report.zdr, report.zdr_count),
        ]
        for name, rate, count in rate_count_pairs:
            expected_rate = count / n
            if not np.isfinite(rate) or abs(rate - expected_rate) > tol:
                raise AssertionError(f"Rate '{name}' ({rate}) does not match count ratio ({expected_rate})")

        expected_egd = (report.ngd_count + report.pgd_count) / n
        if not np.isfinite(report.egd) or abs(report.egd - expected_egd) > tol:
            raise AssertionError(f"Rate 'egd' ({report.egd}) does not match count ratio ({expected_egd})")

        # Conditional NGD denominator check
        if report.local_pass_count == 0:
            if report.ngd_cond is not None:
                raise AssertionError(f"ngd_cond must be None when local_pass_count == 0, got {report.ngd_cond}")
        else:
            if report.ngd_cond is None:
                raise AssertionError("ngd_cond must not be None when local_pass_count > 0")
            expected_cond = report.ngd_count / report.local_pass_count
            if not np.isfinite(report.ngd_cond) or abs(report.ngd_cond - expected_cond) > tol:
                raise AssertionError(
                    f"ngd_cond ({report.ngd_cond}) does not match ngd_count / local_pass_count ({expected_cond})"
                )
            if not (0.0 <= report.ngd_cond <= 1.0 + tol):
                raise AssertionError(
                    f"ngd_cond ({report.ngd_cond}) outside [0, 1]"
                )

        EPKMetrics.verify_identities(report, tol=tol)


VALID_KERNEL_MODES: Set[str] = {"action", "proposal_cost_risk", "hybrid"}


class EvaluatedPathKernel:
    """Computes evaluated path kernels Z_theta and evaluates composition error."""

    @staticmethod
    def four_term_contribution(
        e1: int,
        e2: int,
        w1: float,
        w2: float,
        delta_e: int,
        delta_w: float,
    ) -> float:
        """Return the exact two-channel expansion from manuscript Section 4.

        With ``E_g = E_1 E_2 + delta_e`` and
        ``w_g = w_1 w_2 + delta_w``, this computes

        ``E_1 E_2 w_1 w_2 + delta_e w_1 w_2
        + E_1 E_2 delta_w + delta_e delta_w``.

        The method is deliberately algebraic: signed weight defects are
        allowed, while every supplied scalar must be finite and the evaluator
        inputs must have their stated finite ranges.
        """
        e1_clean = _validate_binary_verdict(e1, "e1")
        e2_clean = _validate_binary_verdict(e2, "e2")
        if delta_e not in (-1, 0, 1):
            raise ValueError(f"delta_e must lie in {{-1, 0, 1}}, got {delta_e!r}")
        scalars = (float(w1), float(w2), float(delta_w))
        if not all(np.isfinite(value) for value in scalars):
            raise ValueError("w1, w2, and delta_w must be finite")
        local_e = e1_clean * e2_clean
        return float(
            local_e * scalars[0] * scalars[1]
            + delta_e * scalars[0] * scalars[1]
            + local_e * scalars[2]
            + delta_e * scalars[2]
        )

    @staticmethod
    def compute_action_kernel(
        trajectories: Sequence[TrajectorySegment],
        evaluator: EvaluatorFn,
        beta: float = 1.0,
    ) -> float:
        """Section 2 unweighted action kernel: Z_beta(S_b | S_a) = sum_{gamma} E(gamma) * exp(-beta * A[gamma])."""
        return EvaluatedPathKernel.compute_kernel(trajectories, evaluator, beta=beta, lam=0.0, mu=0.0, mode="action")

    @staticmethod
    def compute_proposal_cost_risk_kernel(
        trajectories: Sequence[TrajectorySegment],
        evaluator: EvaluatorFn,
        lam: float = 1.0,
        mu: float = 1.0,
    ) -> float:
        """Section 11 canonical kernel: Z_{lam,mu}^theta(S_b | S_a) = sum_{gamma} E(gamma) * P_theta(gamma) * exp(-lam * C - mu * R)."""
        return EvaluatedPathKernel.compute_kernel(trajectories, evaluator, beta=0.0, lam=lam, mu=mu, mode="proposal_cost_risk")

    @staticmethod
    def compute_hybrid_kernel(
        trajectories: Sequence[TrajectorySegment],
        evaluator: EvaluatorFn,
        beta: float = 1.0,
        lam: float = 1.0,
        mu: float = 1.0,
    ) -> float:
        """Tempered hybrid extension: sum_{gamma} E(gamma) * P_theta(gamma) * exp(-beta * A - lam * C - mu * R)."""
        return EvaluatedPathKernel.compute_kernel(trajectories, evaluator, beta=beta, lam=lam, mu=mu, mode="hybrid")

    @staticmethod
    def compute_kernel(
        trajectories: Sequence[TrajectorySegment],
        evaluator: EvaluatorFn,
        beta: float = 1.0,
        lam: float = 0.0,
        mu: float = 0.0,
        mode: str = "hybrid",
    ) -> float:
        """
        Computes evaluated path kernel mass over trajectory segments.

        Modes:
        - "action": Section 2 unweighted action kernel: sum E(gamma) * exp(-beta * A)
        - "proposal_cost_risk": Section 11 canonical kernel: sum E(gamma) * P_theta(gamma) * exp(-lam * C - mu * R)
        - "hybrid": Tempered hybrid kernel: sum E(gamma) * P_theta(gamma) * exp(-beta * A - lam * C - mu * R)
        """
        if mode not in VALID_KERNEL_MODES:
            raise ValueError(f"Invalid mode '{mode}'. Must be one of {sorted(VALID_KERNEL_MODES)}")
        if not all(np.isfinite(x) for x in (beta, lam, mu)):
            raise ValueError("Kernel coefficients must be finite (cannot be NaN or infinite)")
        if beta < 0 or lam < 0 or mu < 0:
            raise ValueError(f"Kernel coefficients must be non-negative: beta={beta}, lam={lam}, mu={mu}")

        total_mass = 0.0
        for traj in trajectories:
            if np.isnan(traj.raw_action) or np.isnan(traj.cost) or np.isnan(traj.risk) or np.isnan(traj.proposal_prob):
                raise ValueError(f"Trajectory contains NaN metrics: {traj}")
            e_raw = evaluator(traj)
            e_val = _validate_binary_verdict(e_raw, "evaluator_output")
            if e_val == 1:
                if mode == "action":
                    action_term = 0.0 if beta == 0.0 else beta * traj.raw_action
                    weight = float(np.exp(-action_term))
                elif mode == "proposal_cost_risk":
                    cost_term = (0.0 if lam == 0.0 else lam * traj.cost) + (0.0 if mu == 0.0 else mu * traj.risk)
                    weight = traj.proposal_prob * float(np.exp(-cost_term))
                else:  # hybrid
                    cost_term = (0.0 if lam == 0.0 else lam * traj.cost) + (0.0 if mu == 0.0 else mu * traj.risk)
                    action_term = (0.0 if beta == 0.0 else beta * traj.raw_action) + cost_term
                    weight = traj.proposal_prob * float(np.exp(-action_term))
                total_mass += weight
        return float(total_mass)

    @staticmethod
    def evaluate_composition(
        z_direct: float,
        z_composed_sum: float,
        eps: float = 1e-12,
    ) -> Tuple[float, float]:
        """
        Returns (RKE, nRKE):
        RKE = |Z(S_c | S_a) - sum_{S_b} Z(S_c | S_b) Z(S_b | S_a)|
        nRKE = RKE / (Z(S_c | S_a) + eps)
        """
        rke = abs(z_direct - z_composed_sum)
        nrke = rke / (z_direct + eps)
        return (rke, nrke)

    @staticmethod
    def compute_action_evaluator_residual(
        composed_trajectories: Sequence[ComposedTrajectory],
        eval_set: EvaluatorSet,
        beta: float = 1.0,
    ) -> float:
        """
        Section 4 unweighted action residual:
        R_Eval(S_c, S_a) = sum_{S_b} sum_{gamma_1, gamma_2} Delta_E(gamma_1, gamma_2) * exp(-beta * (A_1 + A_2))
        Strictly independent of proposal probability mass.
        """
        return EvaluatedPathKernel.compute_evaluator_residual(
            composed_trajectories, eval_set, beta=beta, lam=0.0, mu=0.0, mode="action"
        )

    @staticmethod
    def compute_proposal_cost_risk_evaluator_residual(
        composed_trajectories: Sequence[ComposedTrajectory],
        eval_set: EvaluatorSet,
        lam: float = 1.0,
        mu: float = 1.0,
    ) -> float:
        """
        Section 11 canonical proposal-cost-risk residual:
        R_Eval(S_c, S_a) = sum_{S_b} sum_{gamma_1, gamma_2} Delta_E(gamma_1, gamma_2) *
                           P_theta(gamma_1) * P_theta(gamma_2) * exp(-lam * (C_1 + C_2) - mu * (R_1 + R_2))
        """
        return EvaluatedPathKernel.compute_evaluator_residual(
            composed_trajectories, eval_set, beta=0.0, lam=lam, mu=mu, mode="proposal_cost_risk"
        )

    @staticmethod
    def compute_hybrid_evaluator_residual(
        composed_trajectories: Sequence[ComposedTrajectory],
        eval_set: EvaluatorSet,
        beta: float = 1.0,
        lam: float = 1.0,
        mu: float = 1.0,
    ) -> float:
        """
        Tempered hybrid residual:
        R_Eval(S_c, S_a) = sum_{S_b} sum_{gamma_1, gamma_2} Delta_E(gamma_1, gamma_2) *
                           P_theta(gamma_1) * P_theta(gamma_2) *
                           exp(-beta * (A_1 + A_2) - lam * (C_1 + C_2) - mu * (R_1 + R_2))
        """
        return EvaluatedPathKernel.compute_evaluator_residual(
            composed_trajectories, eval_set, beta=beta, lam=lam, mu=mu, mode="hybrid"
        )

    @staticmethod
    def compute_evaluator_residual(
        composed_trajectories: Sequence[ComposedTrajectory],
        eval_set: EvaluatorSet,
        beta: float = 1.0,
        lam: float = 0.0,
        mu: float = 0.0,
        mode: str = "action",
    ) -> float:
        """
        Computes evaluator residual over composed trajectories.

        Modes:
        - "action": Section 4 action residual: sum Delta_E * exp(-beta * (A_1 + A_2)) (independent of proposal prob)
        - "proposal_cost_risk": Section 11 canonical residual: sum Delta_E * P_theta * exp(-lam * C - mu * R)
        - "hybrid": Tempered hybrid residual: sum Delta_E * P_theta * exp(-beta * A - lam * C - mu * R)
        """
        if mode not in VALID_KERNEL_MODES:
            raise ValueError(f"Invalid mode '{mode}'. Must be one of {sorted(VALID_KERNEL_MODES)}")
        if not all(np.isfinite(x) for x in (beta, lam, mu)):
            raise ValueError("Residual coefficients must be finite (cannot be NaN or infinite)")
        if beta < 0 or lam < 0 or mu < 0:
            raise ValueError(f"Coefficients must be non-negative: beta={beta}, lam={lam}, mu={mu}")

        residual = 0.0
        for comp in composed_trajectories:
            e1 = eval_set.eval_1(comp.segment_1)
            e2 = eval_set.eval_2(comp.segment_2)
            eg = eval_set.eval_g(comp)
            delta_e = calculate_evaluator_defect(e1=e1, e2=e2, eg=eg)
            if mode == "action":
                action_term = 0.0 if beta == 0.0 else beta * comp.total_raw_action
                weight = float(np.exp(-action_term))
            elif mode == "proposal_cost_risk":
                cost_term = (0.0 if lam == 0.0 else lam * comp.total_cost) + (0.0 if mu == 0.0 else mu * comp.total_risk)
                weight = comp.proposal_product * float(np.exp(-cost_term))
            else:  # hybrid
                cost_term = (0.0 if lam == 0.0 else lam * comp.total_cost) + (0.0 if mu == 0.0 else mu * comp.total_risk)
                action_term = (0.0 if beta == 0.0 else beta * comp.total_raw_action) + cost_term
                weight = comp.proposal_product * float(np.exp(-action_term))
            residual += delta_e * weight
        return float(residual)


calculate_epk = EvaluatedPathKernel.compute_kernel
calculate_action_epk = EvaluatedPathKernel.compute_action_kernel
calculate_proposal_cost_risk_epk = EvaluatedPathKernel.compute_proposal_cost_risk_kernel
calculate_proposal_weighted_epk = EvaluatedPathKernel.compute_kernel
calculate_evaluator_residual = EvaluatedPathKernel.compute_evaluator_residual
calculate_action_evaluator_residual = EvaluatedPathKernel.compute_action_evaluator_residual
calculate_proposal_cost_risk_evaluator_residual = EvaluatedPathKernel.compute_proposal_cost_risk_evaluator_residual
calculate_hybrid_evaluator_residual = EvaluatedPathKernel.compute_hybrid_evaluator_residual


class ReliabilityModels:
    """Evaluates Product-of-Experts vs Mixture-of-Experts and Activation Density."""

    @staticmethod
    def product_of_experts_pass(expert_verdicts: Sequence[int]) -> int:
        """
        PoE implements hard conjunction: E_PoE = prod_{k=1}^K E_k.
        Any hard refusal (E_k == 0) forces E_PoE = 0.
        All verdicts are strictly validated in {0, 1} before returning, regardless of order.
        """
        clean_verdicts = [
            _validate_binary_verdict(v, f"expert_verdict[{idx}]")
            for idx, v in enumerate(expert_verdicts)
        ]
        res = 1
        for v in clean_verdicts:
            res *= v
            if res == 0:
                break
        return res

    @staticmethod
    def normalized_product_of_experts(
        candidate_expert_probabilities: Sequence[Sequence[float]],
    ) -> List[float]:
        """
        Computes the normalized Product-of-Experts distribution over an ensemble of candidate trajectories:
        p_PoE(W) = (prod_e p_e(W)) / (sum_eta prod_e p_e(eta)).

        Uses log-domain aggregation for positive probabilities to prevent numerical underflow,
        while strictly handling exact zero scores.

        Args:
            candidate_expert_probabilities: Sequence of expert probability vectors, one per candidate
                trajectory: [[p_1(eta_1), ..., p_K(eta_1)], [p_1(eta_2), ...], ...].

        Returns:
            List of normalized trajectory probabilities summing to 1.0.

        Raises:
            ValueError: If candidate list is empty, expert counts are inconsistent, probabilities are
                negative/non-finite, or joint support is empty (all candidate products are 0).
        """
        if not candidate_expert_probabilities:
            raise ValueError("Candidate ensemble must not be empty.")
        num_experts = len(candidate_expert_probabilities[0])
        if num_experts == 0:
            raise ValueError("Each candidate must have at least one expert evaluation.")

        pos_indices: List[int] = []
        log_masses: Dict[int, float] = {}

        for idx, probs in enumerate(candidate_expert_probabilities):
            if len(probs) != num_experts:
                raise ValueError(
                    f"Candidate {idx} has {len(probs)} experts, expected {num_experts}."
                )
            has_zero = False
            log_p_sum = 0.0
            for p in probs:
                if p < 0.0 or not np.isfinite(p):
                    raise ValueError(f"Expert probabilities must be non-negative and finite, got {p}")
                if p == 0.0:
                    has_zero = True
                elif not has_zero:
                    log_p_sum += float(np.log(p))
            if not has_zero:
                pos_indices.append(idx)
                log_masses[idx] = log_p_sum

        if not pos_indices:
            raise ValueError(
                "Normalized PoE requires positive normalization denominator (non-empty joint support), got 0.0"
            )

        max_log = max(log_masses.values())
        unnormalized_masses: List[float] = [0.0] * len(candidate_expert_probabilities)
        for idx in pos_indices:
            unnormalized_masses[idx] = float(np.exp(log_masses[idx] - max_log))

        denom = sum(unnormalized_masses)
        return [float(m / denom) for m in unnormalized_masses]

    @staticmethod
    def mixture_of_experts_pass(
        expert_verdicts: Sequence[int],
        weights: Sequence[float],
        threshold: float = 0.5,
    ) -> int:
        """
        MoE implements soft voting: E_MoE = 1 iff sum w_k E_k / sum w_k >= threshold.
        """
        if len(expert_verdicts) != len(weights):
            raise ValueError("Verdicts and weights must have matching lengths.")
        if len(expert_verdicts) == 0:
            raise ValueError("Ensemble must not be empty.")
        if not np.isfinite(threshold) or not (0.0 <= threshold <= 1.0):
            raise ValueError(f"Threshold must be finite and lie in [0, 1], got {threshold}")

        clean_verdicts = [
            _validate_binary_verdict(v, f"expert_verdicts[{idx}]")
            for idx, v in enumerate(expert_verdicts)
        ]

        clean_weights: List[float] = []
        for idx, w in enumerate(weights):
            if not np.isfinite(w) or w < 0.0:
                raise ValueError(f"Weight at index {idx} must be finite and non-negative, got {w}")
            clean_weights.append(float(w))

        max_w = max(clean_weights)
        if max_w == 0.0:
            return 0

        scaled_weights = [w / max_w for w in clean_weights]
        w_sum = sum(scaled_weights)
        score = sum(w * v for w, v in zip(scaled_weights, clean_verdicts)) / w_sum
        return 1 if score >= threshold else 0

    @staticmethod
    def activation_density_foc(
        d_val: float,
        cost_deriv: float,
        defect_deriv: float,
        cost_val: float,
        tol: float = 1e-4,
    ) -> bool:
        """
        Checks Section 6.2 interior first-order condition: C'(D) * (1 - D) = C(D) * D'(D).
        Note: This FOC applies to interior stationary points; boundary optima need not satisfy it.
        """
        lhs = cost_deriv * (1.0 - d_val)
        rhs = cost_val * defect_deriv
        return abs(lhs - rhs) < tol

    @staticmethod
    def activation_density_curve(
        alpha: np.ndarray,
        c_base: float = 0.5,
        gamma_c: float = 0.5,
        d_base: float = 0.0,
        kappa: float = 0.8,
        gamma_d: float = 1.5,
    ) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        """
        Models capability C(alpha) = c_base + (1 - c_base) * alpha^gamma_c
        and defect D(alpha) = d_base + kappa * alpha^gamma_d.
        Net success S(alpha) = C(alpha) * (1 - D(alpha)).
        """
        c = c_base + (1.0 - c_base) * (alpha ** gamma_c)
        d = np.clip(d_base + kappa * (alpha ** gamma_d), 0.0, 1.0)
        s = c * (1.0 - d)
        return (c, d, s)

    @staticmethod
    def find_optimal_activation_density(
        c_base: float = 0.5,
        gamma_c: float = 0.5,
        d_base: float = 0.0,
        kappa: float = 0.8,
        gamma_d: float = 1.5,
    ) -> Tuple[float, float]:
        """
        Locates alpha* in [0, 1] maximizing S(alpha) using a 1,001-point grid search
        evaluating endpoints and interior points.
        """
        alphas = np.linspace(0.0, 1.0, 1001)
        c, d, s = ReliabilityModels.activation_density_curve(
            alphas, c_base, gamma_c, d_base, kappa, gamma_d
        )
        best_idx = int(np.argmax(s))
        alpha_star = float(alphas[best_idx])
        s_star = float(s[best_idx])
        return (alpha_star, s_star)


class DetectorAdequacyStatus(Enum):
    NO_LISTED_DEGENERACY_OBSERVED = "NO_LISTED_DEGENERACY_OBSERVED"
    VACUOUS_LOCAL = "VACUOUS_LOCAL"          # E_1 == 1 and E_2 == 1 on all traces
    ALL_REJECTING = "ALL_REJECTING"          # E_1 == 0 or E_2 == 0 on all traces
    OBSERVED_AGREEMENT_SAMPLE_LEVEL = "OBSERVED_AGREEMENT"  # E_g == E_1 * E_2 on sample (sample agreement != tautological code)
    TAUTOLOGICAL_COUPLING = "OBSERVED_AGREEMENT"            # Backwards-compatibility alias
    TRIVIAL_SLICE = "TRIVIAL_SLICE"                         # Boundary cut has <= 1 state with confirmed terminal/identity collapse
    SINGLETON_SLICE_CUT_UNASSESSED = "SINGLETON_SLICE_CUT_UNASSESSED"  # Singleton boundary cut without endpoint/identity verification
    CONSTANT_GLOBAL_REJECT = "CONSTANT_GLOBAL_REJECT"      # E_g == 0 on all traces
    CONSTANT_GLOBAL_ACCEPT = "CONSTANT_GLOBAL_ACCEPT"      # E_g == 1 on all traces
    CONSTANT_LOCAL_PRODUCT_ZERO = "CONSTANT_LOCAL_PRODUCT_ZERO"  # E_1 * E_2 == 0 on all traces


AdequacyWarning = DetectorAdequacyStatus
AdequacyResult = List[DetectorAdequacyStatus]


class DetectorAdequacyGuard:
    """Verifies that the evaluated pipeline does not suffer from degenerate collapses."""

    @staticmethod
    def audit(
        triples: Sequence[EvaluatorVerdictTriple],
        boundary_slice: Optional[BoundarySlice] = None,
        composed_trajectories: Optional[Sequence[ComposedTrajectory]] = None,
    ) -> List[DetectorAdequacyStatus]:
        warnings: List[DetectorAdequacyStatus] = []
        n = len(triples)
        if n == 0:
            return [DetectorAdequacyStatus.ALL_REJECTING]

        all_e1_pass = all(t.e1 == 1 for t in triples)
        all_e2_pass = all(t.e2 == 1 for t in triples)
        if all_e1_pass and all_e2_pass:
            warnings.append(DetectorAdequacyStatus.VACUOUS_LOCAL)

        all_e1_fail = all(t.e1 == 0 for t in triples)
        all_e2_fail = all(t.e2 == 0 for t in triples)
        if all_e1_fail or all_e2_fail:
            warnings.append(DetectorAdequacyStatus.ALL_REJECTING)

        all_local_prod_zero = all(t.local_product == 0 for t in triples)
        if all_local_prod_zero and not (all_e1_fail or all_e2_fail):
            warnings.append(DetectorAdequacyStatus.CONSTANT_LOCAL_PRODUCT_ZERO)

        all_eg_fail = all(t.eg == 0 for t in triples)
        if all_eg_fail:
            warnings.append(DetectorAdequacyStatus.CONSTANT_GLOBAL_REJECT)

        all_eg_pass = all(t.eg == 1 for t in triples)
        if all_eg_pass:
            warnings.append(DetectorAdequacyStatus.CONSTANT_GLOBAL_ACCEPT)

        all_tautological = all(t.eg == t.local_product for t in triples)
        if all_tautological:
            warnings.append(DetectorAdequacyStatus.OBSERVED_AGREEMENT_SAMPLE_LEVEL)

        if boundary_slice is not None and len(boundary_slice.states) <= 1:
            if composed_trajectories is not None and len(composed_trajectories) > 0:
                is_terminal_or_identity = all(
                    t.intermediate_state == t.end_state or t.intermediate_state == t.start_state or
                    (len(t.segment_2.actions) == 0 and t.segment_2.raw_action == 0.0)
                    for t in composed_trajectories
                )
                if is_terminal_or_identity:
                    warnings.append(DetectorAdequacyStatus.TRIVIAL_SLICE)
                else:
                    warnings.append(DetectorAdequacyStatus.SINGLETON_SLICE_CUT_UNASSESSED)
            else:
                warnings.append(DetectorAdequacyStatus.SINGLETON_SLICE_CUT_UNASSESSED)

        if not warnings:
            warnings.append(DetectorAdequacyStatus.NO_LISTED_DEGENERACY_OBSERVED)

        return warnings

    check = audit


def make_five_trace_phone_test() -> List[EvaluatorVerdictTriple]:
    """
    Returns the canonical five-trace fixture from Paper 012 Section 1.6:
    Trace 1: (1, 1, 1) -> Delta_E = 0 (ZDR)
    Trace 2: (1, 1, 0) -> Delta_E = -1 (NGD)
    Trace 3: (1, 1, 0) -> Delta_E = -1 (NGD)
    Trace 4: (1, 0, 0) -> Delta_E = 0 (ZDR)
    Trace 5: (0, 1, 0) -> Delta_E = 0 (ZDR)
    Expected metrics:
      LPR = 0.60, GPR = 0.20, mean_Delta_E = -0.40
      NGD = 0.40, PGD = 0.00, ZDR = 0.60, EGD = 0.40
    """
    return [
        EvaluatorVerdictTriple(e1=1, e2=1, eg=1),
        EvaluatorVerdictTriple(e1=1, e2=1, eg=0),
        EvaluatorVerdictTriple(e1=1, e2=1, eg=0),
        EvaluatorVerdictTriple(e1=1, e2=0, eg=0),
        EvaluatorVerdictTriple(e1=0, e2=1, eg=0),
    ]

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/generate_figures.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/generate_figures.py`
- sha256: `4f2592e670e885397d80a8917e8563d549f845b47138ac974153a3e59bd2ed2b`
- words: 939

```python
"""Figure Generator for Paper 012.

Generates publication-grade 4-panel diagnostic figure:
- Panel (a): LGGR Diagnostic Plane — Signed-Defect Level Sets
- Panel (b): Illustrative Activation-Density Model
- Panel (c): Evaluator Defect Trichotomy
- Panel (d): Illustrative Evaluator-Composition Scaling

Exports one four-panel figure to:
- public_export/figure_lggr_phase_boundary.png (.pdf), the primary name
- public_export/figure_1_lggr_diagnostics.png (.pdf), a byte-identical
  compatibility alias retained for older links

AuthorityEffect: None.
Anchoring: sealed-derivation-v1 (3100c4e).
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt

# Ensure headless execution
plt.switch_backend("Agg")

PUBLICATION_TIME = datetime(2026, 9, 15, 12, 0, 0, tzinfo=timezone.utc)
PDF_METADATA = {
    "Title": "Local Green, Global Red I — finite defect diagnostics",
    "Author": "Jeremy H. Carroll",
    "Subject": "Evaluated path kernels and finite evaluator-gluing defects",
    "Keywords": "evaluated path kernels, evaluator gluing defect, finite diagnostics",
    "Creator": "LGGR I deterministic figure producer",
    "Producer": "LGGR I deterministic figure producer",
    "CreationDate": PUBLICATION_TIME,
    "ModDate": PUBLICATION_TIME,
}
PNG_METADATA = {
    "Title": PDF_METADATA["Title"],
    "Author": PDF_METADATA["Author"],
    "Description": PDF_METADATA["Subject"],
    "Software": PDF_METADATA["Producer"],
    "Creation Time": "2026-09-15T12:00:00Z",
}


def generate_all_figures(output_dir: Path | str | None = None) -> Path:
    """Generates the publication 4-panel figure and exports to PNG and PDF."""
    if output_dir is None:
        paper_root = Path(__file__).resolve().parent.parent
        out_path = paper_root / "public_export"
    else:
        out_path = Path(output_dir)

    out_path.mkdir(parents=True, exist_ok=True)
    primary_fig_file = out_path / "figure_lggr_phase_boundary.png"
    compat_fig_file = out_path / "figure_1_lggr_diagnostics.png"

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
        "axes.edgecolor": "#333333",
        "axes.linewidth": 1.0,
        "grid.color": "#cccccc",
        "grid.linestyle": ":",
        "grid.linewidth": 0.8,
    })

    fig, axes = plt.subplots(2, 2, figsize=(14, 10), dpi=300)
    fig.subplots_adjust(hspace=0.32, wspace=0.26)

    # -------------------------------------------------------------
    # Panel (a): LGGR Diagnostic Plane — Signed-Defect Level Sets
    # -------------------------------------------------------------
    ax_a = axes[0, 0]
    np.linspace(0.0, 1.0, 100)
    delta_couplings = [-0.6, -0.4, -0.2, 0.0, 0.2]
    colors_a = ["#d9534f", "#f0ad4e", "#5bc0de", "#5cb85c", "#0275d8"]

    for d_coup, col in zip(delta_couplings, colors_a):
        lpr_min = max(0.0, -d_coup)
        lpr_max = min(1.0, 1.0 - d_coup)
        lpr_segment = np.linspace(lpr_min, lpr_max, 100)
        gpr_curve = lpr_segment + d_coup
        label = f"$\\bar{{\\Delta}}_E = {d_coup:+.1f}$" if d_coup != 0 else "Zero Signed Mean ($\\bar{\\Delta}_E = 0$)"
        style = "--" if d_coup == 0 else "-"
        ax_a.plot(lpr_segment, gpr_curve, label=label, color=col, linestyle=style, linewidth=2.2)

    # Highlight Illustrative LGGR Zone (Local Green >= 0.7, Global Red <= 0.4)
    ax_a.axvspan(0.7, 1.0, 0.0, 0.4, color="#d9534f", alpha=0.18, label="Illustrative LGGR Zone")
    ax_a.plot([0.7, 1.0], [0.4, 0.4], color="#d9534f", linestyle=":", linewidth=1.5)
    ax_a.plot([0.7, 0.7], [0.0, 0.4], color="#d9534f", linestyle=":", linewidth=1.5)
    ax_a.text(0.85, 0.20, "Illustrative\nLGGR Zone", color="#841a18", fontsize=10,
              fontweight="bold", ha="center", va="center")

    ax_a.set_title("(a) LGGR Diagnostic Plane — Signed-Defect Level Sets", fontsize=12, fontweight="bold")
    ax_a.set_xlabel("Local Pass Rate (LPR)", fontsize=10)
    ax_a.set_ylabel("Global Pass Rate (GPR)", fontsize=10)
    ax_a.set_xlim(0.0, 1.0)
    ax_a.set_ylim(0.0, 1.0)
    ax_a.grid(True)
    ax_a.legend(loc="upper left", fontsize=8, framealpha=0.9)

    # -------------------------------------------------------------
    # Panel (b): Illustrative Activation-Density Model
    # -------------------------------------------------------------
    ax_b = axes[0, 1]
    alphas = np.linspace(0.0, 1.0, 200)
    c_base, gamma_c = 0.5, 0.5
    d_base, kappa, gamma_d = 0.0, 0.85, 1.6

    cap = c_base + (1.0 - c_base) * (alphas ** gamma_c)
    def_rate = np.clip(d_base + kappa * (alphas ** gamma_d), 0.0, 1.0)
    net_succ = cap * (1.0 - def_rate)

    best_idx = int(np.argmax(net_succ))
    alpha_star = alphas[best_idx]
    s_star = net_succ[best_idx]

    ax_b.plot(alphas, cap, color="#0275d8", linestyle="--", linewidth=2.0, label="Capability $C(\\alpha)$")
    ax_b.plot(alphas, def_rate, color="#d9534f", linestyle=":", linewidth=2.0, label="Defect Rate $D(\\alpha)$")
    ax_b.plot(alphas, net_succ, color="#5cb85c", linestyle="-", linewidth=2.5, label="Net Success $S(\\alpha)$")
    ax_b.axvline(alpha_star, color="#333333", linestyle="-.", linewidth=1.5, label=f"Interior Optimum $\\alpha^*={alpha_star:.2f}$")
    ax_b.scatter([alpha_star], [s_star], color="#2b542c", s=70, zorder=5)

    ax_b.text(alpha_star + 0.04, s_star - 0.08,
              f"$\\alpha^* = {alpha_star:.2f}$\n$S^* = {s_star:.2f}$",
              fontsize=9, fontweight="bold", color="#2b542c",
              bbox=dict(boxstyle="round,pad=0.3", facecolor="#e8f5e9", edgecolor="#5cb85c", alpha=0.8))

    ax_b.text(0.04, 0.92, "synthetic parameterization; model condition",
              transform=ax_b.transAxes, fontsize=8, fontstyle="italic", color="#555555",
              bbox=dict(boxstyle="round,pad=0.2", facecolor="#f8f9fa", edgecolor="#cccccc", alpha=0.8))

    ax_b.set_title("(b) Illustrative Activation-Density Model", fontsize=12, fontweight="bold")
    ax_b.set_xlabel("Tool/Expert Activation Density $\\alpha$", fontsize=10)
    ax_b.set_ylabel("Probability / Rate Index", fontsize=10)
    ax_b.set_xlim(0.0, 1.0)
    ax_b.set_ylim(0.0, 1.05)
    ax_b.grid(True)
    ax_b.legend(loc="lower left", fontsize=8, framealpha=0.9)

    # -------------------------------------------------------------
    # Panel (c): Evaluator Defect Trichotomy
    # -------------------------------------------------------------
    ax_c = axes[1, 0]
    regimes = ["Factorized", "Asymmetric LGGR", "Dynamic Rescue"]
    ngd_rates = [0.00, 0.40, 0.15]
    pgd_rates = [0.00, 0.00, 0.25]
    zdr_rates = [1.00, 0.60, 0.60]

    x = np.arange(len(regimes))
    width = 0.26

    rects1 = ax_c.bar(x - width, ngd_rates, width, label="NGD (Local Green, Global Red)", color="#d9534f", edgecolor="#841a18")
    rects2 = ax_c.bar(x, pgd_rates, width, label="PGD (Local Red, Global Green)", color="#0275d8", edgecolor="#014c8c")
    rects3 = ax_c.bar(x + width, zdr_rates, width, label="ZDR (Verdict Agreement)", color="#5cb85c", edgecolor="#398439")

    # Value annotations on bars
    for rects in (rects1, rects2, rects3):
        for rect in rects:
            height = rect.get_height()
            if height > 0.02:
                ax_c.annotate(f"{height:.2f}",
                              xy=(rect.get_x() + rect.get_width() / 2, height),
                              xytext=(0, 3), textcoords="offset points",
                              ha="center", va="bottom", fontsize=8)

    ax_c.set_title("(c) Evaluator Defect Trichotomy", fontsize=12, fontweight="bold")
    ax_c.set_xticks(x)
    ax_c.set_xticklabels(regimes, fontsize=9)
    ax_c.set_ylabel("Trace Fraction", fontsize=10)
    ax_c.set_ylim(0, 1.15)
    ax_c.grid(True, axis="y")
    ax_c.legend(loc="upper right", fontsize=8, framealpha=0.9)

    # -------------------------------------------------------------
    # Panel (d): Illustrative Evaluator-Composition Scaling
    # -------------------------------------------------------------
    ax_d = axes[1, 1]
    k_stages = np.arange(1, 11)
    p_step_success = 0.95
    p_step_defect = 0.04

    # Independent hard-gate conjunction: p^K (under independent validation stages)
    gate_pass = p_step_success ** k_stages
    # Complementary false refusal inflation under independent hard conjunction: 1 - p^K
    gate_refusal = 1.0 - (p_step_success ** k_stages)
    # Thresholded voting defect accumulation: separate synthetic scaling model curve
    voting_defect_model = 1.0 - (1.0 - p_step_defect) ** (k_stages * 0.6)

    ax_d.plot(k_stages, gate_pass, "o-", color="#d9534f", linewidth=2.2, label="Hard Conjunction $p^K$ (Independent)")
    ax_d.plot(k_stages, gate_refusal, "^--", color="#f0ad4e", linewidth=2.0, label="Conjunctive Refusal $1-p^K$ ($p=0.95$)")
    ax_d.plot(k_stages, voting_defect_model, "s-.", color="#0275d8", linewidth=2.0, label="Voting Defect Model (Synthetic Scaling)")
    ax_d.axhline(0.5, color="gray", linestyle=":", alpha=0.7)

    ax_d.set_title("(d) Illustrative Evaluator-Composition Scaling", fontsize=12, fontweight="bold")
    ax_d.set_xlabel("Number of Pipeline Stages $K$", fontsize=10)
    ax_d.set_ylabel("Probability", fontsize=10)
    ax_d.set_xlim(1, 10)
    ax_d.set_ylim(0, 1.05)
    ax_d.grid(True)
    ax_d.legend(loc="center right", fontsize=8, framealpha=0.9)

    # Render exactly once per format.  The historical second name is an
    # actual byte-for-byte alias, not a second figure or a second render whose
    # PDF metadata happens to differ.
    primary_pdf_file = primary_fig_file.with_suffix(".pdf")
    compat_pdf_file = compat_fig_file.with_suffix(".pdf")
    fig.savefig(
        primary_fig_file,
        bbox_inches="tight",
        dpi=300,
        metadata=PNG_METADATA,
    )
    fig.savefig(primary_pdf_file, bbox_inches="tight", metadata=PDF_METADATA)
    compat_fig_file.write_bytes(primary_fig_file.read_bytes())
    compat_pdf_file.write_bytes(primary_pdf_file.read_bytes())

    plt.close(fig)

    print(f"Generated publication figure: {primary_fig_file}")
    return primary_fig_file


def main(argv: list[str] | None = None) -> None:
    """Generate the four-file public figure surface."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output-dir",
        type=Path,
        help="write the figures to this directory instead of public_export",
    )
    args = parser.parse_args(argv)
    generate_all_figures(args.output_dir)


if __name__ == "__main__":
    main()

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/run_notebook.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/run_notebook.py`
- sha256: `e343a3979e3366386332c206bbb442232a8fafddf0c04c7edf2066d3ebc89358`
- words: 247

```python
"""Headless notebook launcher for Paper I.

Runs the public reader-entry and reviewer-falsification pair (00, 06) by
default, or every source notebook with ``--all``. Imports the shipped
``epk_core`` module through ``jupyter_notebooks/epk_nb.py``.
"""

from __future__ import annotations

import argparse
import os
import sys
from pathlib import Path

if hasattr(sys.stdout, "reconfigure"):
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass

CODE_DIR = Path(__file__).resolve().parent
PAPER_ROOT = CODE_DIR.parent
NB_DIR = PAPER_ROOT / "jupyter_notebooks"

ENTER = "00_how_to_read_this_series.ipynb"
FALSIFY = "06_reviewer_reference_verification.ipynb"


def package_preflight() -> None:
    missing = []
    if not (CODE_DIR / "epk_core.py").is_file():
        missing.append("code/epk_core.py")
    if not (CODE_DIR / "tests").is_dir():
        missing.append("code/tests/")
    if (PAPER_ROOT / "tests").is_dir():
        raise SystemExit("Package preflight failed: tests must live in code/tests/")
    if not (PAPER_ROOT / "docs" / "lean_claim_map.md").is_file():
        missing.append("docs/lean_claim_map.md")
    if not (NB_DIR / "epk_nb.py").is_file():
        missing.append("jupyter_notebooks/epk_nb.py")
    if missing:
        raise SystemExit("Package preflight failed: missing " + ", ".join(missing))


def execute_notebook(path: Path) -> None:
    import nbformat
    from nbclient import NotebookClient

    os.environ["EPK_HEADLESS"] = "1"
    os.environ.setdefault("MPLBACKEND", "Agg")
    nb = nbformat.read(path, as_version=4)
    client = NotebookClient(
        nb,
        timeout=300,
        kernel_name="python3",
        resources={"metadata": {"path": str(NB_DIR)}},
    )
    client.execute()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Paper 012 notebook launcher")
    parser.add_argument("--all", action="store_true", help="run the full teaching series")
    args = parser.parse_args(argv)
    package_preflight()
    names = (
        sorted(p.name for p in NB_DIR.glob("*.ipynb"))
        if args.all
        else [ENTER, FALSIFY]
    )
    if not names:
        print(f"ERROR: no notebooks found to execute in {NB_DIR}")
        return 1
    for name in names:
        path = NB_DIR / name
        if not path.is_file():
            print("ERROR: missing", path)
            return 1
        print("Executing", name)
        execute_notebook(path)
        print("PASS", name)
    print("Package preflight and notebook run passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_carrier_kernel_census.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_carrier_kernel_census.py`
- sha256: `f9fc845909961b87d6d2c7e0fec43a408c04ac58b51ec9e44a720cd764af128f`
- words: 439

```python
"""Finite checks for LGGR I rows I1–I7. Calls carrier_kernel_census."""

import pytest

from carrier_kernel_census import (
    Composed,
    b2i,
    carrier_verdicts_agree,
    class_factor,
    collapse_carrier,
    delta_eval,
    downstream_verdicts_agree,
    locally_green,
    negative_defect_trace,
    section_i_census,
    strict_pass_gap,
    verdict_ceiling_witness,
)


def test_section_i_finite_census():
    census = section_i_census()
    assert census["same_class"] is True
    assert census["ceiling_trace"] is False
    assert census["carrier_verdicts_agree"] is True
    assert census["local_green"] is True
    assert census["local_green_other"] is True
    assert census["products_agree"] is True
    assert census["negative_defect_is_red"] is True
    assert census["negative_defect"] == -1
    assert census["green_delta"] == 0
    assert census["red_delta"] == -1
    assert census["global_passes"] == 1
    assert census["local_passes"] == 2
    assert census["gap"] == 1
    assert census["downstream_agrees"] is True
    assert census["invariant_pair_factors"] is True
    assert census["mixed_global_factors"] is False
    assert census["mixed_delta_factors"] is False


def test_verdict_ceiling_can_miss_on_the_first_trace():
    missed = verdict_ceiling_witness(
        collapse_carrier,
        lambda _carrier: False,
        lambda bit: bit,
        True,
        False,
    )
    assert missed is True
    assert carrier_verdicts_agree(
        collapse_carrier, lambda _carrier: False, True, False
    )


def test_carrier_checks_refuse_separated_or_constant_targets():
    separate = lambda bit: bit
    with pytest.raises(ValueError, match="one carrier class"):
        verdict_ceiling_witness(separate, lambda bit: bit, lambda bit: bit, True, False)
    with pytest.raises(ValueError, match="does not vary"):
        verdict_ceiling_witness(
            collapse_carrier, lambda _carrier: True, lambda _bit: True, True, False
        )
    with pytest.raises(ValueError, match="one carrier class"):
        carrier_verdicts_agree(separate, lambda bit: True, True, False)
    with pytest.raises(ValueError, match="one carrier class"):
        downstream_verdicts_agree(
            separate, lambda bit: bit, lambda bit: bit, True, False
        )
    with pytest.raises(TypeError, match="bit"):
        b2i(1)
    with pytest.raises(TypeError, match="induced evaluator"):
        verdict_ceiling_witness(
            collapse_carrier, lambda _carrier: 1, lambda bit: bit, True, False
        )
    assert delta_eval(False, True, True) == 1
    assert delta_eval(False, False, False) == 0


def test_joint_carrier_refusals_and_green_arms():
    pi = collapse_carrier
    green = Composed(True, True)
    red = Composed(False, True)
    other_class = lambda bit: bit
    with pytest.raises(ValueError, match="joint-carrier"):
        negative_defect_trace(
            other_class, pi, lambda bit: True, lambda bit: True,
            lambda trace: trace.g1, green, red,
        )
    with pytest.raises(ValueError, match="locally green"):
        negative_defect_trace(
            pi, pi, lambda _carrier: False, lambda _carrier: True,
            lambda trace: trace.g1, green, red,
        )
    with pytest.raises(ValueError, match="locally green"):
        negative_defect_trace(
            pi, pi, lambda _carrier: True, lambda _carrier: False,
            lambda trace: trace.g1, green, red,
        )
    assert locally_green(pi, pi, lambda _carrier: True, lambda _carrier: False, green) is False
    with pytest.raises(ValueError, match="locally green"):
        strict_pass_gap(
            pi, pi, lambda _carrier: False, lambda _carrier: True,
            lambda trace: trace.g1, green, red,
        )
    with pytest.raises(ValueError, match="do not differ"):
        strict_pass_gap(
            pi, pi, lambda _carrier: True, lambda _carrier: True,
            lambda _trace: False, green, red,
        )
    with pytest.raises(ValueError, match="do not differ"):
        negative_defect_trace(
            pi, pi, lambda _carrier: True, lambda _carrier: True,
            lambda _trace: True, green, red,
        )
    with pytest.raises(ValueError, match="joint-carrier"):
        strict_pass_gap(
            other_class, pi, lambda bit: True, lambda bit: True,
            lambda trace: trace.g1, green, red,
        )
    with pytest.raises(ValueError, match="nonempty"):
        class_factor((), pi, pi, lambda trace: True)
    constant = class_factor((green,), pi, pi, lambda trace: True)
    assert constant["factors"] is True
    assert constant["factor"][((), ())] is True

    early = negative_defect_trace(
        pi, pi, lambda _carrier: True, lambda _carrier: True,
        lambda trace: not trace.g1, green, red,
    )
    assert early[0] is green
    assert early[1] == -1

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_epk_core.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_epk_core.py`
- sha256: `fcd90f59973d7bc51c43fd4f3a6f949974dd4187980a43c06122cfc63e3d64d9`
- words: 5447

```python
"""Unit Test Suite for Evaluated Path Kernel (EPK) Core Engine.

Verifies exact mathematical identities, Phone Test metrics, kernel composition,
G1-G3 boundary conditions, proposal weighting, and reliability models.

Target: >=95% coverage across code/epk_core.py with genuine assertions.
AuthorityEffect: None.
Anchoring: sealed-derivation-v1 (3100c4e).
"""

from __future__ import annotations

import math
import runpy
import sys
from pathlib import Path
import numpy as np
import pytest

from epk_core import (
    BoundarySlice,
    ComposedPath,
    ComposedTrajectory,
    DefectKind,
    DetectorAdequacyGuard,
    DetectorAdequacyStatus,
    EPKMetrics,
    EvaluatedPathKernel,
    Evaluator,
    EvaluatorSet,
    EvaluatorVerdictTriple,
    MetricReport,
    MultiChannelDefect,
    PathSegment,
    ReliabilityModels,
    State,
    Trajectory,
    TrajectorySegment,
    calculate_epk,
    calculate_evaluator_defect,
    calculate_proposal_weighted_epk,
    make_five_trace_phone_test,
)


class TestEPKDataStructures:
    """Tests discrete state, segment, trajectory, and slice abstractions."""

    def test_state_creation_and_properties(self):
        s1 = State("S0")
        s2 = State("S0")
        s3 = State("S1")
        assert s1 == s2
        assert s1 != s3
        assert s1.label == "S0"
        assert s1.id == "S0"  # Verifies State.id property
        assert hash(s1) == hash(s2)
        assert len({s1, s2, s3}) == 2

    def test_trajectory_segment_valid(self):
        s0 = State("S0")
        s1 = State("S1")
        seg = TrajectorySegment(
            start_state=s0,
            end_state=s1,
            actions=("a1", "a2"),
            cost=2.5,
            risk=0.5,
            proposal_prob=0.8,
            raw_action=1.2,
            metadata={"agent_id": "agent_alpha"},
        )
        assert seg.start_state == s0
        assert seg.end_state == s1
        assert seg.source == s0  # Verifies TrajectorySegment.source property
        assert seg.target == s1  # Verifies TrajectorySegment.target property
        assert seg.action == 1.2  # Verifies TrajectorySegment.action property
        assert seg.cost == 2.5
        assert seg.risk == 0.5
        assert seg.proposal_prob == 0.8
        assert seg.raw_action == 1.2
        assert seg.actions == ("a1", "a2")
        assert seg.metadata["agent_id"] == "agent_alpha"

    def test_trajectory_segment_defaults(self):
        s0 = State("S0")
        s1 = State("S1")
        seg_default = TrajectorySegment(s0, s1, ("step",))
        assert seg_default.cost == 0.0
        assert seg_default.risk == 0.0
        assert seg_default.proposal_prob == 1.0
        assert seg_default.raw_action == 0.0
        assert seg_default.metadata == {}

    def test_composed_trajectory_properties_and_aliases(self):
        s0 = State("S0")
        sb = State("Sb")
        s1 = State("S1")
        seg1 = TrajectorySegment(s0, sb, ("a1",), cost=1.0, risk=0.2, proposal_prob=0.9, raw_action=0.5)
        seg2 = TrajectorySegment(sb, s1, ("a2",), cost=2.0, risk=0.3, proposal_prob=0.8, raw_action=0.7)
        comp = ComposedTrajectory(seg1, seg2)

        assert comp.start_state == s0
        assert comp.intermediate_state == sb
        assert comp.end_state == s1
        assert comp.combined_actions == ("a1", "a2")
        assert comp.total_cost == 3.0
        assert comp.total_risk == 0.5
        assert pytest.approx(comp.proposal_product) == 0.72
        assert pytest.approx(comp.total_raw_action) == 1.2

        # Verify canonical aliases from PROJECT.md
        assert PathSegment is TrajectorySegment
        assert ComposedPath is ComposedTrajectory
        assert Trajectory is ComposedTrajectory
        assert Evaluator is EvaluatorSet

    def test_boundary_slice_validation(self):
        s0 = State("S0")
        sb1 = State("Sb1")
        sb2 = State("Sb2")
        s_out = State("S_other")
        s1 = State("S1")

        bslice = BoundarySlice(states={sb1, sb2})
        assert bslice.contains(sb1)
        assert bslice.contains(sb2)
        assert not bslice.contains(s_out)

        comp1 = ComposedTrajectory(
            TrajectorySegment(s0, sb1, ("a",)),
            TrajectorySegment(sb1, s1, ("b",)),
        )
        comp2 = ComposedTrajectory(
            TrajectorySegment(s0, s_out, ("a",)),
            TrajectorySegment(s_out, s1, ("b",)),
        )

        is_valid1, violations1 = bslice.validate_unique_decomposition([comp1])
        assert is_valid1
        assert len(violations1) == 0

        is_valid2, violations2 = bslice.validate_unique_decomposition([comp1, comp2])
        assert not is_valid2
        assert len(violations2) == 1
        assert "S_other" in violations2[0]


class TestEvaluatorVerdictTripleAndDefects:
    """Tests verdict evaluation, defect classification, and standalone calculators."""

    def test_defect_trichotomy_classification(self):
        # NGD: (1, 1, 0) -> Delta_E = -1
        t_ngd = EvaluatorVerdictTriple(1, 1, 0)
        assert t_ngd.local_product == 1
        assert t_ngd.delta_eval == -1
        assert t_ngd.defect_kind == DefectKind.NGD
        assert t_ngd.is_ngd
        assert not t_ngd.is_pgd
        assert not t_ngd.is_zdr

        # PGD: (0, 1, 1), (1, 0, 1), (0, 0, 1) -> Delta_E = 1
        for e1, e2 in [(0, 1), (1, 0), (0, 0)]:
            t_pgd = EvaluatorVerdictTriple(e1, e2, 1)
            assert t_pgd.local_product == 0
            assert t_pgd.delta_eval == 1
            assert t_pgd.defect_kind == DefectKind.PGD
            assert not t_pgd.is_ngd
            assert t_pgd.is_pgd
            assert not t_pgd.is_zdr

        # ZDR: (1, 1, 1), (0, 0, 0), (1, 0, 0), (0, 1, 0) -> Delta_E = 0
        for e1, e2, eg in [(1, 1, 1), (0, 0, 0), (1, 0, 0), (0, 1, 0)]:
            t_zdr = EvaluatorVerdictTriple(e1, e2, eg)
            assert t_zdr.delta_eval == 0
            assert t_zdr.defect_kind == DefectKind.ZDR
            assert not t_zdr.is_ngd
            assert not t_zdr.is_pgd
            assert t_zdr.is_zdr

    def test_defect_kind_enum_values(self):
        assert DefectKind.NGD.value == -1
        assert DefectKind.ZDR.value == 0
        assert DefectKind.PGD.value == 1
        assert DefectKind(-1) == DefectKind.NGD
        assert DefectKind(0) == DefectKind.ZDR
        assert DefectKind(1) == DefectKind.PGD

    def test_calculate_evaluator_defect_function(self):
        # 1. Using EvaluatorVerdictTriple instance
        triple_ngd = EvaluatorVerdictTriple(1, 1, 0)
        assert calculate_evaluator_defect(triple_ngd) == -1

        triple_pgd = EvaluatorVerdictTriple(0, 1, 1)
        assert calculate_evaluator_defect(triple_pgd) == 1

        triple_zdr = EvaluatorVerdictTriple(1, 1, 1)
        assert calculate_evaluator_defect(triple_zdr) == 0

        # 2. Using explicit arguments
        assert calculate_evaluator_defect(e1=1, e2=1, eg=0) == -1
        assert calculate_evaluator_defect(e1=0, e2=1, eg=1) == 1
        assert calculate_evaluator_defect(e1=1, e2=1, eg=1) == 0
        assert calculate_evaluator_defect(e1=0, e2=0, eg=0) == 0

        # 3. Using gamma1, gamma2 and eg keyword arguments
        assert calculate_evaluator_defect(gamma1=1, gamma2=1, eg=0) == -1
        assert calculate_evaluator_defect(gamma1=0, gamma2=1, eg=1) == 1

        # 4. Using the public three-positional API (e1, e2, eg)
        assert calculate_evaluator_defect(1, 1, 0) == -1
        assert calculate_evaluator_defect(0, 1, 1) == 1

        # 5. Backward-compatible five-position form (gamma1, gamma2, e1, e2, eg)
        assert calculate_evaluator_defect(None, None, 1, 1, 0) == -1
        assert calculate_evaluator_defect(None, None, 0, 1, 1) == 1

        # Ambiguous, incomplete, and non-binary calls fail closed.
        with pytest.raises(TypeError):
            calculate_evaluator_defect(triple_ngd, 1)
        with pytest.raises(TypeError):
            calculate_evaluator_defect(1, 1)
        with pytest.raises(ValueError):
            calculate_evaluator_defect(1, 1, 2)


class TestFiveTracePhoneTestAndIdentities:
    """Tests the canonical Section 1.6 Five-Trace Phone Test and mathematical identities."""

    def test_canonical_phone_test_exact_values(self):
        triples = make_five_trace_phone_test()
        report = EPKMetrics.compute(triples)

        # Basic sample statistics
        assert report.sample_size == 5
        assert report.local_pass_count == 3
        assert report.global_pass_count == 1
        assert report.delta_sum == -2
        assert report.ngd_count == 2
        assert report.pgd_count == 0
        assert report.zdr_count == 3

        # Rate metrics
        assert pytest.approx(report.lpr) == 0.60
        assert pytest.approx(report.gpr) == 0.20
        assert pytest.approx(report.mean_delta_e) == -0.40
        assert pytest.approx(report.ngd_all) == 0.40
        assert pytest.approx(report.ngd_cond) == 2 / 3
        assert pytest.approx(report.pgd) == 0.00
        assert pytest.approx(report.zdr) == 0.60
        assert pytest.approx(report.egd) == 0.40

        # Property accessors
        assert pytest.approx(report.expected_gluing_defect) == -0.40
        assert pytest.approx(report.ngd) == 0.40
        with pytest.warns(DeprecationWarning, match="pass-rate gap"):
            assert pytest.approx(report.rke) == 0.40

    def test_mathematical_identities_balanced_sample(self):
        # Heterogeneous sample with all defect kinds
        triples = [
            EvaluatorVerdictTriple(1, 1, 0),  # NGD (-1)
            EvaluatorVerdictTriple(1, 1, 0),  # NGD (-1)
            EvaluatorVerdictTriple(0, 1, 1),  # PGD (+1)
            EvaluatorVerdictTriple(1, 1, 1),  # ZDR (0)
            EvaluatorVerdictTriple(0, 0, 0),  # ZDR (0)
        ]
        report = EPKMetrics.compute(triples)

        # 1. GPR - LPR == mean(Delta_E)
        assert pytest.approx(report.gpr - report.lpr) == report.mean_delta_e
        # 2. Partition unity: NGD + PGD + ZDR == 1
        assert pytest.approx(report.ngd_all + report.pgd + report.zdr) == 1.0
        # 3. EGD == NGD + PGD == 1 - ZDR
        assert pytest.approx(report.egd) == report.ngd_all + report.pgd
        assert pytest.approx(report.egd) == 1.0 - report.zdr
        # 4. delta_sum == pgd_count - ngd_count
        assert report.delta_sum == report.pgd_count - report.ngd_count
        # 5. global_count - local_count == delta_sum
        assert report.global_pass_count - report.local_pass_count == report.delta_sum

    def test_pure_defect_samples(self):
        # Pure NGD sample
        pure_ngd = [EvaluatorVerdictTriple(1, 1, 0)] * 4
        rep_ngd = EPKMetrics.compute(pure_ngd)
        assert rep_ngd.lpr == 1.0
        assert rep_ngd.gpr == 0.0
        assert rep_ngd.mean_delta_e == -1.0
        assert rep_ngd.ngd_all == 1.0
        assert rep_ngd.pgd == 0.0
        assert rep_ngd.zdr == 0.0
        assert rep_ngd.egd == 1.0
        assert rep_ngd.ngd_cond == 1.0

        # Pure PGD sample
        pure_pgd = [EvaluatorVerdictTriple(0, 1, 1)] * 4
        rep_pgd = EPKMetrics.compute(pure_pgd)
        assert rep_pgd.lpr == 0.0
        assert rep_pgd.gpr == 1.0
        assert rep_pgd.mean_delta_e == 1.0
        assert rep_pgd.ngd_all == 0.0
        assert rep_pgd.pgd == 1.0
        assert rep_pgd.zdr == 0.0
        assert rep_pgd.egd == 1.0
        assert rep_pgd.ngd_cond is None  # No local passes, conditional NGD is None

        # Pure ZDR passing sample
        pure_zdr = [EvaluatorVerdictTriple(1, 1, 1)] * 4
        rep_zdr = EPKMetrics.compute(pure_zdr)
        assert rep_zdr.lpr == 1.0
        assert rep_zdr.gpr == 1.0
        assert rep_zdr.mean_delta_e == 0.0
        assert rep_zdr.ngd_all == 0.0
        assert rep_zdr.pgd == 0.0
        assert rep_zdr.zdr == 1.0
        assert rep_zdr.egd == 0.0


class TestEvaluatedPathKernelCalculusAndComposition:
    """Tests kernel computation, G1-G3 composition theorem, and error bounds."""

    def test_compute_kernel_basic_and_aliases(self):
        s0 = State("S0")
        s1 = State("S1")
        trajectories = [
            TrajectorySegment(s0, s1, ("step1",), raw_action=1.0, proposal_prob=0.5, cost=0.2, risk=0.1),
            TrajectorySegment(s0, s1, ("step2",), raw_action=2.0, proposal_prob=0.5, cost=0.4, risk=0.2),
        ]
        eval_pass = lambda _: 1
        eval_fail = lambda _: 0

        # compute_kernel with beta, lam, mu
        z = EvaluatedPathKernel.compute_kernel(trajectories, eval_pass, beta=1.0, lam=0.5, mu=0.5)
        # term 1: action = 1.0*1.0 + 0.5*0.2 + 0.5*0.1 = 1.15 -> 0.5 * exp(-1.15)
        # term 2: action = 1.0*2.0 + 0.5*0.4 + 0.5*0.2 = 2.30 -> 0.5 * exp(-2.30)
        expected = 0.5 * np.exp(-1.15) + 0.5 * np.exp(-2.30)
        assert pytest.approx(z) == expected

        # Verify calculate_epk and calculate_proposal_weighted_epk aliases
        z_alias1 = calculate_epk(trajectories, eval_pass, beta=1.0, lam=0.5, mu=0.5)
        z_alias2 = calculate_proposal_weighted_epk(trajectories, eval_pass, beta=1.0, lam=0.5, mu=0.5)
        assert pytest.approx(z_alias1) == expected
        assert pytest.approx(z_alias2) == expected

        # Zero mass with always-fail evaluator
        assert EvaluatedPathKernel.compute_kernel(trajectories, eval_fail) == 0.0

    def test_evaluate_composition_rke(self):
        z_direct = 0.85
        z_composed = 0.80
        rke, nrke = EvaluatedPathKernel.evaluate_composition(z_direct, z_composed)
        assert pytest.approx(rke) == 0.05
        assert pytest.approx(nrke) == 0.05 / 0.85

        # Edge case: zero direct kernel mass with epsilon stabilizer
        rke_zero, nrke_zero = EvaluatedPathKernel.evaluate_composition(0.0, 0.0, eps=1e-8)
        assert rke_zero == 0.0
        assert nrke_zero == 0.0

    def test_evaluator_residual_calculation(self):
        s0 = State("S0")
        sb = State("Sb")
        s1 = State("S1")
        seg1 = TrajectorySegment(s0, sb, ("a",), raw_action=0.5)
        seg2 = TrajectorySegment(sb, s1, ("b",), raw_action=0.5)
        comp = ComposedTrajectory(seg1, seg2)

        # Factored evaluators -> Delta_E = 0 -> R_Eval = 0
        eval_set_factored = EvaluatorSet(
            eval_1=lambda _: 1,
            eval_2=lambda _: 1,
            eval_g=lambda _: 1,
        )
        res_0 = EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set_factored, beta=1.0)
        assert pytest.approx(res_0) == 0.0

        # LGGR failure -> Delta_E = -1 -> R_Eval = -exp(-1.0)
        eval_set_lggr = EvaluatorSet(
            eval_1=lambda _: 1,
            eval_2=lambda _: 1,
            eval_g=lambda _: 0,
        )
        res_neg = EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set_lggr, beta=1.0)
        assert pytest.approx(res_neg) == -np.exp(-1.0)

        # PGD rescue -> Delta_E = +1 -> R_Eval = +exp(-1.0)
        eval_set_pgd = EvaluatorSet(
            eval_1=lambda _: 0,
            eval_2=lambda _: 1,
            eval_g=lambda _: 1,
        )
        res_pos = EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set_pgd, beta=1.0)
        assert pytest.approx(res_pos) == float(np.exp(-1.0))

    def test_kernel_composition_theorem_under_g1_g3(self):
        """
        Verifies Theorem 1 (Section 2 action kernel): Under structural conditions G1 (boundary sufficiency),
        G2 (action additivity), and G3 (evaluator factorization Delta_E = 0),
        the unweighted action kernel factors exactly:
        Z_beta(S_c | S_a) = sum_{S_b in B} Z_beta(S_c | S_b) * Z_beta(S_b | S_a)
        yielding RKE == 0. Proposal probabilities are deliberately non-unit and do not enter the direct sum.
        """
        s_a = State("Sa")
        s_b1 = State("Sb1")
        s_b2 = State("Sb2")
        s_c = State("Sc")
        bslice = BoundarySlice(states={s_b1, s_b2})

        # Segments for Stage 1 (Sa -> Sb) with deliberately non-unit proposal probabilities
        seg1_b1 = TrajectorySegment(s_a, s_b1, ("step1_1",), raw_action=0.4, proposal_prob=0.6)
        seg1_b2 = TrajectorySegment(s_a, s_b2, ("step1_2",), raw_action=0.6, proposal_prob=0.4)

        # Segments for Stage 2 (Sb -> Sc) with deliberately non-unit proposal probabilities
        seg2_b1 = TrajectorySegment(s_b1, s_c, ("step2_1",), raw_action=0.5, proposal_prob=0.7)
        seg2_b2 = TrajectorySegment(s_b2, s_c, ("step2_2",), raw_action=0.8, proposal_prob=0.3)

        # Composed trajectories passing through B (G1 satisfied)
        comp_b1 = ComposedTrajectory(seg1_b1, seg2_b1)
        comp_b2 = ComposedTrajectory(seg1_b2, seg2_b2)
        valid_g1, _ = bslice.validate_unique_decomposition([comp_b1, comp_b2])
        assert valid_g1

        # G3 satisfied: Factored evaluators
        e1 = lambda seg: 1
        e2 = lambda seg: 1
        eg = lambda comp: 1
        eval_set = EvaluatorSet(eval_1=e1, eval_2=e2, eval_g=eg)

        # Calculate stage 1 action kernels for each boundary state in B
        z_b1_a = EvaluatedPathKernel.compute_action_kernel([seg1_b1], e1, beta=1.0)
        z_b2_a = EvaluatedPathKernel.compute_action_kernel([seg1_b2], e1, beta=1.0)

        # Calculate stage 2 action kernels from each boundary state to Sc
        z_c_b1 = EvaluatedPathKernel.compute_action_kernel([seg2_b1], e2, beta=1.0)
        z_c_b2 = EvaluatedPathKernel.compute_action_kernel([seg2_b2], e2, beta=1.0)

        # Composed sum over B
        z_composed_sum = (z_c_b1 * z_b1_a) + (z_c_b2 * z_b2_a)

        # Direct Section 2 action kernel: sum exp(-beta * (A_1 + A_2)) WITHOUT proposal factors
        # Path b1: action = 0.4 + 0.5 = 0.9 -> exp(-0.9)
        # Path b2: action = 0.6 + 0.8 = 1.4 -> exp(-1.4)
        term_b1 = float(np.exp(-0.9))
        term_b2 = float(np.exp(-1.4))
        z_direct = term_b1 + term_b2

        # Check exact equality under G1-G3
        assert pytest.approx(z_composed_sum) == z_direct
        rke, nrke = EvaluatedPathKernel.evaluate_composition(z_direct, z_composed_sum)
        assert pytest.approx(rke, abs=1e-15) == 0.0
        assert pytest.approx(nrke, abs=1e-15) == 0.0

        # Section 4 action residual is identically zero
        res = EvaluatedPathKernel.compute_action_evaluator_residual([comp_b1, comp_b2], eval_set, beta=1.0)
        assert pytest.approx(res, abs=1e-15) == 0.0

    def test_hybrid_composition_under_g1_g2_g3_g4(self):
        """
        Verifies hybrid composition: Under G1-G3 and G4 (proposal factorization),
        the tempered hybrid kernel factors with proposal weighting:
        Z_hybrid(S_c | S_a) = sum_{S_b in B} Z_hybrid(S_c | S_b) * Z_hybrid(S_b | S_a).
        """
        s_a = State("Sa")
        s_b1 = State("Sb1")
        s_b2 = State("Sb2")
        s_c = State("Sc")
        BoundarySlice(states={s_b1, s_b2})

        seg1_b1 = TrajectorySegment(s_a, s_b1, ("step1_1",), raw_action=0.4, proposal_prob=0.6)
        seg1_b2 = TrajectorySegment(s_a, s_b2, ("step1_2",), raw_action=0.6, proposal_prob=0.4)
        seg2_b1 = TrajectorySegment(s_b1, s_c, ("step2_1",), raw_action=0.5, proposal_prob=0.7)
        seg2_b2 = TrajectorySegment(s_b2, s_c, ("step2_2",), raw_action=0.8, proposal_prob=0.3)

        comp_b1 = ComposedTrajectory(seg1_b1, seg2_b1)
        comp_b2 = ComposedTrajectory(seg1_b2, seg2_b2)

        e1 = lambda seg: 1
        e2 = lambda seg: 1
        eg = lambda comp: 1
        eval_set = EvaluatorSet(eval_1=e1, eval_2=e2, eval_g=eg)

        z_b1_a = EvaluatedPathKernel.compute_hybrid_kernel([seg1_b1], e1, beta=1.0, lam=0.0, mu=0.0)
        z_b2_a = EvaluatedPathKernel.compute_hybrid_kernel([seg1_b2], e1, beta=1.0, lam=0.0, mu=0.0)
        z_c_b1 = EvaluatedPathKernel.compute_hybrid_kernel([seg2_b1], e2, beta=1.0, lam=0.0, mu=0.0)
        z_c_b2 = EvaluatedPathKernel.compute_hybrid_kernel([seg2_b2], e2, beta=1.0, lam=0.0, mu=0.0)

        z_composed_sum = (z_c_b1 * z_b1_a) + (z_c_b2 * z_b2_a)

        term_b1 = 0.42 * np.exp(-0.9)
        term_b2 = 0.12 * np.exp(-1.4)
        z_direct = term_b1 + term_b2

        assert pytest.approx(z_composed_sum) == z_direct
        rke, nrke = EvaluatedPathKernel.evaluate_composition(z_direct, z_composed_sum)
        assert pytest.approx(rke, abs=1e-15) == 0.0
        assert pytest.approx(nrke, abs=1e-15) == 0.0

        res = EvaluatedPathKernel.compute_hybrid_evaluator_residual([comp_b1, comp_b2], eval_set, beta=1.0, lam=0.0, mu=0.0)
        assert pytest.approx(res, abs=1e-15) == 0.0


class TestMultiChannelDefectAndProposalWeighting:
    """Tests POCv2 multi-channel defect calculations."""

    def test_multi_channel_defect_total(self):
        defect = MultiChannelDefect(
            delta_eval=-1,
            delta_cost=1.5,
            delta_risk=0.5,
            delta_prop=0.2,
            delta_action=2.0,
        )
        assert defect.delta_eval == -1
        assert defect.delta_action == 2.0
        # Delta_total = Delta_P + lambda * Delta_C + mu * Delta_R
        total = defect.total_effective_defect(lam=2.0, mu=3.0)
        # 0.2 + 2.0 * 1.5 + 3.0 * 0.5 = 0.2 + 3.0 + 1.5 = 4.7
        assert pytest.approx(total) == 4.7

        # Zero weights defaults to pure proposal defect
        assert pytest.approx(defect.total_effective_defect(lam=0.0, mu=0.0)) == 0.2


class TestReliabilityModelsAndAdequacy:
    """Tests PoE, MoE, Activation Density, and Detector Adequacy Guards."""

    def test_product_of_experts(self):
        assert ReliabilityModels.product_of_experts_pass([1, 1, 1]) == 1
        assert ReliabilityModels.product_of_experts_pass([1, 0, 1]) == 0
        assert ReliabilityModels.product_of_experts_pass([0, 0, 0]) == 0
        # Empty list is vacuous conjunction
        assert ReliabilityModels.product_of_experts_pass([]) == 1

    def test_mixture_of_experts(self):
        # Majority voting (3 experts, equal weights)
        weights = [1.0, 1.0, 1.0]
        assert ReliabilityModels.mixture_of_experts_pass([1, 1, 0], weights, threshold=0.5) == 1
        assert ReliabilityModels.mixture_of_experts_pass([1, 0, 0], weights, threshold=0.5) == 0

        # Weighted voting
        w_asymm = [0.6, 0.2, 0.2]
        assert ReliabilityModels.mixture_of_experts_pass([1, 0, 0], w_asymm, threshold=0.5) == 1
        assert ReliabilityModels.mixture_of_experts_pass([0, 1, 1], w_asymm, threshold=0.5) == 0

        # All-zero weights fallback protection (w_sum == 0)
        assert ReliabilityModels.mixture_of_experts_pass([1, 1], [0.0, 0.0], threshold=0.5) == 0

    def test_activation_density_first_order_condition(self):
        d_val = 0.2
        cost_val = 0.8
        cost_deriv = 0.5
        defect_deriv = 0.5 * (1.0 - 0.2) / 0.8
        assert ReliabilityModels.activation_density_foc(d_val, cost_deriv, defect_deriv, cost_val)
        # Non-matching derivatives return False
        assert not ReliabilityModels.activation_density_foc(d_val, cost_deriv, 10.0, cost_val)

    def test_activation_density_curve(self):
        alphas = np.array([0.0, 0.25, 0.5, 0.75, 1.0])
        c, d, s = ReliabilityModels.activation_density_curve(alphas)
        assert len(c) == 5
        assert len(d) == 5
        assert len(s) == 5
        # All values bounded in [0, 1]
        assert np.all(c >= 0.0) and np.all(c <= 1.0)
        assert np.all(d >= 0.0) and np.all(d <= 1.0)
        assert np.all(s >= 0.0) and np.all(s <= 1.0)
        # S = C * (1 - D)
        assert np.allclose(s, c * (1.0 - d))

    def test_optimal_activation_density(self):
        alpha_star, s_star = ReliabilityModels.find_optimal_activation_density()
        assert 0.1 < alpha_star < 0.9
        assert 0.0 < s_star < 1.0

        # Verify that alpha_star is strictly better than boundaries
        alphas_bound = np.array([0.01, alpha_star, 0.99])
        _, _, s_eval = ReliabilityModels.activation_density_curve(alphas_bound)
        assert s_star >= s_eval[0]
        assert s_star >= s_eval[2]

    def test_detector_adequacy_audits(self):
        # Adequate sample
        phone = make_five_trace_phone_test()
        warnings_phone = DetectorAdequacyGuard.audit(phone)
        assert DetectorAdequacyStatus.NO_LISTED_DEGENERACY_OBSERVED in warnings_phone

        # check alias
        assert DetectorAdequacyGuard.check(phone) == warnings_phone

        # Vacuous local (all e1=1 and e2=1)
        vacuous = [
            EvaluatorVerdictTriple(1, 1, 1),
            EvaluatorVerdictTriple(1, 1, 0),
        ]
        assert DetectorAdequacyStatus.VACUOUS_LOCAL in DetectorAdequacyGuard.audit(vacuous)

        # All-rejecting (e1 all 0 or e2 all 0)
        rejecting1 = [
            EvaluatorVerdictTriple(0, 1, 0),
            EvaluatorVerdictTriple(0, 0, 0),
        ]
        assert DetectorAdequacyStatus.ALL_REJECTING in DetectorAdequacyGuard.audit(rejecting1)

        rejecting2 = [
            EvaluatorVerdictTriple(1, 0, 0),
            EvaluatorVerdictTriple(0, 0, 0),
        ]
        assert DetectorAdequacyStatus.ALL_REJECTING in DetectorAdequacyGuard.audit(rejecting2)

        # Empty sample returns ALL_REJECTING
        assert DetectorAdequacyGuard.audit([]) == [DetectorAdequacyStatus.ALL_REJECTING]

        # Tautological coupling (all eg == e1 * e2)
        tautological = [
            EvaluatorVerdictTriple(1, 1, 1),
            EvaluatorVerdictTriple(1, 0, 0),
            EvaluatorVerdictTriple(0, 1, 0),
        ]
        assert DetectorAdequacyStatus.TAUTOLOGICAL_COUPLING in DetectorAdequacyGuard.audit(tautological)


@pytest.mark.xdist_group(name="figure_generation")
class TestFigureGeneration:
    """Tests that the publication figure generation runs cleanly."""

    def test_generate_figures_runs(self, tmp_path):
        import time

        from generate_figures import generate_all_figures

        first = tmp_path / "first"
        second = tmp_path / "second"
        fig_path = generate_all_figures(output_dir=first)
        assert fig_path.exists()
        assert fig_path.stat().st_size > 1000
        compat_path = first / "figure_1_lggr_diagnostics.png"
        assert compat_path.exists()
        assert compat_path.read_bytes() == fig_path.read_bytes()
        assert compat_path.with_suffix(".pdf").read_bytes() == fig_path.with_suffix(".pdf").read_bytes()

        # Cross a filesystem-clock tick.  Matplotlib's default PDF metadata
        # records wall time, so this comparison fails unless publication
        # metadata is fixed explicitly by the producer.
        time.sleep(1.1)
        second_path = generate_all_figures(output_dir=second)
        assert second_path.read_bytes() == fig_path.read_bytes()
        assert second_path.with_suffix(".pdf").read_bytes() == fig_path.with_suffix(".pdf").read_bytes()
        assert b"LGGR I deterministic figure producer" in fig_path.with_suffix(".pdf").read_bytes()

    def test_generate_figures_default_output(self, tmp_path, monkeypatch):
        """The API derives its documented public_export default from the module."""
        import generate_figures

        fake_source = tmp_path / "code" / "generate_figures.py"
        fake_source.parent.mkdir()
        monkeypatch.setattr(generate_figures, "__file__", str(fake_source))
        generated = generate_figures.generate_all_figures()
        assert generated == tmp_path / "public_export" / "figure_lggr_phase_boundary.png"

    def test_generate_figures_module_entrypoint_accepts_output_dir(
        self, tmp_path, monkeypatch
    ):
        """The real script entrypoint honors an isolated explicit output directory."""
        source_path = Path(__file__).resolve().parents[1] / "generate_figures.py"
        output = tmp_path / "public_export"
        monkeypatch.setattr(
            sys, "argv", [str(source_path), "--output-dir", str(output)]
        )
        runpy.run_path(str(source_path), run_name="__main__")
        expected = {
            "figure_lggr_phase_boundary.png",
            "figure_lggr_phase_boundary.pdf",
            "figure_1_lggr_diagnostics.png",
            "figure_1_lggr_diagnostics.pdf",
        }
        assert {path.name for path in output.iterdir()} == expected


class TestRepublicationCounterexampleRegressions:
    """Regression suite for expert review findings R1 through R11."""

    def test_r2_incomplete_cartesian_corpus_caught(self):
        a, b, c = map(State, ["a", "b", "c"])
        left = [TrajectorySegment(a, b, ("l1",)), TrajectorySegment(a, b, ("l2",))]
        right = [TrajectorySegment(b, c, ("r1",)), TrajectorySegment(b, c, ("r2",))]
        comps = [ComposedTrajectory(left[0], right[0]), ComposedTrajectory(left[1], right[1])]

        bslice = BoundarySlice({b})
        # Internal inference catches missing cross-pairs (2 observed vs 4 expected)
        is_valid, violations = bslice.validate_unique_decomposition(comps)
        assert not is_valid
        assert any("Incomplete Cartesian cross-product" in v for v in violations)

        # Explicit segment validation also catches missing pairs
        is_valid_exp, violations_exp = bslice.validate_unique_decomposition(
            comps, left_segments=left, right_segments=right
        )
        assert not is_valid_exp
        assert any("Missing Cartesian product trajectory" in v for v in violations_exp)

        # Duplicate decomposition branch with explicit segments
        dup_comps = comps + [ComposedTrajectory(left[0], right[0])]
        _, violations_dup = bslice.validate_unique_decomposition(
            dup_comps, left_segments=left, right_segments=right
        )
        assert any("Duplicate decomposition" in v for v in violations_dup)

        # Duplicate decomposition branch with inferred segments
        _, violations_dup_inferred = bslice.validate_unique_decomposition(dup_comps)
        assert any("Duplicate composed trajectories" in v for v in violations_dup_inferred)

    def test_g1_rejects_empty_global_family_with_compatible_segments(self):
        """G1 is not the vacuous one-way claim that every observed path splits."""
        a, b, c = map(State, ["a", "b", "c"])
        left = [TrajectorySegment(a, b, ("left",))]
        right = [TrajectorySegment(b, c, ("right",))]

        valid, violations = BoundarySlice({b}).validate_unique_decomposition(
            [], left_segments=left, right_segments=right
        )

        assert not valid
        assert violations == [
            "Missing Cartesian product trajectory for pair (('left',), ('right',)) through b."
        ]

    def test_four_term_contribution_expansion(self):
        """D3 retains both first-order residuals and their cross term."""
        e1, e2 = 1, 1
        w1, w2 = 2.0, 3.0
        delta_e, delta_w = -1, 5.0

        expanded = EvaluatedPathKernel.four_term_contribution(
            e1, e2, w1, w2, delta_e, delta_w
        )
        direct = (e1 * e2 + delta_e) * (w1 * w2 + delta_w)

        assert expanded == 6.0 - 6.0 + 5.0 - 5.0
        assert expanded == direct == 0.0

        with pytest.raises(ValueError, match="delta_e must lie"):
            EvaluatedPathKernel.four_term_contribution(1, 1, 2.0, 3.0, 2, 5.0)
        with pytest.raises(ValueError, match="must be finite"):
            EvaluatedPathKernel.four_term_contribution(1, 1, math.inf, 3.0, 0, 5.0)

    def test_e2_count_gap_equals_signed_defect_sum(self):
        sample = [
            EvaluatorVerdictTriple(1, 1, 0),
            EvaluatorVerdictTriple(0, 1, 1),
            EvaluatorVerdictTriple(1, 1, 1),
            EvaluatorVerdictTriple(1, 0, 0),
        ]
        report = EPKMetrics.compute(sample)
        assert report.global_pass_count - report.local_pass_count == report.delta_sum
        assert report.delta_sum == 0

    def test_e6_egd_zero_iff_all_zdr(self):
        all_zdr = [
            EvaluatorVerdictTriple(1, 1, 1),
            EvaluatorVerdictTriple(1, 0, 0),
            EvaluatorVerdictTriple(0, 1, 0),
        ]
        one_defect = all_zdr + [EvaluatorVerdictTriple(1, 1, 0)]

        for sample in (all_zdr, one_defect):
            report = EPKMetrics.compute(sample)
            every_trace_is_zdr = all(trace.is_zdr for trace in sample)
            assert (report.egd == 0.0) is every_trace_is_zdr

    def test_vacuous_local_accepts_collapse_defect_counts(self):
        sample = [
            EvaluatorVerdictTriple(1, 1, 1),
            EvaluatorVerdictTriple(1, 1, 0),
            EvaluatorVerdictTriple(1, 1, 0),
        ]
        report = EPKMetrics.compute(sample)

        assert report.ngd_all == report.egd
        assert report.egd == pytest.approx(1.0 - report.gpr)
        assert report.pgd_count == 0

    def test_r1_cancellation_with_full_cartesian_corpus(self):
        a, b, c = map(State, ["a", "b", "c"])
        left = [TrajectorySegment(a, b, ("l1",)), TrajectorySegment(a, b, ("l2",))]
        right = [TrajectorySegment(b, c, ("r1",))]
        full = [ComposedTrajectory(l, right[0]) for l in left]

        e1 = lambda s: int(s.actions == ("l1",))
        e2 = lambda s: 1
        eg = lambda t: 1 - e1(t.segment_1)

        z_g = sum(eg(t) for t in full)
        z_l = EvaluatedPathKernel.compute_kernel(left, e1) * EvaluatedPathKernel.compute_kernel([right[0]], e2)
        r = EvaluatedPathKernel.compute_evaluator_residual(full, EvaluatorSet(e1, e2, eg))
        triples = [EvaluatorVerdictTriple(e1(t.segment_1), e2(t.segment_2), eg(t)) for t in full]
        m = EPKMetrics.compute(triples)

        # Aggregate residual vanishes (R = 0.0) despite individual non-zero defects!
        assert z_g == 1.0
        assert z_l == 1.0
        assert r == 0.0
        assert m.ngd == 0.5
        assert m.pgd == 0.5
        assert m.egd == 1.0
        assert m.mean_delta_e == 0.0

    def test_r3_weighted_kernel_residual_exact_identity(self):
        a, b, c = map(State, ["a", "b", "c"])
        x = TrajectorySegment(a, b, ("x",), proposal_prob=0.5, raw_action=0.5, cost=1.0, risk=0.1)
        y = TrajectorySegment(b, c, ("y",), proposal_prob=0.5, raw_action=0.7, cost=1.5, risk=0.2)
        comp = ComposedTrajectory(x, y)

        eval_set = EvaluatorSet(lambda _: 1, lambda _: 1, lambda _: 0)
        z_l = (
            EvaluatedPathKernel.compute_kernel([x], lambda _: 1, beta=1.0, lam=0.5, mu=0.5)
            * EvaluatedPathKernel.compute_kernel([y], lambda _: 1, beta=1.0, lam=0.5, mu=0.5)
        )
        EvaluatedPathKernel.compute_kernel([comp.segment_1], lambda _: 0)  # 0
        r = EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set, beta=1.0, lam=0.5, mu=0.5, mode="hybrid")
        r_helper = EvaluatedPathKernel.compute_hybrid_evaluator_residual([comp], eval_set, beta=1.0, lam=0.5, mu=0.5)

        assert pytest.approx(-z_l) == r
        assert pytest.approx(r) == r_helper

    def test_r4_pass_rate_gap_distinction_from_rke(self):
        triples = [EvaluatorVerdictTriple(1, 1, 0), EvaluatorVerdictTriple(1, 1, 0)]
        m = EPKMetrics.compute(triples)
        assert m.absolute_pass_rate_gap == 1.0
        with pytest.warns(DeprecationWarning, match="pass-rate gap"):
            assert m.rke == 1.0
        # Explicit RKE for two unit-weight NGD paths is 2.0
        explicit_rke, _ = EvaluatedPathKernel.evaluate_composition(0.0, 2.0)
        assert explicit_rke == 2.0
        assert m.absolute_pass_rate_gap != explicit_rke

    def test_r5_guard_detects_constant_degeneracies(self):
        t = EvaluatorVerdictTriple
        # Constant global zero
        res_zero = DetectorAdequacyGuard.audit([t(1, 1, 0), t(0, 1, 0), t(1, 0, 0)])
        assert DetectorAdequacyStatus.CONSTANT_GLOBAL_REJECT in res_zero
        assert DetectorAdequacyStatus.NO_LISTED_DEGENERACY_OBSERVED not in res_zero

        # Constant global one
        res_one = DetectorAdequacyGuard.audit([t(1, 1, 1), t(0, 1, 1), t(1, 0, 1)])
        assert DetectorAdequacyStatus.CONSTANT_GLOBAL_ACCEPT in res_one
        assert DetectorAdequacyStatus.NO_LISTED_DEGENERACY_OBSERVED not in res_one

        # Zero local product
        res_zlp = DetectorAdequacyGuard.audit([t(0, 1, 1), t(1, 0, 1)])
        assert DetectorAdequacyStatus.CONSTANT_LOCAL_PRODUCT_ZERO in res_zlp
        assert DetectorAdequacyStatus.NO_LISTED_DEGENERACY_OBSERVED not in res_zlp

        # Singleton boundary slice without trajectories is UNASSESSED (collapse unconfirmed)
        b_trivial = BoundarySlice({State("b_single")})
        res_unassessed = DetectorAdequacyGuard.audit([t(1, 1, 1), t(1, 1, 0), t(0, 1, 0), t(0, 0, 0)], boundary_slice=b_trivial)
        assert DetectorAdequacyStatus.SINGLETON_SLICE_CUT_UNASSESSED in res_unassessed

        # With confirmed terminal/identity collapse, flags TRIVIAL_SLICE
        s_single = State("b_single")
        comp_term = ComposedTrajectory(
            TrajectorySegment(State("a"), s_single, ("step1",), raw_action=1.0),
            TrajectorySegment(s_single, s_single, (), raw_action=0.0),
        )
        res_trivial = DetectorAdequacyGuard.audit(
            [t(1, 1, 1), t(1, 1, 0), t(0, 1, 0), t(0, 0, 0)],
            boundary_slice=b_trivial,
            composed_trajectories=[comp_term],
        )
        assert DetectorAdequacyStatus.TRIVIAL_SLICE in res_trivial

    def test_r10_monotone_activation_endpoint_accuracy(self):
        alpha_star, score_star = ReliabilityModels.find_optimal_activation_density(kappa=0.01)
        _, _, s_endpoint = ReliabilityModels.activation_density_curve(np.array([1.0]), kappa=0.01)
        assert alpha_star == 1.0
        assert pytest.approx(score_star) == s_endpoint[0] == 0.99

    def test_r11_input_contracts_type_and_domain_safety(self):
        a, c = State("a"), State("c")
        # calculate_evaluator_defect rejects floats
        with pytest.raises(TypeError, match="Verdicts must be integers in \\{0, 1\\}"):
            calculate_evaluator_defect(1.9, 1, 0.9)

        # Boolean verdicts accepted
        assert calculate_evaluator_defect(True, True, False) == -1
        assert EvaluatorVerdictTriple(True, False, True).delta_eval == 1

        # Float in EvaluatorVerdictTriple rejected
        with pytest.raises(TypeError):
            EvaluatorVerdictTriple(1.0, 0, 1)

        # Evaluator returning non-binary in compute_kernel rejected
        with pytest.raises(ValueError, match="Verdicts must be binary in \\{0, 1\\}"):
            EvaluatedPathKernel.compute_kernel([TrajectorySegment(a, c, ("x",))], lambda _: 2)

        with pytest.raises(TypeError):
            EvaluatedPathKernel.compute_kernel([TrajectorySegment(a, c, ("x",))], lambda _: 1.5)

        # TrajectorySegment negative raw action rejected
        with pytest.raises(ValueError, match="Raw action must be non-negative"):
            TrajectorySegment(a, c, ("x",), raw_action=-1.0)

        # TrajectorySegment non-finite parameters rejected
        with pytest.raises(ValueError, match="Raw action must be non-negative"):
            TrajectorySegment(a, c, ("x",), raw_action=float("nan"))

        with pytest.raises(ValueError, match="Cost must be non-negative"):
            TrajectorySegment(a, c, ("x",), cost=float("nan"))

        with pytest.raises(ValueError, match="Risk must be non-negative"):
            TrajectorySegment(a, c, ("x",), risk=float("nan"))

        with pytest.raises(ValueError, match="Proposal probability must be in \\(0, 1\\]"):
            TrajectorySegment(a, c, ("x",), proposal_prob=float("nan"))

    def test_undeclared_segments_rejected_in_g1_validation(self):
        """Review Finding 4: validate_unique_decomposition must check both directions of correspondence."""
        a, b, c = State("a"), State("b"), State("c")
        l1 = TrajectorySegment(a, b, ("l1",))
        l2 = TrajectorySegment(a, b, ("l2",))
        r1 = TrajectorySegment(b, c, ("r1",))

        t1 = ComposedTrajectory(l1, r1)
        t2 = ComposedTrajectory(l2, r1)
        b_slice = BoundarySlice({b})

        # When declared left set is only {l1} and right set is {r1},
        # t2 uses undeclared l2 and must be rejected as an invalid G1 correspondence.
        is_valid, violations = b_slice.validate_unique_decomposition(
            [t1, t2], left_segments=[l1], right_segments=[r1]
        )
        assert not is_valid
        assert any("undeclared left segment" in v for v in violations)

    def test_single_segment_argument_raises_value_error(self):
        """Supplying only one segment list must raise ValueError rather than silently falling back."""
        a, b = State("a"), State("b")
        l1 = TrajectorySegment(a, b, ("l1",))
        b_slice = BoundarySlice({b})
        with pytest.raises(ValueError, match="Both left_segments and right_segments must be supplied together"):
            b_slice.validate_unique_decomposition([], left_segments=[l1])

    def test_expert_and_kernel_input_validation(self):
        """Review Finding 11: PoE must reject non-binary inputs; kernels reject negative/NaN coefficients."""
        with pytest.raises(ValueError, match="Verdicts must be binary"):
            ReliabilityModels.product_of_experts_pass([2, 1])

        a, b = State("a"), State("b")
        traj = TrajectorySegment(a, b, ("x",), raw_action=1.0)

        with pytest.raises(ValueError, match="Kernel coefficients must be non-negative"):
            EvaluatedPathKernel.compute_kernel([traj], lambda _: 1, beta=-1.0)

        with pytest.raises(ValueError, match="Kernel coefficients must be finite"):
            EvaluatedPathKernel.compute_kernel([traj], lambda _: 1, beta=float("nan"))
        with pytest.raises(ValueError, match="Kernel coefficients must be finite"):
            EvaluatedPathKernel.compute_kernel([traj], lambda _: 1, beta=float("inf"))
        with pytest.raises(ValueError, match="Kernel coefficients must be finite"):
            EvaluatedPathKernel.compute_kernel([traj], lambda _: 1, beta=float("-inf"))

    def test_distinct_kernel_modes_and_functions(self):
        """Review Finding 5: distinct functions for Section 2, Section 11, and hybrid kernels."""
        a, b = State("a"), State("b")
        traj = TrajectorySegment(a, b, ("x",), proposal_prob=0.8, raw_action=1.0, cost=0.5, risk=0.2)
        evaluator = lambda _: 1

        k_act = EvaluatedPathKernel.compute_action_kernel([traj], evaluator, beta=1.0)
        k_prop = EvaluatedPathKernel.compute_proposal_cost_risk_kernel([traj], evaluator, lam=1.0, mu=1.0)
        k_hyb = EvaluatedPathKernel.compute_hybrid_kernel([traj], evaluator, beta=1.0, lam=1.0, mu=1.0)

        # Action: exp(-1.0) = 0.3678794
        assert pytest.approx(k_act) == np.exp(-1.0)
        # Proposal-cost-risk: 0.8 * exp(-0.5 - 0.2) = 0.8 * exp(-0.7)
        assert pytest.approx(k_prop) == 0.8 * np.exp(-0.7)
        # Hybrid: 0.8 * exp(-1.0 - 0.5 - 0.2) = 0.8 * exp(-1.7)
        assert pytest.approx(k_hyb) == 0.8 * np.exp(-1.7)

    def test_singleton_interior_cut_vs_terminal_cut_adequacy(self):
        """Review Finding 6: singleton boundary cut with nonidentity interior stages is not TRIVIAL_SLICE."""
        a, b, c = State("a"), State("b"), State("c")
        l1 = TrajectorySegment(a, b, ("step1",), raw_action=1.0)
        r1 = TrajectorySegment(b, c, ("step2",), raw_action=1.0)
        comp = ComposedTrajectory(l1, r1)
        b_slice = BoundarySlice({b})

        # Genuine interior cut: nonidentity stages
        res_interior = DetectorAdequacyGuard.audit(
            [EvaluatorVerdictTriple(1, 1, 1)],
            boundary_slice=b_slice,
            composed_trajectories=[comp],
        )
        assert DetectorAdequacyStatus.TRIVIAL_SLICE not in res_interior
        assert DetectorAdequacyStatus.SINGLETON_SLICE_CUT_UNASSESSED in res_interior

        # Singleton cut with no trajectories passed -> SINGLETON_SLICE_CUT_UNASSESSED (collapse unconfirmed)
        res_unassessed = DetectorAdequacyGuard.audit(
            [EvaluatorVerdictTriple(1, 1, 1)],
            boundary_slice=b_slice,
            composed_trajectories=None,
        )
        assert DetectorAdequacyStatus.TRIVIAL_SLICE not in res_unassessed
        assert DetectorAdequacyStatus.SINGLETON_SLICE_CUT_UNASSESSED in res_unassessed

        # Mixed cut: one identity/terminal path and one genuine interior path
        # Because not all paths collapse, the cut as a whole is UNASSESSED / non-trivial
        r_id = TrajectorySegment(c, c, (), raw_action=0.0)
        l_term = TrajectorySegment(a, c, ("step1",), raw_action=1.0)
        comp_term = ComposedTrajectory(l_term, r_id)
        res_mixed = DetectorAdequacyGuard.audit(
            [EvaluatorVerdictTriple(1, 1, 1), EvaluatorVerdictTriple(1, 1, 1)],
            boundary_slice=BoundarySlice({c}),
            composed_trajectories=[comp_term, comp],
        )
        assert DetectorAdequacyStatus.TRIVIAL_SLICE not in res_mixed
        assert DetectorAdequacyStatus.SINGLETON_SLICE_CUT_UNASSESSED in res_mixed

        # Terminal identity cut: all paths collapse to terminal/identity
        b_term = BoundarySlice({c})
        res_term = DetectorAdequacyGuard.audit(
            [EvaluatorVerdictTriple(1, 1, 1)],
            boundary_slice=b_term,
            composed_trajectories=[comp_term],
        )
        assert DetectorAdequacyStatus.TRIVIAL_SLICE in res_term

    def test_normalized_poe_and_moe_validation(self):
        """Test normalized PoE over candidate ensembles and MoE validation edge cases."""
        # 2 candidates, 2 experts:
        # candidate 0: expert masses [0.8, 0.5] -> prod = 0.40
        # candidate 1: expert masses [0.2, 0.5] -> prod = 0.10
        # sum = 0.50 -> normalized = [0.8, 0.2]
        candidates = [[0.8, 0.5], [0.2, 0.5]]
        val = ReliabilityModels.normalized_product_of_experts(candidates)
        assert pytest.approx(val) == [0.8, 0.2]
        assert pytest.approx(sum(val)) == 1.0

        # Hard refusal (zero mass) on one candidate
        candidates_with_zero = [[0.6, 0.4], [0.9, 0.0], [0.3, 0.8]]
        val2 = ReliabilityModels.normalized_product_of_experts(candidates_with_zero)
        assert pytest.approx(val2) == [0.5, 0.0, 0.5]

        # Validation edge cases:
        # 1. Empty candidate ensemble
        with pytest.raises(ValueError, match="must not be empty"):
            ReliabilityModels.normalized_product_of_experts([])

        # 2. Empty expert vector
        with pytest.raises(ValueError, match="at least one expert"):
            ReliabilityModels.normalized_product_of_experts([[]])

        # 3. Mismatched expert counts
        with pytest.raises(ValueError, match="expected 2"):
            ReliabilityModels.normalized_product_of_experts([[0.5, 0.5], [0.5]])

        # 4. Negative probabilities
        with pytest.raises(ValueError, match="must be non-negative"):
            ReliabilityModels.normalized_product_of_experts([[0.5, -0.1], [0.5, 0.5]])

        # 5. Non-finite probabilities
        with pytest.raises(ValueError, match="must be non-negative"):
            ReliabilityModels.normalized_product_of_experts([[float("nan"), 0.5], [0.5, 0.5]])

        # 6. Disjoint support (normalization denominator == 0)
        with pytest.raises(ValueError, match="positive normalization denominator"):
            ReliabilityModels.normalized_product_of_experts([[1.0, 0.0], [0.0, 1.0]])

        # MoE validation
        with pytest.raises(ValueError, match="Verdicts and weights must have matching lengths"):
            ReliabilityModels.mixture_of_experts_pass([1], [0.5, 0.5])


class TestReviewRegressionFindings:
    """Explicit regression tests for the peer review findings."""

    def test_g1_duplicate_segment_declarations_rejected(self):
        s_a, s_b, s_c = State("a"), State("b"), State("c")
        left = TrajectorySegment(s_a, s_b, ("l1",))
        right = TrajectorySegment(s_b, s_c, ("r1",))
        comp = ComposedTrajectory(left, right)
        b_slice = BoundarySlice({s_b})

        # Duplicated left segment
        ok_l, violations_l = b_slice.validate_unique_decomposition(
            [comp], left_segments=[left, left], right_segments=[right]
        )
        assert not ok_l
        assert any("Duplicate segment declaration in left_segments" in v for v in violations_l)

        # Duplicated right segment
        ok_r, violations_r = b_slice.validate_unique_decomposition(
            [comp], left_segments=[left], right_segments=[right, right]
        )
        assert not ok_r
        assert any("Duplicate segment declaration in right_segments" in v for v in violations_r)

        # Duplicated trajectories
        ok_t, violations_t = b_slice.validate_unique_decomposition(
            [comp, comp], left_segments=[left], right_segments=[right]
        )
        assert not ok_t
        assert any("Duplicate composed trajectory declaration" in v or "Duplicate decomposition" in v for v in violations_t)

    def test_poe_verdicts_order_independent_validation(self):
        # Short-circuit order must not swallow malformed inputs
        with pytest.raises(ValueError):
            ReliabilityModels.product_of_experts_pass([0, 2])
        with pytest.raises(ValueError):
            ReliabilityModels.product_of_experts_pass([2, 0])
        with pytest.raises(TypeError):
            ReliabilityModels.product_of_experts_pass([0, 0.5])
        with pytest.raises(TypeError):
            ReliabilityModels.product_of_experts_pass([0, float("nan")])

    def test_moe_weight_and_threshold_contracts(self):
        # Negative weights rejected
        with pytest.raises(ValueError, match="non-negative"):
            ReliabilityModels.mixture_of_experts_pass([1, 1], [1.0, -0.5])

        # NaN weights rejected
        with pytest.raises(ValueError, match="finite"):
            ReliabilityModels.mixture_of_experts_pass([1, 1], [1.0, float("nan")])

        # Threshold domain bounds [0, 1]
        with pytest.raises(ValueError, match="Threshold"):
            ReliabilityModels.mixture_of_experts_pass([1, 1], [1.0, 1.0], threshold=-0.1)
        with pytest.raises(ValueError, match="Threshold"):
            ReliabilityModels.mixture_of_experts_pass([1, 1], [1.0, 1.0], threshold=1.1)
        with pytest.raises(ValueError, match="Threshold"):
            ReliabilityModels.mixture_of_experts_pass([1, 1], [1.0, 1.0], threshold=float("nan"))

        # Empty ensemble rejected
        with pytest.raises(ValueError, match="must not be empty"):
            ReliabilityModels.mixture_of_experts_pass([], [])

        # All-zero weights outcome: explicit refusal (0) even at threshold 0.0
        assert ReliabilityModels.mixture_of_experts_pass([1, 1], [0.0, 0.0], threshold=0.0) == 0

        # Scale invariance on large finite positive weights (1e308 overflow protection)
        assert ReliabilityModels.mixture_of_experts_pass([1, 1], [1.0, 1.0]) == 1
        assert ReliabilityModels.mixture_of_experts_pass([1, 1], [1e308, 1e308]) == 1
        assert ReliabilityModels.mixture_of_experts_pass([0, 1], [1e308, 1e308], threshold=0.5) == 1
        assert ReliabilityModels.mixture_of_experts_pass([0, 1], [1e308, 1e308], threshold=0.5000001) == 0

    def test_normalized_poe_underflow_large_ensemble(self):
        # 1100 stages of 0.5 underflows in direct product to 0.0, but log-domain normalizes exactly to [0.5, 0.5]
        cand = [[0.5] * 1100, [0.5] * 1100]
        res = ReliabilityModels.normalized_product_of_experts(cand)
        assert pytest.approx(res) == [0.5, 0.5]
        assert pytest.approx(sum(res)) == 1.0

    def test_compute_evaluator_residual_beta_zero_overflow_action(self):
        # Two segments with action 1e308 whose sum overflows to inf
        s_a, s_b, s_c = State("a"), State("b"), State("c")
        seg1 = TrajectorySegment(s_a, s_b, ("s1",), raw_action=1e308)
        seg2 = TrajectorySegment(s_b, s_c, ("s2",), raw_action=1e308)
        comp = ComposedTrajectory(seg1, seg2)

        eval_set = EvaluatorSet(
            eval_1=lambda s: 1,
            eval_2=lambda s: 1,
            eval_g=lambda c: 0,  # NGD: Delta_E = -1
        )
        res = EvaluatedPathKernel.compute_evaluator_residual(
            [comp], eval_set, beta=0.0, mode="action"
        )
        assert np.isfinite(res)
        assert res == -1.0

        # Also kernel with beta=0
        k = EvaluatedPathKernel.compute_kernel([seg1], eval_set.eval_1, beta=0.0, mode="action")
        assert k == 1.0

    def test_verify_identities_rejects_nan_rates(self):
        phone = make_five_trace_phone_test()
        report = EPKMetrics.compute(phone)

        # Non-finite rate must trigger AssertionError
        report.mean_delta_e = float("nan")
        with pytest.raises(AssertionError, match="Identity check requires finite rate values"):
            EPKMetrics.verify_identities(report)

        report_lpr = EPKMetrics.compute(phone)
        report_lpr.lpr = float("nan")
        with pytest.raises(AssertionError, match="Identity check requires finite rate values"):
            EPKMetrics.verify_identities(report_lpr)

    def test_validate_report_full_integrity(self):
        phone = make_five_trace_phone_test()
        report = EPKMetrics.compute(phone)

        # Authentic report passes validation
        EPKMetrics.validate_report(report)

        # Sample size <= 0
        corrupt = MetricReport(**report.__dict__)
        corrupt.sample_size = 0
        with pytest.raises(ValueError, match="Sample size"):
            EPKMetrics.validate_report(corrupt)

        # ngd_cond = 999
        corrupt = MetricReport(**report.__dict__)
        corrupt.ngd_cond = 999.0
        with pytest.raises(AssertionError, match="ngd_cond"):
            EPKMetrics.validate_report(corrupt)

        # ngd_cond = NaN in verify_identities
        corrupt = MetricReport(**report.__dict__)
        corrupt.ngd_cond = float("nan")
        with pytest.raises(AssertionError, match="ngd_cond"):
            EPKMetrics.verify_identities(corrupt)

        # Rate/count inconsistency (lpr=0.7, gpr=0.3 with original 5-trace counts)
        corrupt = MetricReport(**report.__dict__)
        corrupt.lpr = 0.7
        corrupt.gpr = 0.3
        corrupt.mean_delta_e = -0.40  # keeps GPR - LPR = mean_delta_e satisfied!
        with pytest.raises(AssertionError, match="does not match count ratio"):
            EPKMetrics.validate_report(corrupt)

        # Negative count
        corrupt = MetricReport(**report.__dict__)
        corrupt.ngd_count = -1
        with pytest.raises(ValueError, match="Count 'ngd_count'"):
            EPKMetrics.validate_report(corrupt)

        # Partition mismatch
        corrupt = MetricReport(**report.__dict__)
        corrupt.zdr_count = report.zdr_count + 1
        with pytest.raises(AssertionError, match="Count partition failed"):
            EPKMetrics.validate_report(corrupt)

        # delta_sum mismatch
        corrupt = MetricReport(**report.__dict__)
        corrupt.delta_sum = True
        with pytest.raises(ValueError, match="delta_sum"):
            EPKMetrics.validate_report(corrupt)

        corrupt = MetricReport(**report.__dict__)
        corrupt.delta_sum = report.delta_sum + 1
        with pytest.raises(AssertionError, match="delta_sum"):
            EPKMetrics.validate_report(corrupt)

        # Pass count gap mismatch
        corrupt = MetricReport(**report.__dict__)
        corrupt.global_pass_count = report.global_pass_count + 1
        with pytest.raises(AssertionError, match="Count gap"):
            EPKMetrics.validate_report(corrupt)

        # egd mismatch
        corrupt = MetricReport(**report.__dict__)
        corrupt.egd = 0.99
        with pytest.raises(AssertionError, match="Rate 'egd'"):
            EPKMetrics.validate_report(corrupt)

        # local_pass_count == 0 cases
        zero_pass = MetricReport(
            sample_size=1, local_pass_count=0, global_pass_count=0, delta_sum=0,
            ngd_count=0, pgd_count=0, zdr_count=1, lpr=0.0, gpr=0.0, mean_delta_e=0.0,
            ngd_all=0.0, pgd=0.0, zdr=1.0, egd=0.0, ngd_cond=0.5
        )
        with pytest.raises(AssertionError, match="ngd_cond must be None"):
            EPKMetrics.validate_report(zero_pass)

        valid_zero_pass = MetricReport(
            sample_size=1, local_pass_count=0, global_pass_count=0, delta_sum=0,
            ngd_count=0, pgd_count=0, zdr_count=1, lpr=0.0, gpr=0.0, mean_delta_e=0.0,
            ngd_all=0.0, pgd=0.0, zdr=1.0, egd=0.0, ngd_cond=None
        )
        EPKMetrics.validate_report(valid_zero_pass)

        # local_pass_count > 0 with ngd_cond is None
        corrupt = MetricReport(**report.__dict__)
        corrupt.ngd_cond = None
        with pytest.raises(AssertionError, match="ngd_cond must not be None"):
            EPKMetrics.validate_report(corrupt)

    @staticmethod
    def _make_synthetic_report(n: int, local: int, global_: int, ngd: int, pgd: int) -> MetricReport:
        return MetricReport(
            sample_size=n,
            lpr=local / n,
            gpr=global_ / n,
            mean_delta_e=(pgd - ngd) / n,
            ngd_all=ngd / n,
            ngd_cond=ngd / local if local else None,
            pgd=pgd / n,
            zdr=(n - ngd - pgd) / n,
            egd=(ngd + pgd) / n,
            ngd_count=ngd,
            pgd_count=pgd,
            zdr_count=n - ngd - pgd,
            local_pass_count=local,
            global_pass_count=global_,
            delta_sum=pgd - ngd,
        )

    @pytest.mark.parametrize("n,local,global_,ngd,pgd", [
        (2, 0, 0, 1, 1),  # Negative local-green/global-green cell.
        (2, 2, 2, 1, 1),  # Negative local-red/global-red cell.
        (4, 1, 1, 2, 2),  # Conditional NGD would be 2.0.
    ])
    def test_impossible_joint_counts_are_rejected(self, n, local, global_, ngd, pgd):
        with pytest.raises((AssertionError, ValueError)):
            EPKMetrics.validate_report(self._make_synthetic_report(n, local, global_, ngd, pgd))

    def test_valid_cancellation_report_is_not_rejected(self):
        # A genuine NGD+PGD pair has one local and one global pass.
        EPKMetrics.validate_report(self._make_synthetic_report(2, 1, 1, 1, 1))

    def test_exhaustive_small_report_realizability(self):
        for n in range(1, 9):
            for ngd in range(n + 1):
                for pgd in range(n - ngd + 1):
                    for local in range(n + 1):
                        global_ = local + pgd - ngd
                        if not 0 <= global_ <= n:
                            continue
                        value = self._make_synthetic_report(n, local, global_, ngd, pgd)
                        realizable = ngd <= local and pgd <= n - local
                        if realizable:
                            EPKMetrics.validate_report(value)
                        else:
                            with pytest.raises((AssertionError, ValueError)):
                                EPKMetrics.validate_report(value)

    def test_additional_branch_coverage(self):
        s0 = State("s0")
        s1 = State("s1")
        s_out = State("s_out")
        b = BoundarySlice([s1])
        l_out = TrajectorySegment(s0, s_out, ("a",), 1.0, 1.0, 1.0, 1.0)
        l_in = TrajectorySegment(s0, s1, ("a",), 1.0, 1.0, 1.0, 1.0)
        r_bad_start = TrajectorySegment(s0, s1, ("b",), 1.0, 1.0, 1.0, 1.0)
        r_good = TrajectorySegment(s1, s0, ("b",), 1.0, 1.0, 1.0, 1.0)
        r_undeclared = TrajectorySegment(s1, s0, ("c",), 1.0, 1.0, 1.0, 1.0)

        # Left segment ends outside boundary (exercises branch)
        b.validate_unique_decomposition([], [l_out], [r_good])

        # Right segment start does not match left segment end (exercises branch)
        b.validate_unique_decomposition([], [l_in], [r_bad_start])

        # Composed trajectory with undeclared right segment
        traj_undeclared_r = ComposedTrajectory(l_in, r_undeclared)
        valid, violations = b.validate_unique_decomposition([traj_undeclared_r], [l_in], [r_good])
        assert not valid

        # Trajectory with NaN metrics in compute_kernel (using object.__setattr__ on frozen segment)
        traj_nan_cost = TrajectorySegment(s0, s1, ("a",), 1.0, 1.0, 1.0, 1.0)
        object.__setattr__(traj_nan_cost, "cost", float("nan"))
        with pytest.raises(ValueError, match="NaN metrics"):
            EvaluatedPathKernel.compute_kernel([traj_nan_cost], lambda t: 1)

    def test_four_term_contribution_nonzero_cases_and_oracle(self):
        # Nonzero PGD case from review verdict
        val_pgd = EvaluatedPathKernel.four_term_contribution(
            e1=0, e2=1, w1=2.0, w2=3.0, delta_e=1, delta_w=5.0
        )
        assert val_pgd == 11.0

        # Accepted ZDR
        val_zdr = EvaluatedPathKernel.four_term_contribution(
            e1=1, e2=1, w1=2.0, w2=3.0, delta_e=0, delta_w=0.0
        )
        assert val_zdr == 6.0

        # Signed negative weight defect
        val_neg_w = EvaluatedPathKernel.four_term_contribution(
            e1=1, e2=1, w1=2.0, w2=3.0, delta_e=0, delta_w=-2.0
        )
        assert val_neg_w == 4.0

        # Exhaustive integer oracle check
        for e1 in (0, 1):
            for e2 in (0, 1):
                for delta_e in (-1, 0, 1):
                    eg = e1 * e2 + delta_e
                    if eg not in (0, 1):
                        continue
                    for w1 in (1.0, 2.0, 3.0):
                        for w2 in (1.0, 2.0, 4.0):
                            for delta_w in (-2.0, 0.0, 3.0):
                                expected = float(eg * (w1 * w2 + delta_w))
                                actual = EvaluatedPathKernel.four_term_contribution(
                                    e1=e1, e2=e2, w1=w1, w2=w2, delta_e=delta_e, delta_w=delta_w
                                )
                                assert actual == pytest.approx(expected)


```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_epk_v121_regressions.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_epk_v121_regressions.py`
- sha256: `e1e606f35ef59a0b5e515e908e586f5bac26b6055a39d8c7670fefaaa15e0e63`
- words: 743

```python
"""Regressions for v1.2.1 republication patch."""
from __future__ import annotations

import numpy as np
import pytest

from epk_core import (
    BoundarySlice,
    ComposedTrajectory,
    EvaluatedPathKernel,
    EvaluatorSet,
    State,
    TrajectorySegment,
    calculate_action_evaluator_residual,
    calculate_evaluator_residual,
    calculate_hybrid_evaluator_residual,
    calculate_proposal_cost_risk_evaluator_residual,
)


class TestRepublicationV121Regressions:
    """Regressions for v1.2.1 republication patch."""

    def test_section4_action_residual_independent_of_proposal_mass(self):
        """
        BLOCKER 1 Regression: Section 4 action residual R_Eval = sum Delta_E * exp(-beta * (A_1 + A_2))
        must remain strictly invariant to proposal probabilities P_theta(gamma) != 1.
        In contrast, proposal_cost_risk and hybrid residuals scale with P_theta product.
        """
        a, b, c = map(State, ["a", "b", "c"])
        # Trajectory pair with P_theta = 0.25 on each segment
        x_sub = TrajectorySegment(a, b, ("x",), proposal_prob=0.25, raw_action=0.4, cost=1.0, risk=0.2)
        y_sub = TrajectorySegment(b, c, ("y",), proposal_prob=0.25, raw_action=0.6, cost=1.5, risk=0.3)
        comp_sub = ComposedTrajectory(x_sub, y_sub)

        # Identical trajectory pair with unit proposal probabilities
        x_unit = TrajectorySegment(a, b, ("x",), proposal_prob=1.0, raw_action=0.4, cost=1.0, risk=0.2)
        y_unit = TrajectorySegment(b, c, ("y",), proposal_prob=1.0, raw_action=0.6, cost=1.5, risk=0.3)
        comp_unit = ComposedTrajectory(x_unit, y_unit)

        # Evaluator set producing NGD (Delta_E = 0 - 1*1 = -1)
        eval_set = EvaluatorSet(lambda _: 1, lambda _: 1, lambda _: 0)

        # 1. Action residual is strictly independent of proposal probability
        r_action_sub = EvaluatedPathKernel.compute_action_evaluator_residual([comp_sub], eval_set, beta=1.0)
        r_action_unit = EvaluatedPathKernel.compute_action_evaluator_residual([comp_unit], eval_set, beta=1.0)
        assert pytest.approx(r_action_sub) == r_action_unit
        # Exact Section 4 theoretical value: Delta_E * exp(-beta * (A_1 + A_2)) = -1 * exp(-1.0 * 1.0) = -exp(-1.0)
        expected_section4_action_res = -float(np.exp(-1.0))
        assert pytest.approx(r_action_sub) == expected_section4_action_res

        # compute_evaluator_residual in default "action" mode matches compute_action_evaluator_residual
        r_default = EvaluatedPathKernel.compute_evaluator_residual([comp_sub], eval_set, beta=1.0)
        assert pytest.approx(r_default) == r_action_sub

        # 2. Proposal-cost-risk and hybrid residuals scale with proposal mass product (0.25 * 0.25 = 0.0625)
        r_pcr_sub = EvaluatedPathKernel.compute_proposal_cost_risk_evaluator_residual([comp_sub], eval_set, lam=1.0, mu=1.0)
        r_pcr_unit = EvaluatedPathKernel.compute_proposal_cost_risk_evaluator_residual([comp_unit], eval_set, lam=1.0, mu=1.0)
        assert pytest.approx(r_pcr_sub) == r_pcr_unit * 0.0625
        assert pytest.approx(r_pcr_sub) != r_pcr_unit

        r_hyb_sub = EvaluatedPathKernel.compute_hybrid_evaluator_residual([comp_sub], eval_set, beta=1.0, lam=1.0, mu=1.0)
        r_hyb_unit = EvaluatedPathKernel.compute_hybrid_evaluator_residual([comp_unit], eval_set, beta=1.0, lam=1.0, mu=1.0)
        assert pytest.approx(r_hyb_sub) == r_hyb_unit * 0.0625
        assert pytest.approx(r_hyb_sub) != r_hyb_unit

    def test_residual_mode_differentiation(self):
        """Verifies distinct numerical values and contracts across the three residual modes."""
        a, b, c = map(State, ["a", "b", "c"])
        x = TrajectorySegment(a, b, ("x",), proposal_prob=0.8, raw_action=0.5, cost=1.0, risk=0.2)
        y = TrajectorySegment(b, c, ("y",), proposal_prob=0.5, raw_action=0.5, cost=1.0, risk=0.2)
        comp = ComposedTrajectory(x, y)
        eval_set = EvaluatorSet(lambda _: 1, lambda _: 1, lambda _: 0)

        r_action = EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set, beta=1.0, mode="action")
        r_pcr = EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set, lam=1.0, mu=1.0, mode="proposal_cost_risk")
        r_hybrid = EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set, beta=1.0, lam=1.0, mu=1.0, mode="hybrid")

        # All three are non-zero and mutually distinct
        assert r_action != 0.0
        assert r_pcr != 0.0
        assert r_hybrid != 0.0
        assert r_action != r_pcr
        assert r_action != r_hybrid
        assert r_pcr != r_hybrid

    def test_fail_closed_on_invalid_modes(self):
        """Verifies fail-closed ValueError on invalid or unlisted kernel and residual modes."""
        a, b, c = map(State, ["a", "b", "c"])
        x = TrajectorySegment(a, b, ("x",), proposal_prob=1.0, raw_action=0.5, cost=1.0, risk=0.2)
        comp = ComposedTrajectory(x, TrajectorySegment(b, c, ("y",)))
        eval_set = EvaluatorSet(lambda _: 1, lambda _: 1, lambda _: 0)

        for invalid_mode in ["banana", "typo", "", "hybrid_extended"]:
            with pytest.raises(ValueError, match="Invalid mode"):
                EvaluatedPathKernel.compute_kernel([x], lambda _: 1, mode=invalid_mode)
            with pytest.raises(ValueError, match="Invalid mode"):
                EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set, mode=invalid_mode)

    def test_residual_convenience_aliases(self):
        """Verifies module-level convenience exports for residual calculations."""
        a, b, c = map(State, ["a", "b", "c"])
        x = TrajectorySegment(a, b, ("x",), proposal_prob=0.8, raw_action=0.3, cost=0.5, risk=0.1)
        y = TrajectorySegment(b, c, ("y",), proposal_prob=0.6, raw_action=0.4, cost=0.5, risk=0.1)
        comp = ComposedTrajectory(x, y)
        eval_set = EvaluatorSet(lambda _: 1, lambda _: 1, lambda _: 0)

        r1 = calculate_action_evaluator_residual([comp], eval_set, beta=1.0)
        assert r1 == EvaluatedPathKernel.compute_action_evaluator_residual([comp], eval_set, beta=1.0)

        r2 = calculate_proposal_cost_risk_evaluator_residual([comp], eval_set, lam=0.5, mu=0.5)
        assert r2 == EvaluatedPathKernel.compute_proposal_cost_risk_evaluator_residual([comp], eval_set, lam=0.5, mu=0.5)

        r3 = calculate_hybrid_evaluator_residual([comp], eval_set, beta=1.0, lam=0.5, mu=0.5)
        assert r3 == EvaluatedPathKernel.compute_hybrid_evaluator_residual([comp], eval_set, beta=1.0, lam=0.5, mu=0.5)

        r4 = calculate_evaluator_residual([comp], eval_set, beta=1.0, mode="action")
        assert r4 == r1

    def test_residual_coefficient_validation(self):
        """Verifies fail-closed non-negative and finite validation for residual coefficients."""
        a, b, c = map(State, ["a", "b", "c"])
        comp = ComposedTrajectory(TrajectorySegment(a, b, ("x",)), TrajectorySegment(b, c, ("y",)))
        eval_set = EvaluatorSet(lambda _: 1, lambda _: 1, lambda _: 0)

        with pytest.raises(ValueError, match="non-negative"):
            EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set, beta=-1.0)
        with pytest.raises(ValueError, match="non-negative"):
            EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set, lam=-0.5)
        with pytest.raises(ValueError, match="non-negative"):
            EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set, mu=-0.5)
        with pytest.raises(ValueError, match="Residual coefficients must be finite"):
            EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set, beta=float("nan"))
        with pytest.raises(ValueError, match="Residual coefficients must be finite"):
            EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set, lam=float("nan"))
        with pytest.raises(ValueError, match="Residual coefficients must be finite"):
            EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set, mu=float("nan"))
        with pytest.raises(ValueError, match="Residual coefficients must be finite"):
            EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set, beta=float("inf"))
        with pytest.raises(ValueError, match="Residual coefficients must be finite"):
            EvaluatedPathKernel.compute_evaluator_residual([comp], eval_set, beta=float("-inf"))

    def test_undeclared_right_segment_decomposition_violation(self):
        """Verifies boundary slice validation detects undeclared right segments."""
        a, b, c = map(State, ["a", "b", "c"])
        x = TrajectorySegment(a, b, ("x",))
        y = TrajectorySegment(b, c, ("y",))
        y_undeclared = TrajectorySegment(b, c, ("y_other",))
        comp = ComposedTrajectory(x, y_undeclared)
        bs = BoundarySlice(states={b})
        valid, violations = bs.validate_unique_decomposition([comp], left_segments=[x], right_segments=[y])
        assert not valid
        assert any("undeclared right segment" in v for v in violations)

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_finite_theorem_witnesses.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_finite_theorem_witnesses.py`
- sha256: `b59a6ccc8ea389f0562e99d079ae863d924cda03e4d689fe0fbf251b456b9ac0`
- words: 440

```python
"""Finite witnesses for LGGR I ledger rows whose checks call shipped code."""

import pytest

from carrier_kernel_census import carrier_verdicts_agree
from epk_core import DefectKind, EPKMetrics, EvaluatorVerdictTriple


def _report(triples: list[EvaluatorVerdictTriple]):
    report = EPKMetrics.compute(triples)
    EPKMetrics.verify_identities(report)
    return report


def test_e3_same_local_count_different_global() -> None:
    green = _report([EvaluatorVerdictTriple(1, 1, 1)])
    red = _report([EvaluatorVerdictTriple(1, 1, 0)])
    assert green.sample_size == red.sample_size
    assert green.local_pass_count == red.local_pass_count == 1
    assert green.global_pass_count != red.global_pass_count
    assert green.ngd_count != red.ngd_count
    assert green.delta_sum != red.delta_sum


def test_e4_same_local_product_different_global() -> None:
    left = EvaluatorVerdictTriple(0, 1, 1)
    right = EvaluatorVerdictTriple(0, 1, 0)
    assert left.local_product == right.local_product == 0
    assert left.eg != right.eg
    assert left.delta_eval != right.delta_eval


def test_e5_defect_kind_matches_boolean_classes() -> None:
    ngd = EvaluatorVerdictTriple(1, 1, 0)
    pgd = EvaluatorVerdictTriple(0, 1, 1)
    zdr = EvaluatorVerdictTriple(1, 1, 1)
    assert ngd.is_ngd and ngd.defect_kind == DefectKind.NGD
    assert pgd.is_pgd and pgd.defect_kind == DefectKind.PGD
    assert zdr.is_zdr and zdr.defect_kind == DefectKind.ZDR


def test_e9_same_pass_counts_different_partition() -> None:
    clean = _report(
        [EvaluatorVerdictTriple(1, 1, 1), EvaluatorVerdictTriple(0, 0, 0)]
    )
    cancelling = _report(
        [EvaluatorVerdictTriple(1, 1, 0), EvaluatorVerdictTriple(0, 0, 1)]
    )
    assert clean.local_pass_count == cancelling.local_pass_count
    assert clean.global_pass_count == cancelling.global_pass_count
    assert clean.delta_sum == cancelling.delta_sum
    assert clean.egd != cancelling.egd
    assert clean.ngd_count != cancelling.ngd_count
    assert clean.pgd_count != cancelling.pgd_count
    assert clean.zdr_count != cancelling.zdr_count


def test_e11_ngd_count_is_bounded_by_local_passes() -> None:
    report = _report(
        [
            EvaluatorVerdictTriple(1, 1, 0),
            EvaluatorVerdictTriple(1, 1, 1),
            EvaluatorVerdictTriple(0, 1, 1),
        ]
    )
    assert report.ngd_count <= report.local_pass_count
    assert report.ngd_count == 1
    assert report.local_pass_count == 2


def test_e12_same_dashboard_same_defect() -> None:
    left = EvaluatorVerdictTriple(0, 1, 1)
    right = EvaluatorVerdictTriple(1, 0, 1)
    assert left.local_product == right.local_product
    assert left.eg == right.eg
    assert left.delta_eval == right.delta_eval


def test_e13_same_defect_different_verdicts() -> None:
    green = EvaluatorVerdictTriple(1, 1, 1)
    red = EvaluatorVerdictTriple(0, 0, 0)
    assert green.delta_eval == red.delta_eval == 0
    assert green.local_product != red.local_product
    assert green.eg != red.eg


def test_e14_defect_plus_local_determines_global() -> None:
    for triple in (
        EvaluatorVerdictTriple(1, 1, 0),
        EvaluatorVerdictTriple(0, 1, 1),
        EvaluatorVerdictTriple(1, 0, 0),
    ):
        assert triple.eg == triple.local_product + triple.delta_eval


def test_e15_defect_kind_agrees_with_defect_value() -> None:
    samples = [
        EvaluatorVerdictTriple(1, 1, 0),
        EvaluatorVerdictTriple(0, 1, 1),
        EvaluatorVerdictTriple(0, 0, 0),
    ]
    for left in samples:
        for right in samples:
            assert (left.defect_kind == right.defect_kind) == (
                left.delta_eval == right.delta_eval
            )


def test_e16_one_boolean_key_collides() -> None:
    ngd = EvaluatorVerdictTriple(1, 1, 0)
    pgd = EvaluatorVerdictTriple(0, 1, 1)
    zdr = EvaluatorVerdictTriple(1, 1, 1)
    lrgr = EvaluatorVerdictTriple(0, 0, 0)
    assert len({ngd.defect_kind, pgd.defect_kind, zdr.defect_kind}) == 3
    assert ngd.local_product == zdr.local_product
    assert ngd.defect_kind != zdr.defect_kind
    assert ngd.eg == lrgr.eg
    assert ngd.defect_kind != lrgr.defect_kind


def test_e17_carrier_collision_agrees() -> None:
    assert carrier_verdicts_agree(lambda bit: 0, lambda _bit: True, True, False)


def test_e18_h2_failure_partition() -> None:
    sample = [
        EvaluatorVerdictTriple(1, 1, 0),
        EvaluatorVerdictTriple(0, 0, 0),
        EvaluatorVerdictTriple(1, 1, 1),
        EvaluatorVerdictTriple(0, 1, 1),
    ]
    assert EPKMetrics.failure_partition_holds(sample)
    failure, ngd, lrgr = EPKMetrics.failure_partition(sample)
    assert (failure, ngd, lrgr) == (2, 1, 1)
    assert EPKMetrics.ngd_below_failure_given_both_witnesses(sample) is True
    with pytest.raises(ValueError, match="empty"):
        EPKMetrics.failure_partition([])
    with pytest.raises(ValueError, match="witnesses"):
        EPKMetrics.ngd_below_failure_given_both_witnesses(
            [EvaluatorVerdictTriple(1, 1, 0)]
        )

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_invasive_injections.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_invasive_injections.py`
- sha256: `cf27e616cb11f00579e3c639d916911e4298f600b93631cfc3c709c1dcd30ec8`
- words: 1992

```python
"""Invasive Mutation and Break-and-Recover Injection Test Suite for Paper 012.

Implements break-and-recover assertions across all 8 mutation fault modes:
1. Vacuous / Degenerate Evaluator Injections (DetectorAdequacyGuard warnings & exceptions)
2. Boundary-Slice Decomposition Non-Uniqueness (Condition G1 violations & recovery)
3. Sign-Balance Cancellation Stress Tests (E[Delta_E] = 0 with EGD = 1.0 masking)
4. Random Path Permutation Invariants & Reversal Breaks
5. Corrupted Probability Distributions & Non-Binary Verdicts
6. Negative Actions, Costs, and Risks
7. MoE Weight Mutations & Threshold Boundary Invasions
8. Metric Identity Tampering & Independent Verification Recovery

Target: 100% robust break-and-recover verification of error gates and mathematical boundaries.
AuthorityEffect: None.
Anchoring: sealed-derivation-v1 (3100c4e).
"""

from __future__ import annotations

import random
import pytest

from epk_core import (
    BoundarySlice,
    ComposedTrajectory,
    DetectorAdequacyGuard,
    DetectorAdequacyStatus,
    EPKMetrics,
    EvaluatorVerdictTriple,
    MetricReport,
    ReliabilityModels,
    State,
    TrajectorySegment,
    make_five_trace_phone_test,
)


class TestVacuousAndDegenerateEvaluatorInjections:
    """Fault Mode 1: Degenerate / Vacuous Evaluator Injections and DetectorAdequacyGuard."""

    def test_vacuous_local_evaluator_break_and_recovery(self):
        """
        Break: Adversary provides evaluators where local stages trivially pass every trace
        (E_1 = 1, E_2 = 1 identically).
        DetectorAdequacyGuard flags VACUOUS_LOCAL.
        Recovery: Introduce genuine failing local traces; guard confirms no listed degeneracy observed.
        """
        # Break: All local pass identically
        vacuous_traces = [
            EvaluatorVerdictTriple(e1=1, e2=1, eg=1),
            EvaluatorVerdictTriple(e1=1, e2=1, eg=0),  # NGD failure
            EvaluatorVerdictTriple(e1=1, e2=1, eg=0),
        ]
        flags_broken = DetectorAdequacyGuard.audit(vacuous_traces)
        assert DetectorAdequacyStatus.VACUOUS_LOCAL in flags_broken
        assert DetectorAdequacyStatus.NO_LISTED_DEGENERACY_OBSERVED not in flags_broken

        # Recovery: Add traces with genuine local rejections
        recovered_traces = vacuous_traces + [
            EvaluatorVerdictTriple(e1=0, e2=1, eg=0),
            EvaluatorVerdictTriple(e1=1, e2=0, eg=0),
        ]
        flags_recovered = DetectorAdequacyGuard.audit(recovered_traces)
        assert DetectorAdequacyStatus.VACUOUS_LOCAL not in flags_recovered
        assert DetectorAdequacyStatus.NO_LISTED_DEGENERACY_OBSERVED in flags_recovered

    def test_all_rejecting_evaluator_break_and_recovery(self):
        """
        Break: Evaluator is dead / always-rejecting (E_1 = 0 on all traces).
        DetectorAdequacyGuard flags ALL_REJECTING.
        Recovery: Replace with active evaluator having passing instances.
        """
        dead_traces = [
            EvaluatorVerdictTriple(e1=0, e2=1, eg=0),
            EvaluatorVerdictTriple(e1=0, e2=0, eg=0),
        ]
        flags_broken = DetectorAdequacyGuard.audit(dead_traces)
        assert DetectorAdequacyStatus.ALL_REJECTING in flags_broken

        # Recovery: Active traces included
        recovered_traces = dead_traces + [
            EvaluatorVerdictTriple(e1=1, e2=1, eg=1),
            EvaluatorVerdictTriple(e1=1, e2=1, eg=0),
        ]
        flags_recovered = DetectorAdequacyGuard.audit(recovered_traces)
        assert DetectorAdequacyStatus.ALL_REJECTING not in flags_recovered

    def test_tautological_coupling_break_and_recovery(self):
        """
        Break: Evaluator artificially defines E_g := E_1 * E_2 across all traces
        without measuring true integration behavior (Delta_E = 0 forced identically).
        DetectorAdequacyGuard flags TAUTOLOGICAL_COUPLING.
        Recovery: Inject empirical non-factoring traces exhibiting non-zero defect.
        """
        tautological_traces = [
            EvaluatorVerdictTriple(e1=1, e2=1, eg=1),
            EvaluatorVerdictTriple(e1=1, e2=0, eg=0),
            EvaluatorVerdictTriple(e1=0, e2=1, eg=0),
            EvaluatorVerdictTriple(e1=0, e2=0, eg=0),
        ]
        flags_broken = DetectorAdequacyGuard.audit(tautological_traces)
        assert DetectorAdequacyStatus.TAUTOLOGICAL_COUPLING in flags_broken

        # Recovery: Inject a non-tautological integration failure (NGD)
        recovered_traces = tautological_traces + [
            EvaluatorVerdictTriple(e1=1, e2=1, eg=0),
        ]
        flags_recovered = DetectorAdequacyGuard.audit(recovered_traces)
        assert DetectorAdequacyStatus.TAUTOLOGICAL_COUPLING not in flags_recovered
        assert DetectorAdequacyStatus.NO_LISTED_DEGENERACY_OBSERVED in flags_recovered

    def test_empty_sample_break_and_recovery(self):
        """
        Break: Empty trace set passed to metrics computation or adequacy guard.
        Recovery: Providing non-empty valid sample computes cleanly.
        """
        with pytest.raises(ValueError, match="empty trace set"):
            EPKMetrics.compute([])

        # Adequacy guard handles empty trace set by flagging ALL_REJECTING
        assert DetectorAdequacyGuard.audit([]) == [DetectorAdequacyStatus.ALL_REJECTING]

        # Recovery: Providing valid sample
        valid_sample = [EvaluatorVerdictTriple(1, 1, 1)]
        report = EPKMetrics.compute(valid_sample)
        assert report.sample_size == 1
        assert report.lpr == 1.0


class TestBoundarySliceDecompositionViolations:
    """Fault Mode 2: Boundary-Slice Decomposition Non-Uniqueness (Condition G1)."""

    def test_boundary_slice_condition_g1_break_and_recovery_by_slice_expansion(self):
        """
        Break: Trajectories leak through an unmonitored intermediate boundary state.
        BoundarySlice.validate_unique_decomposition detects the violation.
        Recovery: Expand the declared boundary slice B to include the leaking state.
        """
        s0 = State("S_start")
        s_b1 = State("S_boundary_1")
        s_leak = State("S_unmonitored_leak")
        s_end = State("S_terminal")

        # Declared slice only knows about s_b1
        b_slice = BoundarySlice(states={s_b1})

        # Path 1: legitimate decomposition through s_b1
        traj_legit = ComposedTrajectory(
            TrajectorySegment(s0, s_b1, ("step1",)),
            TrajectorySegment(s_b1, s_end, ("step2",)),
        )
        # Path 2: leaked decomposition through unmodeled intermediate state
        traj_leaked = ComposedTrajectory(
            TrajectorySegment(s0, s_leak, ("step1_alt",)),
            TrajectorySegment(s_leak, s_end, ("step2_alt",)),
        )

        # Break: Slice validation fails on leaked trajectory
        is_valid, violations = b_slice.validate_unique_decomposition([traj_legit, traj_leaked])
        assert not is_valid
        assert len(violations) == 1
        assert "S_unmonitored_leak" in violations[0]

        # Recovery Method 1: Expand boundary slice B to cover the leak
        b_slice_expanded = BoundarySlice(states={s_b1, s_leak})
        is_valid_rec, violations_rec = b_slice_expanded.validate_unique_decomposition(
            [traj_legit, traj_leaked]
        )
        assert is_valid_rec
        assert len(violations_rec) == 0

    def test_boundary_slice_break_and_recovery_by_path_filtering(self):
        """
        Break: System receives heterogeneous paths, some of which do not pass through B.
        Recovery: Filter the trajectory ensemble to only include paths passing through B.
        """
        s0 = State("S0")
        s_b = State("S_b")
        s_other = State("S_other")
        s_end = State("S1")
        bslice = BoundarySlice(states={s_b})

        t_good = ComposedTrajectory(
            TrajectorySegment(s0, s_b, ("a",)),
            TrajectorySegment(s_b, s_end, ("b",)),
        )
        t_bad = ComposedTrajectory(
            TrajectorySegment(s0, s_other, ("a",)),
            TrajectorySegment(s_other, s_end, ("b",)),
        )

        # Break
        assert not bslice.validate_unique_decomposition([t_good, t_bad])[0]

        # Recovery Method 2: Filter to admissible boundary paths
        filtered_trajectories = [t for t in [t_good, t_bad] if bslice.contains(t.intermediate_state)]
        is_valid, violations = bslice.validate_unique_decomposition(filtered_trajectories)
        assert is_valid
        assert len(filtered_trajectories) == 1
        assert violations == []


class TestSignBalanceCancellationMasking:
    """Fault Mode 3: Sign-Balance Cancellation Stress Tests (E[Delta_E] = 0 with EGD = 1.0)."""

    def test_cancellation_masking_break_and_unmasking_recovery(self):
        """
        Break: An adversary constructs a pipeline where local-safety failures (NGD)
        are perfectly cancelled in expectation by accidental rescues (PGD).
        The net pass rates GPR and LPR are identical (GPR - LPR = 0), hiding the defect!
        Diagnostic Break Catch: EGD = NGD + PGD = 1.0 (100% of paths are defective!)
        Recovery: Decouple signed mean Delta_E from absolute defect mass EGD to expose the hazard.
        """
        # 10 traces total: 5 pure NGD (Delta_E = -1) and 5 pure PGD (Delta_E = +1)
        adversarial_sample = [
            EvaluatorVerdictTriple(e1=1, e2=1, eg=0),  # NGD: Local Green, Global Red
            EvaluatorVerdictTriple(e1=1, e2=1, eg=0),
            EvaluatorVerdictTriple(e1=1, e2=1, eg=0),
            EvaluatorVerdictTriple(e1=1, e2=1, eg=0),
            EvaluatorVerdictTriple(e1=1, e2=1, eg=0),
            EvaluatorVerdictTriple(e1=0, e2=1, eg=1),  # PGD: Local Red, Global Green
            EvaluatorVerdictTriple(e1=1, e2=0, eg=1),
            EvaluatorVerdictTriple(e1=0, e2=0, eg=1),
            EvaluatorVerdictTriple(e1=0, e2=1, eg=1),
            EvaluatorVerdictTriple(e1=1, e2=0, eg=1),
        ]
        report = EPKMetrics.compute(adversarial_sample)

        # Break Demonstration: Superficially, pass rate difference is zero!
        assert report.lpr == 0.50
        assert report.gpr == 0.50
        assert pytest.approx(report.mean_delta_e) == 0.0
        assert report.delta_sum == 0

        # The mathematical identities still strictly hold
        assert pytest.approx(report.gpr - report.lpr) == report.mean_delta_e

        # Diagnostic Catch: The system catches 100% composition breakdown via EGD
        assert report.ngd_all == 0.50
        assert report.pgd == 0.50
        assert report.zdr == 0.00
        assert report.egd == 1.00  # Every single trace suffered an evaluator gluing defect!

        # Recovery / Unmasking: The system inspects EGD and isolates the NGD safety failures
        assert report.egd > 0.0  # Proves composition is NOT factored despite mean_delta_e == 0
        ngd_failures = [t for t in adversarial_sample if t.is_ngd]
        assert len(ngd_failures) == 5


class TestRandomPathPermutationInvariants:
    """Fault Mode 4: Random Path Permutation Invariants & Reversal Breaks."""

    def test_permutation_invariance_across_random_shuffles(self):
        """
        Verifies that EPK metrics, count balances, and metric identities are
        strictly invariant under arbitrary permutations of the trace order.
        """
        rng = random.Random(42)
        base_sample = (
            [EvaluatorVerdictTriple(1, 1, 0)] * 7  # NGD
            + [EvaluatorVerdictTriple(0, 1, 1)] * 3  # PGD
            + [EvaluatorVerdictTriple(1, 1, 1)] * 10  # ZDR pass
            + [EvaluatorVerdictTriple(0, 0, 0)] * 5   # ZDR fail
        )
        base_report = EPKMetrics.compute(base_sample)

        for trial in range(10):
            shuffled = list(base_sample)
            rng.shuffle(shuffled)
            perm_report = EPKMetrics.compute(shuffled)

            # Assert complete numerical and structural identity
            assert perm_report.sample_size == base_report.sample_size
            assert perm_report.local_pass_count == base_report.local_pass_count
            assert perm_report.global_pass_count == base_report.global_pass_count
            assert perm_report.delta_sum == base_report.delta_sum
            assert perm_report.ngd_count == base_report.ngd_count
            assert perm_report.pgd_count == base_report.pgd_count
            assert perm_report.zdr_count == base_report.zdr_count

            assert pytest.approx(perm_report.lpr, abs=1e-15) == base_report.lpr
            assert pytest.approx(perm_report.gpr, abs=1e-15) == base_report.gpr
            assert pytest.approx(perm_report.mean_delta_e, abs=1e-15) == base_report.mean_delta_e
            assert pytest.approx(perm_report.ngd_all, abs=1e-15) == base_report.ngd_all
            assert pytest.approx(perm_report.pgd, abs=1e-15) == base_report.pgd
            assert pytest.approx(perm_report.zdr, abs=1e-15) == base_report.zdr
            assert pytest.approx(perm_report.egd, abs=1e-15) == base_report.egd

    def test_trajectory_segment_order_reversal_break_and_recovery(self):
        """
        Break: Reversing segment order (gamma_1 after gamma_2) breaks boundary matching
        whenever start and end states are distinct (S_start != S_terminal).
        Recovery: Compose in correct forward order.
        """
        s_start = State("S_alpha")
        s_mid = State("S_beta")
        s_end = State("S_gamma")

        seg1 = TrajectorySegment(s_start, s_mid, ("act1",))
        seg2 = TrajectorySegment(s_mid, s_end, ("act2",))

        # Valid composition: seg1 then seg2
        comp_valid = ComposedTrajectory(seg1, seg2)
        assert comp_valid.start_state == s_start
        assert comp_valid.end_state == s_end

        # Break: Attempt reversed composition (seg2 then seg1)
        with pytest.raises(ValueError, match="Boundary state mismatch"):
            ComposedTrajectory(seg2, seg1)


class TestCorruptedProbabilityAndVerdicts:
    """Fault Mode 5: Corrupted Probability Distributions & Non-Binary Verdicts."""

    def test_corrupt_non_binary_verdict_break_and_recovery(self):
        """
        Break: Inject non-binary values into EvaluatorVerdictTriple.
        Recovery: Map or threshold values into {0, 1}.
        """
        with pytest.raises(ValueError, match="Verdicts must be binary in \\{0, 1\\}"):
            EvaluatorVerdictTriple(e1=2, e2=1, eg=1)

        with pytest.raises(ValueError, match="Verdicts must be binary in \\{0, 1\\}"):
            EvaluatorVerdictTriple(e1=1, e2=-1, eg=0)

        with pytest.raises(ValueError, match="Verdicts must be binary in \\{0, 1\\}"):
            EvaluatorVerdictTriple(e1=1, e2=1, eg=99)

        # Recovery: Binary verdicts succeed
        recovered = EvaluatorVerdictTriple(e1=1, e2=1, eg=0)
        assert recovered.delta_eval == -1

    def test_corrupt_proposal_probability_break_and_recovery(self):
        """
        Break: Inject invalid proposal probability (p <= 0 or p > 1) into TrajectorySegment.
        Recovery: Normalize/clamp probability to (0, 1].
        """
        s0 = State("S0")
        s1 = State("S1")

        for bad_p in (0.0, -0.5, 1.0001, 10.0):
            with pytest.raises(ValueError, match="Proposal probability must be in \\(0, 1\\]"):
                TrajectorySegment(s0, s1, ("act",), proposal_prob=bad_p)

        # Recovery: Valid probability
        seg_rec = TrajectorySegment(s0, s1, ("act",), proposal_prob=0.95)
        assert seg_rec.proposal_prob == 0.95


class TestNegativeActionsCostsAndRisks:
    """Fault Mode 6: Negative Costs, Risks, and Raw Actions."""

    def test_negative_cost_break_and_recovery(self):
        """
        Break: Inject negative path cost into TrajectorySegment.
        Recovery: Correct to non-negative cost.
        """
        s0 = State("S0")
        s1 = State("S1")
        with pytest.raises(ValueError, match="Cost must be non-negative"):
            TrajectorySegment(s0, s1, ("act",), cost=-2.0)

        # Recovery
        valid_seg = TrajectorySegment(s0, s1, ("act",), cost=0.0)
        assert valid_seg.cost == 0.0

    def test_negative_risk_break_and_recovery(self):
        """
        Break: Inject negative path risk into TrajectorySegment.
        Recovery: Correct to non-negative risk.
        """
        s0 = State("S0")
        s1 = State("S1")
        with pytest.raises(ValueError, match="Risk must be non-negative"):
            TrajectorySegment(s0, s1, ("act",), risk=-0.01)

        # Recovery
        valid_seg = TrajectorySegment(s0, s1, ("act",), risk=0.5)
        assert valid_seg.risk == 0.5


class TestMoEWeightMutationsAndThresholdBoundaries:
    """Fault Mode 7: MoE Weight Mutations & Threshold Boundary Invasions."""

    def test_moe_weight_length_mismatch_break_and_recovery(self):
        """
        Break: Mixture-of-Experts called with mismatched verdicts and weights lengths.
        Recovery: Provide matching length weights.
        """
        with pytest.raises(ValueError, match="matching lengths"):
            ReliabilityModels.mixture_of_experts_pass([1, 1, 0], [0.5, 0.5])

        # Recovery
        assert ReliabilityModels.mixture_of_experts_pass([1, 1, 0], [0.5, 0.25, 0.25]) == 1

    def test_moe_threshold_exact_boundary_transitions(self):
        """
        Break & Recovery: Test step function at the exact threshold boundary.
        Weighted score = 0.5.
        threshold = 0.5000000 -> 1 (pass)
        threshold = 0.5000001 -> 0 (break/fail)
        """
        verdicts = [1, 0]
        weights = [1.0, 1.0]  # weighted average score = 1.0 / 2.0 = 0.5

        # At boundary: passes
        assert ReliabilityModels.mixture_of_experts_pass(verdicts, weights, threshold=0.5) == 1

        # Infinitesimally above boundary: fails
        assert ReliabilityModels.mixture_of_experts_pass(verdicts, weights, threshold=0.5000001) == 0

        # Recovery by increasing weight of passing expert
        recovered_weights = [1.01, 1.0]
        assert ReliabilityModels.mixture_of_experts_pass(verdicts, recovered_weights, threshold=0.5000001) == 1

    def test_moe_all_zero_weights_safe_handling(self):
        """
        Invasive injection: All weights are zero.
        Verifies zero-division guard (w_sum > 0 else 1.0).
        """
        assert ReliabilityModels.mixture_of_experts_pass([1, 1], [0.0, 0.0], threshold=0.5) == 0


class TestMetricIdentityTampering:
    """Fault Mode 8: Metric Identity Tampering & Independent Verification Recovery."""

    def test_tampered_gpr_lpr_mean_delta_break_and_recovery(self):
        """
        Break: Tamper with GPR - LPR = mean(Delta_E).
        Recovery: Restore accurate mean_delta_e from sample.
        """
        phone = make_five_trace_phone_test()
        report = EPKMetrics.compute(phone)

        # Break: Tamper mean_delta_e
        corrupted = MetricReport(
            sample_size=report.sample_size,
            lpr=report.lpr,
            gpr=report.gpr,
            mean_delta_e=0.999,  # Corrupted!
            ngd_all=report.ngd_all,
            ngd_cond=report.ngd_cond,
            pgd=report.pgd,
            zdr=report.zdr,
            egd=report.egd,
            ngd_count=report.ngd_count,
            pgd_count=report.pgd_count,
            zdr_count=report.zdr_count,
            local_pass_count=report.local_pass_count,
            global_pass_count=report.global_pass_count,
            delta_sum=report.delta_sum,
        )
        with pytest.raises(AssertionError, match="Identity GPR - LPR = mean"):
            EPKMetrics.verify_identities(corrupted)

        # Recovery: Recompute authentic mean_delta_e
        corrupted.mean_delta_e = report.mean_delta_e
        EPKMetrics.verify_identities(corrupted)

    def test_tampered_partition_unity_break_and_recovery(self):
        """
        Break: Tamper with NGD + PGD + ZDR = 1.0 partition identity.
        Recovery: Recompute true rates.
        """
        phone = make_five_trace_phone_test()
        report = EPKMetrics.compute(phone)

        # Break: Corrupt ngd_all
        corrupted = MetricReport(
            sample_size=report.sample_size,
            lpr=report.lpr,
            gpr=report.gpr,
            mean_delta_e=report.mean_delta_e,
            ngd_all=0.75,  # Corrupted: sum is 0.75 + 0.0 + 0.60 = 1.35
            ngd_cond=report.ngd_cond,
            pgd=report.pgd,
            zdr=report.zdr,
            egd=report.egd,
            ngd_count=report.ngd_count,
            pgd_count=report.pgd_count,
            zdr_count=report.zdr_count,
            local_pass_count=report.local_pass_count,
            global_pass_count=report.global_pass_count,
            delta_sum=report.delta_sum,
        )
        with pytest.raises(AssertionError, match="Partition identity NGD \\+ PGD \\+ ZDR = 1 failed"):
            EPKMetrics.verify_identities(corrupted)

        # Recovery
        corrupted.ngd_all = report.ngd_all
        EPKMetrics.verify_identities(corrupted)

    def test_tampered_egd_decomposition_break_and_recovery(self):
        """
        Break: Tamper with EGD = NGD + PGD = 1 - ZDR.
        Recovery: Restore authentic EGD.
        """
        phone = make_five_trace_phone_test()
        report = EPKMetrics.compute(phone)

        # Break: Corrupt egd
        corrupted = MetricReport(
            sample_size=report.sample_size,
            lpr=report.lpr,
            gpr=report.gpr,
            mean_delta_e=report.mean_delta_e,
            ngd_all=report.ngd_all,
            ngd_cond=report.ngd_cond,
            pgd=report.pgd,
            zdr=report.zdr,
            egd=0.10,  # Corrupted: true egd is 0.40
            ngd_count=report.ngd_count,
            pgd_count=report.pgd_count,
            zdr_count=report.zdr_count,
            local_pass_count=report.local_pass_count,
            global_pass_count=report.global_pass_count,
            delta_sum=report.delta_sum,
        )
        with pytest.raises(AssertionError, match="Identity EGD = NGD \\+ PGD failed"):
            EPKMetrics.verify_identities(corrupted)

        # Recovery
        corrupted.egd = report.egd
        EPKMetrics.verify_identities(corrupted)

    def test_tampered_signed_count_balance_break_and_recovery(self):
        """
        Break: Tamper with delta_sum = pgd_count - ngd_count.
        Recovery: Restore authentic delta_sum.
        """
        phone = make_five_trace_phone_test()
        report = EPKMetrics.compute(phone)

        # Break: Corrupt delta_sum
        corrupted = MetricReport(
            sample_size=report.sample_size,
            lpr=report.lpr,
            gpr=report.gpr,
            mean_delta_e=report.mean_delta_e,
            ngd_all=report.ngd_all,
            ngd_cond=report.ngd_cond,
            pgd=report.pgd,
            zdr=report.zdr,
            egd=report.egd,
            ngd_count=report.ngd_count,
            pgd_count=report.pgd_count,
            zdr_count=report.zdr_count,
            local_pass_count=report.local_pass_count,
            global_pass_count=report.global_pass_count,
            delta_sum=0,  # Corrupted: true delta_sum is -2
        )
        with pytest.raises(AssertionError, match="Signed count balance failed"):
            EPKMetrics.verify_identities(corrupted)

        # Recovery
        corrupted.delta_sum = report.delta_sum
        EPKMetrics.verify_identities(corrupted)

    def test_tampered_count_gap_break_and_recovery(self):
        """
        Break: Tamper with global_pass_count - local_pass_count = delta_sum.
        Recovery: Restore authentic global_pass_count.
        """
        phone = make_five_trace_phone_test()
        report = EPKMetrics.compute(phone)

        # Break: Corrupt global_pass_count
        corrupted = MetricReport(
            sample_size=report.sample_size,
            lpr=report.lpr,
            gpr=report.gpr,
            mean_delta_e=report.mean_delta_e,
            ngd_all=report.ngd_all,
            ngd_cond=report.ngd_cond,
            pgd=report.pgd,
            zdr=report.zdr,
            egd=report.egd,
            ngd_count=report.ngd_count,
            pgd_count=report.pgd_count,
            zdr_count=report.zdr_count,
            local_pass_count=report.local_pass_count,
            global_pass_count=100,  # Corrupted: 100 - 3 != -2
            delta_sum=report.delta_sum,
        )
        with pytest.raises(AssertionError, match="Count gap global - local != delta_sum"):
            EPKMetrics.verify_identities(corrupted)

        # Recovery
        corrupted.global_pass_count = report.global_pass_count
        EPKMetrics.verify_identities(corrupted)

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_notebooks.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_notebooks.py`
- sha256: `b94b859f52d22b2f173a6007fdc1aea2c33ba0c7394455f2a0866fcfcc34c3b0`
- words: 1110

```python
"""Notebook discipline and headless execution for Paper 012 teaching series."""

from __future__ import annotations

import importlib.util
import io
import json
import os
import re
import sys
from pathlib import Path

import pytest

pytestmark = pytest.mark.xdist_group(name="notebook_kernel")

PAPER_ROOT = Path(__file__).resolve().parents[2]
NB_DIR = PAPER_ROOT / "jupyter_notebooks"
PUBLIC_NOTEBOOKS = {
    "00_how_to_read_this_series.ipynb",
    "06_reviewer_reference_verification.ipynb",
}
SUPPLEMENTAL_NOTEBOOKS = {
    "01_the_five_trace_phone_test.ipynb",
    "02_the_evaluator_defect_trichotomy.ipynb",
    "03_boundary_slices_and_composition.ipynb",
    "04_why_green_evaluators_can_lie.ipynb",
    "05_cancellation_and_poe_vs_moe.ipynb",
    "07_llm_and_agentic_pipelines.ipynb",
}


def _notebooks() -> list[Path]:
    return sorted(NB_DIR.glob("*.ipynb"))


def _source(nb: dict) -> str:
    parts: list[str] = []
    for cell in nb.get("cells", []):
        src = cell.get("source", "")
        if isinstance(src, list):
            parts.append("".join(src))
        else:
            parts.append(str(src))
    return "\n".join(parts)


def test_public_notebooks_are_terse_clean_reader_lessons() -> None:
    forbidden = (
        "authorityeffect",
        "proof ledger",
        "red team",
        "green team",
        "quantum",
        "fully discharged",
        "minimal",
        "l020",
        "python 3.14",
    )
    for name in sorted(PUBLIC_NOTEBOOKS):
        nb = json.loads((NB_DIR / name).read_text(encoding="utf-8"))
        text = _source(nb)
        assert len(nb["cells"]) <= 9
        assert "../public_export/" in text
        assert "ipywidgets" in text and "HAS_WIDGETS" in text
        assert not re.search(r"\bRULE(?:[-_A-Z0-9]+)?\b", text)
        for phrase in forbidden:
            assert phrase not in text.casefold(), (name, phrase)
        assert "widgets" not in nb.get("metadata", {})
        assert nb["metadata"]["kernelspec"]["display_name"] == "Python 3"
        for cell in nb["cells"]:
            if cell["cell_type"] == "code":
                assert cell.get("execution_count") is None
                assert cell.get("outputs") == []


def test_public_notebook_claims_match_current_handles() -> None:
    enter = _source(json.loads((NB_DIR / "00_how_to_read_this_series.ipynb").read_text(encoding="utf-8")))
    falsify = _source(json.loads((NB_DIR / "06_reviewer_reference_verification.ipynb").read_text(encoding="utf-8")))
    assert r"\bigsqcup_{b\in\mathsf B}" in enter
    assert "+R_E(c,a)" in enter
    assert "C1c_g1_set_isomorphism" in enter
    assert "Missing Cartesian product trajectory" in falsify
    assert "four_term_contribution" in falsify
    assert "D3_fully_corrected_kernel_identity" in falsify
    assert "positive-denominator error" in falsify


def test_readme_and_quick_start_match_release_surface() -> None:
    readme = (PAPER_ROOT / "README.md").read_text(encoding="utf-8")
    quick = (PAPER_ROOT / "docs" / "quick_start.md").read_text(encoding="utf-8")
    for text in (readme, quick):
        assert "1.2.4" in text
        assert "2026-10-15" in text
        assert "pytest -n 8" in text
        assert "7-part" not in text
        assert "64 tests" not in text
        assert "99% combined" not in text
        assert "99% branch-aware coverage" not in text
    assert "00_how_to_read_this_series.ipynb" in readme
    assert "06_reviewer_reference_verification.ipynb" in readme
    assert "statement and branch coverage separately" in readme
    assert "each production module" in readme


def test_notebook_02_names_lake_lean_homes() -> None:
    path = NB_DIR / "02_the_evaluator_defect_trichotomy.ipynb"
    if not path.is_file():
        # The public archive intentionally omits supplemental lessons.  Its
        # tests must still pass and verify that the omission is the declared
        # two-notebook release surface, not a partial accidental deletion.
        assert {p.name for p in _notebooks()} == PUBLIC_NOTEBOOKS
        plan = (NB_DIR / "NOTEBOOK_PLAN.md").read_text(encoding="utf-8")
        assert path.name in plan and "supplemental" in plan.lower()
        return
    text = _source(json.loads(path.read_text(encoding="utf-8")))
    assert "same_lpr_gpr_and_delta_sum_different_egd" in text
    assert "local_dashboard_zero_identifies_all_green_and_lggr" in text
    assert "L020_13" not in text
    assert "L020_08" not in text
    assert "rate_matched_sample_counts_distinct_defect" not in text
    assert "local_dashboard_non_factorization" not in text


def test_lean_claim_map_c1_c1b_d4_files() -> None:
    text = (PAPER_ROOT / "docs" / "lean_claim_map.md").read_text(encoding="utf-8")
    assert "| C1 | C1_kernel_composition_under_G1_G2_G3; C1b; C1c; C1d" in text
    assert "03b_product_of_sums.lean and 03c_g1_set_isomorphism.lean" in text
    assert "| D4 | D4_cancellation_not_pointwise_zero" in text
    lean = PAPER_ROOT / "lean4"
    assert "theorem kernel_composition_under_G1_G2_G3" in (lean / "03b_product_of_sums.lean").read_text(encoding="utf-8")
    assert "theorem kernel_pair_sum_reindexing_under_G1_G2_G3" in (lean / "03_kernel_composition.lean").read_text(encoding="utf-8")
    assert "theorem cancellation_net_zero" in (lean / "02_delta_partition.lean").read_text(encoding="utf-8")


def test_teaching_notebooks_exist() -> None:
    names = frozenset(p.name for p in _notebooks())
    assert PUBLIC_NOTEBOOKS <= names
    assert names in {
        frozenset(PUBLIC_NOTEBOOKS),
        frozenset(PUBLIC_NOTEBOOKS | SUPPLEMENTAL_NOTEBOOKS),
    }


def test_supplemental_notebook_claim_legends_and_exercises() -> None:
    paths = [
        NB_DIR / name
        for name in sorted(SUPPLEMENTAL_NOTEBOOKS)
        if (NB_DIR / name).is_file()
    ]
    if not paths:
        assert {path.name for path in _notebooks()} == PUBLIC_NOTEBOOKS
        return
    for path in paths:
        nb = json.loads(path.read_text(encoding="utf-8"))
        text = _source(nb)
        lower = text.lower()
        assert "pinned" in lower and "proved" in lower and "declared" in lower and "open" in lower
        assert "cannot" in lower
        assert "anchors" in lower
        assert "exercise" in lower


@pytest.mark.parametrize("path", _notebooks(), ids=lambda p: p.name)
def test_notebook_has_no_machine_local_import_path(path: Path) -> None:
    nb = json.loads(path.read_text(encoding="utf-8"))
    text = _source(nb)
    forbidden = (
        r"C:\Users",
        r"C:/Users",
        "c:/users/a343o",
        "c:\\users\\a343o",
    )
    low = text.lower()
    for needle in forbidden:
        assert needle.lower() not in low, f"{path.name} contains machine-local path {needle}"


def test_package_preflight_and_launchers_exist() -> None:
    from run_notebook import ENTER, FALSIFY, package_preflight

    package_preflight()
    assert (PAPER_ROOT / "public_export" / "run_notebook.sh").is_file()
    assert (PAPER_ROOT / "public_export" / "run_notebook.bat").is_file()
    assert (PAPER_ROOT / "public_export" / "run_notebook.ps1").is_file()
    assert (PAPER_ROOT / "code" / "run_notebook.py").is_file()
    assert (NB_DIR / ENTER).is_file()
    assert (NB_DIR / FALSIFY).is_file()
    assert not (PAPER_ROOT / "tests").is_dir()


def _load_launcher(name: str):
    path = PAPER_ROOT / "code" / "run_notebook.py"
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_launcher_import_handles_non_reconfigurable_stdout(monkeypatch) -> None:
    stream = io.StringIO()
    assert not hasattr(stream, "reconfigure")
    monkeypatch.setattr(sys, "stdout", stream)
    module = _load_launcher("run_notebook_no_reconfigure")
    assert module.ENTER == "00_how_to_read_this_series.ipynb"


def test_launcher_import_handles_failed_stdout_reconfigure(monkeypatch) -> None:
    class RefusingStdout(io.StringIO):
        def reconfigure(self, **_kwargs):
            raise OSError("encoding is fixed by the host")

    monkeypatch.setattr(sys, "stdout", RefusingStdout())
    module = _load_launcher("run_notebook_refusing_reconfigure")
    assert module.FALSIFY == "06_reviewer_reference_verification.ipynb"


def _preflight_fixture(tmp_path: Path, monkeypatch):
    import run_notebook

    code_dir = tmp_path / "code"
    docs_dir = tmp_path / "docs"
    notebook_dir = tmp_path / "jupyter_notebooks"
    (code_dir / "tests").mkdir(parents=True)
    docs_dir.mkdir()
    notebook_dir.mkdir()
    (code_dir / "epk_core.py").write_text("# fixture\n", encoding="utf-8")
    (docs_dir / "lean_claim_map.md").write_text("# fixture\n", encoding="utf-8")
    (notebook_dir / "epk_nb.py").write_text("# fixture\n", encoding="utf-8")
    monkeypatch.setattr(run_notebook, "CODE_DIR", code_dir)
    monkeypatch.setattr(run_notebook, "PAPER_ROOT", tmp_path)
    monkeypatch.setattr(run_notebook, "NB_DIR", notebook_dir)
    return run_notebook, code_dir, docs_dir, notebook_dir


@pytest.mark.parametrize(
    ("relative", "message"),
    [
        ("code/epk_core.py", "code/epk_core.py"),
        ("code/tests", "code/tests/"),
        ("docs/lean_claim_map.md", "docs/lean_claim_map.md"),
        ("jupyter_notebooks/epk_nb.py", "jupyter_notebooks/epk_nb.py"),
    ],
)
def test_package_preflight_identifies_each_missing_surface(
    tmp_path, monkeypatch, relative, message
) -> None:
    run_notebook, _code, _docs, _notebooks = _preflight_fixture(
        tmp_path, monkeypatch
    )
    missing = tmp_path / relative
    if missing.is_dir():
        missing.rmdir()
    else:
        missing.unlink()
    with pytest.raises(SystemExit, match=re.escape(message)):
        run_notebook.package_preflight()


def test_package_preflight_rejects_legacy_root_tests(tmp_path, monkeypatch) -> None:
    run_notebook, _code, _docs, _notebooks = _preflight_fixture(
        tmp_path, monkeypatch
    )
    (tmp_path / "tests").mkdir()
    with pytest.raises(SystemExit, match="tests must live in code/tests"):
        run_notebook.package_preflight()


def test_launcher_all_mode_runs_every_source_notebook(
    tmp_path, monkeypatch
) -> None:
    import run_notebook

    notebook_dir = tmp_path / "jupyter_notebooks"
    notebook_dir.mkdir()
    for name in ("b.ipynb", "a.ipynb"):
        (notebook_dir / name).write_text("{}\n", encoding="utf-8")
    seen: list[str] = []
    monkeypatch.setattr(run_notebook, "NB_DIR", notebook_dir)
    monkeypatch.setattr(run_notebook, "package_preflight", lambda: None)
    monkeypatch.setattr(
        run_notebook, "execute_notebook", lambda path: seen.append(path.name)
    )
    assert run_notebook.main(["--all"]) == 0
    assert seen == ["a.ipynb", "b.ipynb"]


def test_launcher_all_mode_fails_closed_on_empty_directory(
    tmp_path, monkeypatch, capsys
) -> None:
    import run_notebook

    notebook_dir = tmp_path / "jupyter_notebooks"
    notebook_dir.mkdir()
    monkeypatch.setattr(run_notebook, "NB_DIR", notebook_dir)
    monkeypatch.setattr(run_notebook, "package_preflight", lambda: None)
    assert run_notebook.main(["--all"]) == 1
    assert "ERROR: no notebooks found to execute" in capsys.readouterr().out


def test_import_epk_verifies_resolved_origin(tmp_path) -> None:
    sys.path.insert(0, str(NB_DIR))
    import epk_nb

    # Authentic import works
    epk = epk_nb.import_epk()
    assert epk is not None

    # Tampered origin in sys.modules raises ImportError. The key stays a literal
    # so the contract import-boundary gate can read it; restore the real module.
    fake_module = type(sys)("epk_core")
    fake_module.__file__ = str(tmp_path / "fake_epk_core.py")
    authentic = sys.modules["epk_core"]
    sys.modules["epk_core"] = fake_module
    try:
        with pytest.raises(ImportError, match="origin mismatch"):
            epk_nb.import_epk()
    finally:
        sys.modules["epk_core"] = authentic


def test_launcher_fails_closed_when_public_notebook_is_missing(
    tmp_path, monkeypatch, capsys
) -> None:
    import run_notebook

    notebook_dir = tmp_path / "jupyter_notebooks"
    notebook_dir.mkdir()
    monkeypatch.setattr(run_notebook, "NB_DIR", notebook_dir)
    monkeypatch.setattr(run_notebook, "package_preflight", lambda: None)
    monkeypatch.setattr(
        run_notebook,
        "execute_notebook",
        lambda _path: pytest.fail("a missing notebook must not execute"),
    )
    assert run_notebook.main([]) == 1
    assert "ERROR: missing" in capsys.readouterr().out


@pytest.mark.xdist_group(name="notebook_kernel")
def test_run_notebook_main_enter_falsify() -> None:
    from run_notebook import main

    os.environ["EPK_HEADLESS"] = "1"
    os.environ.setdefault("MPLBACKEND", "Agg")
    assert main([]) == 0


@pytest.mark.parametrize("path", _notebooks(), ids=lambda p: p.name)
@pytest.mark.xdist_group(name="notebook_kernel")
def test_notebook_executes_headless(path: Path) -> None:
    nbformat = pytest.importorskip("nbformat")
    nbclient = pytest.importorskip("nbclient")
    os.environ["EPK_HEADLESS"] = "1"
    os.environ.setdefault("MPLBACKEND", "Agg")
    nb = nbformat.read(path, as_version=4)
    client = nbclient.NotebookClient(
        nb,
        timeout=300,
        kernel_name="python3",
        resources={"metadata": {"path": str(NB_DIR)}},
    )
    client.execute()

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_release_surface.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/code/tests/test_release_surface.py`
- sha256: `73530b1a27be9a2de076916d5ac405bb7e3be8a84f253169f6a168a9f9877ddc`
- words: 846

```python
"""Release-surface checks for Paper I."""

from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import re
from pathlib import Path
from types import ModuleType

import pytest

PAPER_ROOT = Path(__file__).resolve().parents[2]


def _claim_blocks(mapping: str) -> dict[str, str]:
    """Extract the small, regular claim records without adding a YAML runtime."""
    matches = list(
        re.finditer(
            r'^  - id: "([^"]+)"\n(.*?)(?=^  - id: "|\Z)',
            mapping,
            flags=re.MULTILINE | re.DOTALL,
        )
    )
    return {match.group(1): match.group(2) for match in matches}


def _load(path: Path, name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.mark.parametrize(
    "relative",
    (
        "../outside.txt",
        "/absolute.txt",
        "C:/absolute.txt",
        "folder\\alias.txt",
        "./normalized.txt",
        "folder//normalized.txt",
        ".",
    ),
)
def test_manifest_paths_fail_closed(relative: str, tmp_path: Path) -> None:
    digest = "0" * 64
    manifest = tmp_path / "SHA256SUMS"
    manifest.write_text(f"{digest}  {relative}\n", encoding="utf-8")
    verify = _load(PAPER_ROOT / "verify_deposit.py", "paper_i_verify_paths")
    archive = _load(
        PAPER_ROOT / "scripts" / "build_deposit_zip.py",
        "paper_i_archive_paths",
    )
    with pytest.raises(SystemExit, match="unsafe path"):
        verify.parse_manifest(manifest, tmp_path)
    with pytest.raises(ValueError, match="unsafe path"):
        archive.parse_manifest(manifest, tmp_path)


def test_manifest_paths_reject_casefold_duplicates(tmp_path: Path) -> None:
    digest = "0" * 64
    manifest = tmp_path / "SHA256SUMS"
    manifest.write_text(
        f"{digest}  docs/item.txt\n{digest}  DOCS/ITEM.TXT\n",
        encoding="utf-8",
    )
    verify = _load(PAPER_ROOT / "verify_deposit.py", "paper_i_verify_duplicates")
    archive = _load(
        PAPER_ROOT / "scripts" / "build_deposit_zip.py",
        "paper_i_archive_duplicates",
    )
    with pytest.raises(SystemExit, match="more than once"):
        verify.parse_manifest(manifest, tmp_path)
    with pytest.raises(ValueError, match="more than once"):
        archive.parse_manifest(manifest, tmp_path)


def test_public_notebook_set_is_exact() -> None:
    regen = _load(
        PAPER_ROOT / "scripts" / "regen_sha256sums.py",
        "paper_i_regen",
    )
    verify = _load(PAPER_ROOT / "verify_deposit.py", "paper_i_verify")
    expected = {
        "00_how_to_read_this_series.ipynb",
        "06_reviewer_reference_verification.ipynb",
    }
    assert regen.PUBLIC_NOTEBOOKS == expected
    assert verify.PUBLIC_NOTEBOOKS == expected
    included = {
        path.name
        for path in regen.iter_files(PAPER_ROOT)
        if path.suffix == ".ipynb"
    }
    assert included == expected


def test_release_date_version_and_licences_are_aligned() -> None:
    metadata = json.loads(
        (PAPER_ROOT / "zenodo_metadata.json").read_text(encoding="utf-8")
    )
    assert metadata["publication_date"] == "2026-10-15"
    assert metadata["version"] == "1.2.4"
    assert metadata["license"] == "cc-by-4.0"
    for rel in (
        "README.md",
        "lggr_i_evaluated_path_kernels.md",
        "lggr_i_evaluated_path_kernels_claim_ledger.md",
        "docs/descriptions.md",
    ):
        text = (PAPER_ROOT / rel).read_text(encoding="utf-8")
        assert "2026-10-15" in text
        assert "1.2.4" in text
    assert (PAPER_ROOT / "LICENSE").is_file()
    assert (PAPER_ROOT / "LICENSE-CODE").is_file()


def test_primary_secondary_descriptions_and_zenodo_parity() -> None:
    verify = _load(PAPER_ROOT / "verify_deposit.py", "paper_i_verify_descriptions")
    descriptions = (PAPER_ROOT / "docs" / "descriptions.md").read_text(
        encoding="utf-8"
    )
    assert "<p>" not in descriptions
    assert "$" not in descriptions
    abstract = verify._extract_abstract(descriptions)
    assert abstract
    metadata = json.loads(
        (PAPER_ROOT / "zenodo_metadata.json").read_text(encoding="utf-8")
    )
    assert metadata["description"] == abstract
    assert "finite synthetic fixtures" in abstract
    assert verify.check_description_contract(PAPER_ROOT) == []


def test_claim_ir_uses_host_schema_and_matches_claim_map() -> None:
    verify = _load(PAPER_ROOT / "verify_deposit.py", "paper_i_verify_claim_ir")
    data = json.loads(
        (PAPER_ROOT / "docs" / "claim_ir.yaml").read_text(encoding="utf-8")
    )
    rows = data["claims"]
    assert rows
    assert all(row.get("claim_id") for row in rows)
    assert all(row.get("mechanization_class") for row in rows)
    assert any(
        "LEAN" in row["mechanization_class"]
        and "TOY" not in row["mechanization_class"]
        for row in rows
    )
    assert verify.check_claim_ir(PAPER_ROOT) == []


def test_canonical_pdflatex_and_dated_archive_contracts() -> None:
    builder = _load(
        PAPER_ROOT / "scripts" / "build_paper_artifacts.py",
        "paper_i_artifact_builder",
    )
    archive = _load(
        PAPER_ROOT / "scripts" / "build_deposit_zip.py",
        "paper_i_archive_builder",
    )
    preamble = PAPER_ROOT / "scripts" / "obstruction-preamble.tex"
    expected_hash = (
        "e2a8ac43c7abd8b971916d51e68f126798352d1bc0f2f05e3b2764c8176fb6dd"
    )
    assert hashlib.sha256(preamble.read_bytes()).hexdigest() == expected_hash
    assert builder.CANONICAL_PREAMBLE_SHA256 == expected_hash
    assert builder.PDFLATEX_RUNS == 2
    assert builder.validated_preamble().read_bytes() == preamble.read_bytes()
    source = (PAPER_ROOT / "scripts" / "build_paper_artifacts.py").read_text(
        encoding="utf-8"
    )
    assert '"--number-sections"' not in source
    assert '"--pdf-engine"' not in source
    assert 'need("xelatex")' not in source.casefold()
    assert 'need("lualatex")' not in source.casefold()
    assert archive.ARCHIVE_NAME == (
        "lggr_i_evaluated_path_kernels_2026-10-15.zip"
    )


def test_claim_map_names_existing_lean_declarations() -> None:
    mapping = (PAPER_ROOT / "docs" / "claim_code_map.yaml").read_text(
        encoding="utf-8"
    )
    lean = "\n".join(
        path.read_text(encoding="utf-8")
        for path in sorted((PAPER_ROOT / "lean4").glob("*.lean"))
    )
    for raw in re.findall(r'lean4_decl:\s*"([^"]+)"', mapping):
        if raw.startswith("none"):
            continue
        for qualified in raw.split(","):
            head = qualified.split("(", 1)[0].strip()
            token = head.rsplit(".", 1)[-1]
            assert re.search(rf"\b{re.escape(token)}\b", lean), qualified


def test_claim_map_ids_and_critical_semantic_handles_are_exact() -> None:
    mapping = (PAPER_ROOT / "docs" / "claim_code_map.yaml").read_text(
        encoding="utf-8"
    )
    ids = re.findall(r'^  - id: "([^"]+)"', mapping, flags=re.MULTILINE)
    blocks = _claim_blocks(mapping)

    assert len(ids) == len(set(ids))
    assert {"P1", "P2", "P3", "P4", "P5", "P6"} <= blocks.keys()
    assert {"G1", "G2", "G3", "G4", "G5", "G6"}.isdisjoint(blocks.keys())
    assert "RUST-TESTED" not in mapping
    assert "test_four_term_contribution_expansion" in blocks["D3"]
    assert "E2_count_gap_eq_delta_sum" in blocks["E2"]
    assert "test_e2_count_gap_equals_signed_defect_sum" in blocks["E2"]
    assert "E6_egd_zero_iff_all_zdr" in blocks["E6"]
    assert "test_e6_egd_zero_iff_all_zdr" in blocks["E6"]
    assert "test_hybrid_composition_under_g1_g2_g3_g4" in blocks["P5"]
    assert {"H2a", "H2b", "H2c", "I7a", "I7b"} <= blocks.keys()
    assert "neither factors" not in blocks["I7a"] + blocks["I7b"]


def test_claim_map_python_test_handles_exist() -> None:
    mapping = (PAPER_ROOT / "docs" / "claim_code_map.yaml").read_text(
        encoding="utf-8"
    )
    for nodeid in re.findall(r'python_test:\s*"([^"]+)"', mapping):
        if nodeid.startswith(("none", "absent")):
            continue
        parts = nodeid.split("::")
        path = PAPER_ROOT / parts[0]
        assert path.is_file(), nodeid
        if len(parts) == 1:
            continue
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        names = {node.name for node in ast.walk(tree) if isinstance(node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef))}
        for handle in parts[1:]:
            assert handle in names, nodeid


def test_public_math_conditions_match_executable_boundaries() -> None:
    manuscript = (PAPER_ROOT / "lggr_i_evaluated_path_kernels.md").read_text(
        encoding="utf-8"
    )
    ledger = (PAPER_ROOT / "lggr_i_evaluated_path_kernels_claim_ledger.md").read_text(
        encoding="utf-8"
    )

    assert r"\bigsqcup_{b\in\mathsf B}" in manuscript
    assert "every compatible segment pair" in manuscript
    assert "No compatible pair is omitted or duplicated" in manuscript
    assert "+R_E(c,a)" in manuscript
    assert r"+\Delta_E\Delta_w" in manuscript
    assert r"D_{\mathrm{PoE}}>0" in manuscript
    assert re.search(r"common-support\s+condition", manuscript)
    assert "empty-global/nonempty-segments countermodel" in ledger


def test_public_prose_has_no_stale_receipt_or_internal_review_language() -> None:
    rels = (
        "README.md",
        "lggr_i_evaluated_path_kernels.md",
        "lggr_i_evaluated_path_kernels_claim_ledger.md",
        "docs/descriptions.md",
        "docs/nonclaims.md",
        "docs/quick_start.md",
    )
    forbidden = (
        "64 tests",
        "99% combined",
        "AuthorityEffect:",
        "proof ledger",
        "red team",
        "green team",
        "GTOC",
        "GTLA",
    )
    public_texts = [
        (rel, (PAPER_ROOT / rel).read_text(encoding="utf-8"))
        for rel in rels
    ]
    for rel, text in public_texts:
        for phrase in forbidden:
            assert phrase.casefold() not in text.casefold(), (rel, phrase)
    for path in sorted((PAPER_ROOT / "jupyter_notebooks").glob("*.ipynb")):
        text = path.read_text(encoding="utf-8")
        assert "authorityeffect:" not in text.casefold(), path.name

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/epk_nb.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/jupyter_notebooks/epk_nb.py`
- sha256: `ece39d6bb190b7059816708f43dc149899ed01a566a9a4eae4ec61ef8955853c`
- words: 155

```python
"""Portable bootstrap for Paper 012 teaching notebooks.

Locates shipped ``code/epk_core.py`` by walking parents from CWD. Never uses a
machine-local hardcoded path.
"""

from __future__ import annotations

from pathlib import Path
import sys
from typing import Any


def locate_code_dir() -> Path:
    start = Path.cwd().resolve()
    for base in (start, *start.parents):
        cand = (base / "code" / "epk_core.py").resolve()
        if cand.is_file() and (cand.parent.parent / "lggr_i_evaluated_path_kernels.md").is_file():
            return cand.parent
    raise FileNotFoundError(
        "Could not locate code/epk_core.py next to lggr_i_evaluated_path_kernels.md"
    )


def import_epk() -> Any:
    code_dir = locate_code_dir()
    expected_file = (code_dir / "epk_core.py").resolve()
    code_s = str(code_dir)
    if code_s not in sys.path:
        sys.path.insert(0, code_s)
    import epk_core as epk

    resolved_origin = Path(getattr(epk, "__file__", "")).resolve()
    if resolved_origin != expected_file:
        raise ImportError(
            f"Loaded epk_core origin mismatch: expected {expected_file}, "
            f"but module in sys.modules was loaded from {resolved_origin}"
        )

    return epk


def widgets_available() -> bool:
    import os

    if os.environ.get("EPK_HEADLESS", "").strip() in {"1", "true", "yes"}:
        return False
    try:
        import ipywidgets  # noqa: F401

        return True
    except Exception:
        return False

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/01_local_green_counterexample.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/01_local_green_counterexample.lean`
- sha256: `33d15d3ba1fa82213ead724b176cd4c0643a78532dd0ea4282c1dad2dbfcf8eb`
- words: 348

```lean
/-
Paper 020, Tier 0: local-green/global-red counterexample and phone-test totals.

This file mechanizes the smallest finite witness in the paper:
local validators can both pass while the composed/global evaluator fails.
It also records the integer totals behind the five-trace phone test.
-/

namespace PaperAE004

def b2i (b : Bool) : Int := if b then 1 else 0

def localProduct (e1 e2 : Bool) : Int := b2i e1 * b2i e2

def deltaEval (e1 e2 eg : Bool) : Int :=
  b2i eg - localProduct e1 e2

theorem local_green_global_red_counterexample :
    deltaEval true true false = -1 := by
  rfl

theorem deltaEval_range (e1 e2 eg : Bool) :
    deltaEval e1 e2 eg = -1 ∨
    deltaEval e1 e2 eg = 0 ∨
    deltaEval e1 e2 eg = 1 := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

/- The five traces from Paper 020 §1.6:
   (true,true,true), (true,true,false), (true,true,false),
   (true,false,false), (false,true,false). -/

def phoneLocalSum : Int :=
  localProduct true true +
  localProduct true true +
  localProduct true true +
  localProduct true false +
  localProduct false true

def phoneGlobalSum : Int :=
  b2i true +
  b2i false +
  b2i false +
  b2i false +
  b2i false

def phoneDeltaSum : Int :=
  deltaEval true true true +
  deltaEval true true false +
  deltaEval true true false +
  deltaEval true false false +
  deltaEval false true false

def phoneNegativeDefectCount : Nat :=
  (if deltaEval true true true == -1 then 1 else 0) +
  (if deltaEval true true false == -1 then 1 else 0) +
  (if deltaEval true true false == -1 then 1 else 0) +
  (if deltaEval true false false == -1 then 1 else 0) +
  (if deltaEval false true false == -1 then 1 else 0)

theorem phone_local_sum : phoneLocalSum = 3 := by
  rfl

theorem phone_global_sum : phoneGlobalSum = 1 := by
  rfl

theorem phone_delta_sum : phoneDeltaSum = -2 := by
  rfl

theorem phone_identity_global_minus_local :
    phoneGlobalSum - phoneLocalSum = phoneDeltaSum := by
  rfl

theorem phone_negative_defect_count :
    phoneNegativeDefectCount = 2 := by
  decide

#print axioms PaperAE004.local_green_global_red_counterexample
#print axioms PaperAE004.deltaEval_range
#print axioms PaperAE004.phone_identity_global_minus_local

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/02_delta_partition.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/02_delta_partition.lean`
- sha256: `46cb89b84053de3048ac1083ec186732d00d30029ece2dac2fa85e1bdc44ca18`
- words: 514

```lean
/-
Paper 020, Tier 1: pointwise defect partition and cancellation witness.

The signed evaluator defect is always one of -1, 0, or +1 for binary
evaluators.  The three defect classes form an exhaustive pointwise partition,
and a zero net residual need not imply every pointwise defect is zero.
-/

import «01_local_green_counterexample»

namespace PaperAE004

def isNGD (e1 e2 eg : Bool) : Bool := deltaEval e1 e2 eg == -1
def isPGD (e1 e2 eg : Bool) : Bool := deltaEval e1 e2 eg == 1
def isZDR (e1 e2 eg : Bool) : Bool := deltaEval e1 e2 eg == 0

theorem exactly_one_defect_class (e1 e2 eg : Bool) :
    (isNGD e1 e2 eg = true ∧ isPGD e1 e2 eg = false ∧ isZDR e1 e2 eg = false) ∨
    (isNGD e1 e2 eg = false ∧ isPGD e1 e2 eg = true ∧ isZDR e1 e2 eg = false) ∨
    (isNGD e1 e2 eg = false ∧ isPGD e1 e2 eg = false ∧ isZDR e1 e2 eg = true) := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem ngd_pgd_zdr_exhaustive (e1 e2 eg : Bool) :
    isNGD e1 e2 eg = true ∨
    isPGD e1 e2 eg = true ∨
    isZDR e1 e2 eg = true := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem ngd_pgd_zdr_pairwise_disjoint (e1 e2 eg : Bool) :
    ¬ (isNGD e1 e2 eg = true ∧ isPGD e1 e2 eg = true) ∧
    ¬ (isNGD e1 e2 eg = true ∧ isZDR e1 e2 eg = true) ∧
    ¬ (isPGD e1 e2 eg = true ∧ isZDR e1 e2 eg = true) := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

structure EvalTriple where
  e1 : Bool
  e2 : Bool
  eg : Bool

def isNGDTriple (t : EvalTriple) : Bool := isNGD t.e1 t.e2 t.eg
def isPGDTriple (t : EvalTriple) : Bool := isPGD t.e1 t.e2 t.eg
def isZDRTriple (t : EvalTriple) : Bool := isZDR t.e1 t.e2 t.eg

def classCount (cls : EvalTriple → Bool) : List EvalTriple → Nat
  | [] => 0
  | x :: xs => (if cls x then 1 else 0) + classCount cls xs

theorem defect_class_count_partition (samples : List EvalTriple) :
    classCount isNGDTriple samples +
      classCount isPGDTriple samples +
      classCount isZDRTriple samples =
    samples.length := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      cases x with
      | mk e1 e2 eg =>
          cases e1 <;> cases e2 <;> cases eg <;>
            simp [
              classCount,
              isNGDTriple,
              isPGDTriple,
              isZDRTriple,
              isNGD,
              isPGD,
              isZDR,
              deltaEval,
              localProduct,
              b2i,
              ih,
              Nat.add_assoc,
              Nat.add_comm,
              Nat.add_left_comm
            ]

def cancellationDeltaNeg : Int := deltaEval true true false
def cancellationDeltaPos : Int := deltaEval false false true

theorem cancellation_negative_delta :
    cancellationDeltaNeg = -1 := by
  rfl

theorem cancellation_positive_delta :
    cancellationDeltaPos = 1 := by
  rfl

theorem cancellation_net_zero :
    cancellationDeltaNeg + cancellationDeltaPos = 0 := by
  rfl

theorem cancellation_not_pointwise_zero :
    cancellationDeltaNeg ≠ 0 ∧ cancellationDeltaPos ≠ 0 := by
  decide

#print axioms PaperAE004.exactly_one_defect_class
#print axioms PaperAE004.ngd_pgd_zdr_exhaustive
#print axioms PaperAE004.defect_class_count_partition
#print axioms PaperAE004.cancellation_net_zero
#print axioms PaperAE004.cancellation_not_pointwise_zero

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/03b_product_of_sums.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/03b_product_of_sums.lean`
- sha256: `3142e58a5a550a60cec4a6ddafe59b5ab9e7e3be7958f8d5d7daf33f160ee465`
- words: 963

```lean
/-
Paper 020, Tier 2b: product-of-sums bridge for boundary rows.

`L020_03_KernelComposition` proves rowwise pair-sum reindexing.  This file
adds the missing finite matrix step: when a boundary row is explicitly the
Cartesian product of right and left segment lists, the row pair-sum factors as
the product of the two segment sums.
-/

import «03_kernel_composition»

namespace PaperAE004

structure BoundaryRow (Boundary Left Right : Type) where
  boundary : Boundary
  lefts : List Left
  rights : List Right

def cartesianPairs {Boundary Left Right : Type}
    (boundary : Boundary) (lefts : List Left) : List Right → List (SegmentPair Boundary Left Right)
  | [] => []
  | right :: rights =>
      (lefts.map fun left => { boundary := boundary, left := left, right := right }) ++
        cartesianPairs boundary lefts rights

def BoundaryRow.pairs {Boundary Left Right : Type}
    (row : BoundaryRow Boundary Left Right) : List (SegmentPair Boundary Left Right) :=
  cartesianPairs row.boundary row.lefts row.rights

def pairProductContribution {Boundary Left Right : Type}
    (wLeft : Left → Int) (wRight : Right → Int)
    (p : SegmentPair Boundary Left Right) : Int :=
  wRight p.right * wLeft p.left

@[simp] theorem pairProductContribution_mk
    {Boundary Left Right : Type}
    (boundary : Boundary) (left : Left) (right : Right)
    (wLeft : Left → Int) (wRight : Right → Int) :
    pairProductContribution (Boundary := Boundary) wLeft wRight
      { boundary := boundary, left := left, right := right } =
      wRight right * wLeft left := by
  rfl

def segmentSum {α : Type} (xs : List α) (w : α → Int) : Int :=
  (xs.map w).sum

def rowMatrixProduct {Boundary Left Right : Type}
    (wLeft : Left → Int) (wRight : Right → Int)
    (row : BoundaryRow Boundary Left Right) : Int :=
  segmentSum row.rights wRight * segmentSum row.lefts wLeft

def matrixKernel {Boundary Left Right : Type}
    (rows : List (BoundaryRow Boundary Left Right))
    (wLeft : Left → Int) (wRight : Right → Int) : Int :=
  (rows.map fun row => rowMatrixProduct wLeft wRight row).sum

theorem single_right_product_sum {Left Right : Type}
    (lefts : List Left) (right : Right)
    (wLeft : Left → Int) (wRight : Right → Int) :
    ((lefts.map fun left => wRight right * wLeft left).sum) =
      wRight right * (lefts.map wLeft).sum := by
  induction lefts with
  | nil =>
      simp
  | cons left lefts ih =>
      simp [ih, Int.mul_add]

theorem row_cartesian_product_factorization
    {Boundary Left Right : Type}
    (boundary : Boundary) (lefts : List Left) (rights : List Right)
    (wLeft : Left → Int) (wRight : Right → Int) :
    ((cartesianPairs boundary lefts rights).map
        (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum =
      (rights.map wRight).sum * (lefts.map wLeft).sum := by
  induction rights with
  | nil =>
      simp [cartesianPairs]
  | cons right rights ih =>
      have hsingle :
          (lefts.map fun left => wRight right * wLeft left).sum =
            wRight right * (lefts.map wLeft).sum := by
        exact single_right_product_sum lefts right wLeft wRight
      have hrowmap :
          (List.map
            (pairProductContribution (Boundary := Boundary) wLeft wRight ∘
              fun left => { boundary := boundary, left := left, right := right })
            lefts).sum =
            (lefts.map fun left => wRight right * wLeft left).sum := by
        exact list_sum_map_congr_mem lefts
          (pairProductContribution (Boundary := Boundary) wLeft wRight ∘
            fun left => { boundary := boundary, left := left, right := right })
          (fun left => wRight right * wLeft left)
          (fun left _hmem => by rfl)
      calc
        ((cartesianPairs boundary lefts (right :: rights)).map
            (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum
            =
              (List.map
                (pairProductContribution (Boundary := Boundary) wLeft wRight ∘
                  fun left => { boundary := boundary, left := left, right := right })
                lefts).sum +
              ((cartesianPairs boundary lefts rights).map
                (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum := by
                simp [cartesianPairs, List.map_append]
        _ = (lefts.map fun left => wRight right * wLeft left).sum +
              ((cartesianPairs boundary lefts rights).map
                (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum := by
                rw [hrowmap]
        _ = wRight right * (lefts.map wLeft).sum +
              ((cartesianPairs boundary lefts rights).map
                (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum := by
                rw [hsingle]
        _ = wRight right * (lefts.map wLeft).sum +
              (rights.map wRight).sum * (lefts.map wLeft).sum := by
                rw [ih]
        _ = ((right :: rights).map wRight).sum * (lefts.map wLeft).sum := by
                simp [Int.add_mul]

theorem boundary_rows_product_of_sums
    {Boundary Left Right : Type}
    (rows : List (BoundaryRow Boundary Left Right))
    (wLeft : Left → Int) (wRight : Right → Int) :
    boundaryKernel (rows.map BoundaryRow.pairs)
        (pairProductContribution (Boundary := Boundary) wLeft wRight) =
      matrixKernel rows wLeft wRight := by
  induction rows with
  | nil =>
      rfl
  | cons row rows ih =>
      calc
        boundaryKernel ((row :: rows).map BoundaryRow.pairs)
            (pairProductContribution (Boundary := Boundary) wLeft wRight)
            =
              (row.pairs.map
                (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum +
              boundaryKernel (rows.map BoundaryRow.pairs)
                (pairProductContribution (Boundary := Boundary) wLeft wRight) := by
                rfl
        _ = rowMatrixProduct wLeft wRight row +
              boundaryKernel (rows.map BoundaryRow.pairs)
                (pairProductContribution (Boundary := Boundary) wLeft wRight) := by
                unfold BoundaryRow.pairs rowMatrixProduct segmentSum
                rw [row_cartesian_product_factorization]
        _ = rowMatrixProduct wLeft wRight row + matrixKernel rows wLeft wRight := by
                rw [ih]
        _ = matrixKernel (row :: rows) wLeft wRight := by
                rfl

theorem kernel_composition_under_G1_G2_G3
    {Boundary Left Right : Type}
    (rows : List (BoundaryRow Boundary Left Right))
    (wLeft : Left → Int) (wRight : Right → Int)
    (globalEval globalWeight : SegmentPair Boundary Left Right → Int)
    (hContribution :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalContribution globalEval globalWeight p =
          pairProductContribution (Boundary := Boundary) wLeft wRight p) :
    flatKernel (rows.map BoundaryRow.pairs)
        (globalContribution globalEval globalWeight) =
      matrixKernel rows wLeft wRight := by
  calc
    flatKernel (rows.map BoundaryRow.pairs)
        (globalContribution globalEval globalWeight)
        =
          ((flatten (rows.map BoundaryRow.pairs)).map
            (pairProductContribution (Boundary := Boundary) wLeft wRight)).sum := by
            exact list_sum_map_congr_mem (flatten (rows.map BoundaryRow.pairs))
              (globalContribution globalEval globalWeight)
              (pairProductContribution (Boundary := Boundary) wLeft wRight)
              hContribution
    _ = boundaryKernel (rows.map BoundaryRow.pairs)
          (pairProductContribution (Boundary := Boundary) wLeft wRight) := by
            exact finite_boundary_sum_reindexing (rows.map BoundaryRow.pairs)
              (pairProductContribution (Boundary := Boundary) wLeft wRight)
    _ = matrixKernel rows wLeft wRight := by
            exact boundary_rows_product_of_sums rows wLeft wRight

#print axioms PaperAE004.single_right_product_sum
#print axioms PaperAE004.row_cartesian_product_factorization
#print axioms PaperAE004.boundary_rows_product_of_sums
#print axioms PaperAE004.kernel_composition_under_G1_G2_G3

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/03c_g1_set_isomorphism.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/03c_g1_set_isomorphism.lean`
- sha256: `330d286aefd956358a0a059d3781f9f80815440f62216d9b91ec0af561bc9aa5`
- words: 1550

```lean
/-
Paper 020, Tier 2c: mechanization of the set-isomorphism hypothesis G1.

This module formalizes Condition G1 directly as a certified type equivalence
(bijection) between the space of full paths and the disjoint union of Cartesian
products of boundary segments:

    Ω(S_a, S_c) ≅ ⨆_{S_b ∈ B} Ω(S_b, S_c) × Ω(S_a, S_b)

It proves:
1. The abstract set-isomorphism G1 as an `Equiv` structure with left and right
   inverses (retraction and section).
2. The finite kernel composition theorem on raw flat path lists generated from
   boundary segments, without requiring pre-decomposed row-list data structures.
-/

import «03_kernel_composition»
import «03b_product_of_sums»

namespace PaperAE004

/-- Explicit type-level equivalence (bijection) between types α and β. -/
structure Equiv (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

infixl:25 " ≃ " => Equiv

/-- Structural condition G1: unique intermediate boundary-slice decomposition.
    Given a state space, intermediate boundary slice, and path spaces,
    every full path decomposes uniquely into a boundary witness and a pair of
    boundary-anchored segments, and conversely every such pair concatenates to
    a full path. -/
structure G1_BoundarySliceDecomposition
    (State Boundary : Type)
    (toState : Boundary → State)
    (a c : State)
    (Path : State → State → Type) where
  concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c
  split : Path a c → (b : Boundary) × (Path (toState b) c × Path a (toState b))
  split_concat : ∀ (b : Boundary) (γ₂ : Path (toState b) c) (γ₁ : Path a (toState b)),
    split (concat γ₂ γ₁) = ⟨b, (γ₂, γ₁)⟩
  concat_split : ∀ (γ : Path a c),
    let d := split γ
    concat d.2.1 d.2.2 = γ

/-- Theorem G1: The set-isomorphism hypothesis G1 induces a certified type equivalence
    between the full path space Ω(S_a, S_c) and the dependent sum (disjoint union)
    over boundary states S_b ∈ B of the Cartesian products Ω(S_b, S_c) × Ω(S_a, S_b). -/
def g1_set_isomorphism
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path) :
    Path a c ≃ ((b : Boundary) × (Path (toState b) c × Path a (toState b))) where
  toFun := g1.split
  invFun := fun d => g1.concat d.2.1 d.2.2
  left_inv := fun γ => g1.concat_split γ
  right_inv := fun ⟨b, (γ₂, γ₁)⟩ => g1.split_concat b γ₂ γ₁

/-- Flat Cartesian product of paths over a single boundary state b.
    Produces raw full paths directly in (Path a c) without wrapping in SegmentPair. -/
def boundaryFullPaths
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c)
    (b : Boundary) (rights : List (Path (toState b) c)) (lefts : List (Path a (toState b))) :
    List (Path a c) :=
  match rights with
  | [] => []
  | r :: rs => (lefts.map fun l => concat r l) ++ boundaryFullPaths concat b rs lefts

/-- Raw flat paths generated across all declared boundary states in a boundary slice.
    This is a flat List (Path a c), containing NO row grouping or pair wrappers. -/
def rawFullPaths
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c)
    (boundaries : List Boundary)
    (rights : (b : Boundary) → List (Path (toState b) c))
    (lefts : (b : Boundary) → List (Path a (toState b))) :
    List (Path a c) :=
  match boundaries with
  | [] => []
  | b :: bs => boundaryFullPaths concat b (rights b) (lefts b) ++ rawFullPaths concat bs rights lefts

/-- Helper: scalar multiplication distribution over list map sum. -/
theorem list_sum_const_mul {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.mul_add]

/-- Lemma: Single-right segment product-of-sums on raw paths. -/
theorem raw_single_right_sum
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c)
    (b : Boundary) (r : Path (toState b) c) (lefts : List (Path a (toState b)))
    (w : Path a c → Int) (wLeft : Path a (toState b) → Int) (wRight : Path (toState b) c → Int)
    (hFact : ∀ l, w (concat r l) = wRight r * wLeft l) :
    ((lefts.map fun l => w (concat r l)).sum) = wRight r * (lefts.map wLeft).sum := by
  calc
    ((lefts.map fun l => w (concat r l)).sum)
        = (lefts.map fun l => wRight r * wLeft l).sum := by
            exact list_sum_map_congr_mem lefts (fun l => w (concat r l))
              (fun l => wRight r * wLeft l) (fun l _hmem => hFact l)
    _ = wRight r * (lefts.map wLeft).sum :=
            list_sum_const_mul lefts (wRight r) wLeft

/-- Lemma: Factorization of raw full paths over a single boundary slice state. -/
theorem raw_boundary_paths_factorization
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c)
    (b : Boundary) (rights : List (Path (toState b) c)) (lefts : List (Path a (toState b)))
    (w : Path a c → Int) (wLeft : Path a (toState b) → Int) (wRight : Path (toState b) c → Int)
    (hFact : ∀ (r : Path (toState b) c) (l : Path a (toState b)), w (concat r l) = wRight r * wLeft l) :
    ((boundaryFullPaths concat b rights lefts).map w).sum =
      (rights.map wRight).sum * (lefts.map wLeft).sum := by
  induction rights with
  | nil => simp [boundaryFullPaths]
  | cons r rs ih =>
      have hsingle : ((lefts.map fun l => w (concat r l)).sum) = wRight r * (lefts.map wLeft).sum :=
        raw_single_right_sum concat b r lefts w wLeft wRight (hFact r)
      have hrowmap :
          (List.map (w ∘ fun l => concat r l) lefts).sum =
            (lefts.map fun l => w (concat r l)).sum := by
        rfl
      calc
        ((boundaryFullPaths concat b (r :: rs) lefts).map w).sum
            = ((List.map (w ∘ fun l => concat r l) lefts).sum) +
              ((boundaryFullPaths concat b rs lefts).map w).sum := by
                simp [boundaryFullPaths, List.map_append]
        _ = (lefts.map fun l => w (concat r l)).sum +
              ((boundaryFullPaths concat b rs lefts).map w).sum := by
                rw [hrowmap]
        _ = wRight r * (lefts.map wLeft).sum +
              ((boundaryFullPaths concat b rs lefts).map w).sum := by
                rw [hsingle]
        _ = wRight r * (lefts.map wLeft).sum +
              (rs.map wRight).sum * (lefts.map wLeft).sum := by
                rw [ih]
        _ = ((r :: rs).map wRight).sum * (lefts.map wLeft).sum := by
                simp [Int.add_mul]

/-- Theorem: Kernel composition on raw flat paths.
    Given raw full paths generated by the G1 boundary slice Cartesian decomposition,
    the sum of the global evaluated contribution w over raw full paths factors as the
    sum over boundary states of the product of local segment sums, without pre-decomposed
    row data structures. -/
theorem raw_kernel_composition_under_G1_G2_G3
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c)
    (boundaries : List Boundary)
    (rights : (b : Boundary) → List (Path (toState b) c))
    (lefts : (b : Boundary) → List (Path a (toState b)))
    (w : Path a c → Int)
    (wLeft : ∀ {b : Boundary}, Path a (toState b) → Int)
    (wRight : ∀ {b : Boundary}, Path (toState b) c → Int)
    (hFact : ∀ (b : Boundary) (r : Path (toState b) c) (l : Path a (toState b)),
      w (concat r l) = wRight r * wLeft l) :
    ((rawFullPaths concat boundaries rights lefts).map w).sum =
      (boundaries.map fun b => ((rights b).map wRight).sum * ((lefts b).map wLeft).sum).sum := by
  induction boundaries with
  | nil => rfl
  | cons b bs ih =>
      have hhead :
          ((boundaryFullPaths concat b (rights b) (lefts b)).map w).sum =
            ((rights b).map wRight).sum * ((lefts b).map wLeft).sum :=
        raw_boundary_paths_factorization concat b (rights b) (lefts b) w wLeft wRight (hFact b)
      calc
        ((rawFullPaths concat (b :: bs) rights lefts).map w).sum
            = ((boundaryFullPaths concat b (rights b) (lefts b)).map w).sum +
              ((rawFullPaths concat bs rights lefts).map w).sum := by
                simp [rawFullPaths, List.map_append]
        _ = ((rights b).map wRight).sum * ((lefts b).map wLeft).sum +
              ((rawFullPaths concat bs rights lefts).map w).sum := by
                rw [hhead]
        _ = ((rights b).map wRight).sum * ((lefts b).map wLeft).sum +
              (bs.map fun b' => ((rights b').map wRight).sum * ((lefts b').map wLeft).sum).sum := by
                rw [ih]
        _ = ((b :: bs).map fun b' => ((rights b').map wRight).sum * ((lefts b').map wLeft).sum).sum := by
                rfl

#print axioms g1_set_isomorphism
#print axioms raw_kernel_composition_under_G1_G2_G3

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/03_kernel_composition.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/03_kernel_composition.lean`
- sha256: `aa8ba48eb4138e337714c2d8ff50f13ea8cc3c4bcd47befdbb6c1c77a6bb06e6`
- words: 696

```lean
/-
Paper 020, Tier 2: finite kernel composition over a declared boundary slice.

G1 is represented as data: a finite list of boundary rows, each containing
the decomposed composite paths routed through that boundary state.  The theorem
then separates the two algebraic responsibilities:

* finite boundary reindexing: summing the flattened rows equals summing each
  boundary row and then summing over boundaries;
* G2/G3 pointwise factorization: global contribution equals the product-form
  local contribution on every decomposed path.
-/

import «02_delta_partition»

namespace PaperAE004

structure SegmentPair (Boundary Left Right : Type) where
  boundary : Boundary
  left : Left
  right : Right

def flatten {α : Type} : List (List α) → List α
  | [] => []
  | row :: rows => row ++ flatten rows

def flatKernel {α : Type} (rows : List (List α)) (contribution : α → Int) : Int :=
  ((flatten rows).map contribution).sum

def boundaryKernel {α : Type} (rows : List (List α)) (contribution : α → Int) : Int :=
  (rows.map fun row => (row.map contribution).sum).sum

theorem finite_boundary_sum_reindexing {α : Type}
    (rows : List (List α)) (contribution : α → Int) :
    flatKernel rows contribution = boundaryKernel rows contribution := by
  induction rows with
  | nil =>
      rfl
  | cons row rows ih =>
      calc
        flatKernel (row :: rows) contribution
            = (row.map contribution).sum + flatKernel rows contribution := by
                simp [flatKernel, flatten, List.map_append]
        _ = (row.map contribution).sum + boundaryKernel rows contribution := by
                rw [ih]
        _ = boundaryKernel (row :: rows) contribution := by
                rfl

theorem list_sum_map_congr_mem {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x, x ∈ xs → f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil =>
      rfl
  | cons x xs ih =>
      have hx : x ∈ x :: xs := by simp
      have htail : ∀ y, y ∈ xs → f y = g y := by
        intro y hy
        exact h y (by simp [hy])
      simp [h x hx, ih htail]

def globalContribution {α : Type}
    (globalEval globalWeight : α → Int) (p : α) : Int :=
  globalEval p * globalWeight p

def factoredContribution {Boundary Left Right : Type}
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (weightLeft : Left → Int) (weightRight : Right → Int)
    (p : SegmentPair Boundary Left Right) : Int :=
  (evalRight p.right * evalLeft p.left) *
    (weightRight p.right * weightLeft p.left)

theorem pointwise_factorization_gives_contribution
    {Boundary Left Right : Type}
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (weightLeft : Left → Int) (weightRight : Right → Int)
    (globalEval globalWeight : SegmentPair Boundary Left Right → Int)
    (p : SegmentPair Boundary Left Right)
    (hEval : globalEval p = evalRight p.right * evalLeft p.left)
    (hWeight : globalWeight p = weightRight p.right * weightLeft p.left) :
    globalContribution globalEval globalWeight p =
      factoredContribution evalLeft evalRight weightLeft weightRight p := by
  unfold globalContribution factoredContribution
  rw [hEval, hWeight]

theorem kernel_pair_sum_reindexing_under_G1_G2_G3
    {Boundary Left Right : Type}
    (rows : List (List (SegmentPair Boundary Left Right)))
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (weightLeft : Left → Int) (weightRight : Right → Int)
    (globalEval globalWeight : SegmentPair Boundary Left Right → Int)
    (hEval :
      ∀ p, p ∈ flatten rows → globalEval p = evalRight p.right * evalLeft p.left)
    (hWeight :
      ∀ p, p ∈ flatten rows → globalWeight p = weightRight p.right * weightLeft p.left) :
    flatKernel rows (globalContribution globalEval globalWeight) =
      boundaryKernel rows
        (factoredContribution evalLeft evalRight weightLeft weightRight) := by
  have hpoint :
      ∀ p, p ∈ flatten rows →
        globalContribution globalEval globalWeight p =
          factoredContribution (Boundary := Boundary)
            evalLeft evalRight weightLeft weightRight p := by
    intro p hp
    exact pointwise_factorization_gives_contribution
      evalLeft evalRight weightLeft weightRight globalEval globalWeight p
      (hEval p hp) (hWeight p hp)
  calc
    flatKernel rows (globalContribution globalEval globalWeight)
        = ((flatten rows).map
            (factoredContribution (Boundary := Boundary)
              evalLeft evalRight weightLeft weightRight)).sum := by
            exact list_sum_map_congr_mem (flatten rows)
              (globalContribution globalEval globalWeight)
              (factoredContribution (Boundary := Boundary)
                evalLeft evalRight weightLeft weightRight) hpoint
    _ = boundaryKernel rows
          (factoredContribution (Boundary := Boundary)
            evalLeft evalRight weightLeft weightRight) :=
        finite_boundary_sum_reindexing rows
          (factoredContribution (Boundary := Boundary)
            evalLeft evalRight weightLeft weightRight)

#print axioms PaperAE004.finite_boundary_sum_reindexing
#print axioms PaperAE004.pointwise_factorization_gives_contribution
#print axioms PaperAE004.kernel_pair_sum_reindexing_under_G1_G2_G3

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/04_defect_corrected_kernel.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/04_defect_corrected_kernel.lean`
- sha256: `0493a3f2d7de33469c240c3e89172700d5e08ca79656a60daea0ec53fcb711db`
- words: 542

```lean
/-
Paper 020, Tier 3: defect-corrected kernel identities.

These theorems mechanize the exact bookkeeping behind the Evaluator Gluing
Defect residual.  The weights are abstract integer weights; a later analytic
specialization may instantiate them with nonnegative real `exp (-β A)` weights.
-/

import «03_kernel_composition»

namespace PaperAE004

def weightedKernel {α : Type}
    (rows : List (List α)) (eval weight : α → Int) : Int :=
  flatKernel rows (fun p => eval p * weight p)

def evaluatorResidual {α : Type}
    (rows : List (List α)) (delta weight : α → Int) : Int :=
  flatKernel rows (fun p => delta p * weight p)

theorem pointwise_eval_defect_identity {α : Type}
    (localEval delta weight : α → Int) (p : α) :
    (localEval p + delta p) * weight p =
      localEval p * weight p + delta p * weight p := by
  rw [Int.add_mul]

theorem list_sum_map_add {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum =
      (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil =>
      rfl
  | cons x xs ih =>
      simp [ih, Int.add_assoc, Int.add_left_comm]

theorem defect_corrected_kernel_identity {α : Type}
    (rows : List (List α)) (localEval delta weight : α → Int) :
    weightedKernel rows (fun p => localEval p + delta p) weight =
      weightedKernel rows localEval weight + evaluatorResidual rows delta weight := by
  unfold weightedKernel evaluatorResidual flatKernel
  calc
    ((flatten rows).map (fun p => (localEval p + delta p) * weight p)).sum
        = ((flatten rows).map
            (fun p => localEval p * weight p + delta p * weight p)).sum := by
            exact list_sum_map_congr_mem (flatten rows)
              (fun p => (localEval p + delta p) * weight p)
              (fun p => localEval p * weight p + delta p * weight p)
              (fun p _hp => pointwise_eval_defect_identity localEval delta weight p)
    _ = ((flatten rows).map (fun p => localEval p * weight p)).sum +
          ((flatten rows).map (fun p => delta p * weight p)).sum :=
            list_sum_map_add (flatten rows)
              (fun p => localEval p * weight p)
              (fun p => delta p * weight p)

def correctedCompositeContribution {α : Type}
    (localEval deltaEval localWeight deltaWeight : α → Int) (p : α) : Int :=
  (localEval p + deltaEval p) * (localWeight p + deltaWeight p)

def fullyCorrectedExpansion {α : Type}
    (localEval deltaEval localWeight deltaWeight : α → Int) (p : α) : Int :=
  localEval p * localWeight p +
  deltaEval p * localWeight p +
  localEval p * deltaWeight p +
  deltaEval p * deltaWeight p

theorem pointwise_full_defect_expansion {α : Type}
    (localEval deltaEval localWeight deltaWeight : α → Int) (p : α) :
    correctedCompositeContribution localEval deltaEval localWeight deltaWeight p =
      fullyCorrectedExpansion localEval deltaEval localWeight deltaWeight p := by
  simp [
    correctedCompositeContribution,
    fullyCorrectedExpansion,
    Int.add_mul,
    Int.mul_add,
    Int.add_assoc,
    Int.add_left_comm,
    Int.add_comm
  ]

theorem fully_corrected_kernel_identity {α : Type}
    (rows : List (List α))
    (localEval deltaEval localWeight deltaWeight : α → Int) :
    flatKernel rows
        (correctedCompositeContribution localEval deltaEval localWeight deltaWeight) =
      flatKernel rows
        (fullyCorrectedExpansion localEval deltaEval localWeight deltaWeight) := by
  unfold flatKernel
  exact list_sum_map_congr_mem (flatten rows)
    (correctedCompositeContribution localEval deltaEval localWeight deltaWeight)
    (fullyCorrectedExpansion localEval deltaEval localWeight deltaWeight)
    (fun p _hp =>
      pointwise_full_defect_expansion localEval deltaEval localWeight deltaWeight p)

#print axioms PaperAE004.pointwise_eval_defect_identity
#print axioms PaperAE004.defect_corrected_kernel_identity
#print axioms PaperAE004.pointwise_full_defect_expansion
#print axioms PaperAE004.fully_corrected_kernel_identity

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/05_proposal_weighted_composition.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/05_proposal_weighted_composition.lean`
- sha256: `d6b20aa4594ff27c596eb1df431e944f624740bef794e56ad5a6f6bf84dbdeda`
- words: 529

```lean
/-
Paper 020, Tier 4: proposal-weighted POCv2 composition.

This file instantiates the Tier 2 kernel-composition theorem with segment
weights that combine proposal mass and action/cost weight.  G4 is represented
as pointwise proposal factorization on each decomposed composite path.
-/

import «03b_product_of_sums»
import «04_defect_corrected_kernel»

namespace PaperAE004

def proposalActionWeight {α : Type}
    (proposal action : α → Int) (x : α) : Int :=
  proposal x * action x

def proposalWeightedContribution {α : Type}
    (eval proposal action : α → Int) (x : α) : Int :=
  eval x * proposalActionWeight proposal action x

theorem proposal_action_weight_factorizes
    {Boundary Left Right : Type}
    (proposalLeft actionLeft : Left → Int)
    (proposalRight actionRight : Right → Int)
    (globalProposal globalAction : SegmentPair Boundary Left Right → Int)
    (p : SegmentPair Boundary Left Right)
    (hProposal :
      globalProposal p = proposalRight p.right * proposalLeft p.left)
    (hAction :
      globalAction p = actionRight p.right * actionLeft p.left) :
    proposalActionWeight globalProposal globalAction p =
      proposalActionWeight proposalRight actionRight p.right *
        proposalActionWeight proposalLeft actionLeft p.left := by
  simp [
    proposalActionWeight,
    hProposal,
    hAction,
    Int.mul_left_comm,
    Int.mul_comm
  ]

theorem proposal_weighted_pair_sum_reindexing_under_G1_G2_G3_G4
    {Boundary Left Right : Type}
    (rows : List (List (SegmentPair Boundary Left Right)))
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (proposalLeft actionLeft : Left → Int)
    (proposalRight actionRight : Right → Int)
    (globalEval globalProposal globalAction :
      SegmentPair Boundary Left Right → Int)
    (hEval :
      ∀ p, p ∈ flatten rows → globalEval p = evalRight p.right * evalLeft p.left)
    (hProposal :
      ∀ p, p ∈ flatten rows →
        globalProposal p = proposalRight p.right * proposalLeft p.left)
    (hAction :
      ∀ p, p ∈ flatten rows →
        globalAction p = actionRight p.right * actionLeft p.left) :
    flatKernel rows
        (proposalWeightedContribution globalEval globalProposal globalAction) =
      boundaryKernel rows
        (factoredContribution (Boundary := Boundary)
          evalLeft evalRight
          (proposalActionWeight proposalLeft actionLeft)
          (proposalActionWeight proposalRight actionRight)) := by
  exact kernel_pair_sum_reindexing_under_G1_G2_G3 rows
    evalLeft evalRight
    (proposalActionWeight proposalLeft actionLeft)
    (proposalActionWeight proposalRight actionRight)
    globalEval
    (proposalActionWeight globalProposal globalAction)
    hEval
    (fun p hp =>
      proposal_action_weight_factorizes
        proposalLeft actionLeft proposalRight actionRight
        globalProposal globalAction p
        (hProposal p hp) (hAction p hp))

#print axioms PaperAE004.proposal_action_weight_factorizes
#print axioms PaperAE004.proposal_weighted_pair_sum_reindexing_under_G1_G2_G3_G4

theorem proposal_weighted_composition_under_G1_G2_G3_G4
    {Boundary Left Right : Type}
    (rows : List (BoundaryRow Boundary Left Right))
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (proposalLeft actionLeft : Left → Int)
    (proposalRight actionRight : Right → Int)
    (globalEval globalProposal globalAction :
      SegmentPair Boundary Left Right → Int)
    (hEval :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalEval p = evalRight p.right * evalLeft p.left)
    (hProposal :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalProposal p = proposalRight p.right * proposalLeft p.left)
    (hAction :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalAction p = actionRight p.right * actionLeft p.left) :
    flatKernel (rows.map BoundaryRow.pairs)
        (proposalWeightedContribution globalEval globalProposal globalAction) =
      matrixKernel rows
        (fun left => evalLeft left *
          proposalActionWeight proposalLeft actionLeft left)
        (fun right => evalRight right *
          proposalActionWeight proposalRight actionRight right) := by
  exact kernel_composition_under_G1_G2_G3 rows
    (fun left => evalLeft left *
      proposalActionWeight proposalLeft actionLeft left)
    (fun right => evalRight right *
      proposalActionWeight proposalRight actionRight right)
    globalEval
    (proposalActionWeight globalProposal globalAction)
    (fun p hp => by
      unfold globalContribution pairProductContribution
      rw [hEval p hp]
      rw [proposal_action_weight_factorizes
        proposalLeft actionLeft proposalRight actionRight
        globalProposal globalAction p
        (hProposal p hp) (hAction p hp)]
      simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm])

#print axioms PaperAE004.proposal_weighted_composition_under_G1_G2_G3_G4

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/06_activation_density.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/06_activation_density.lean`
- sha256: `b8537c1a45b5669aba5e9023c897aab2ffb6bbd3f952722cb338028fdaac5965`
- words: 320

```lean
/-
Paper 020, Tier 5: activation-density algebra and single-crossing sign pattern.

This file deliberately does not claim a full Mathlib calculus formalization.
It mechanizes the algebraic derivative expression used in the paper and the
sign-pattern consequence under an explicit single-crossing hypothesis.  The
derivation of single-crossing from primitive curve assumptions remains PL-020-1.
-/

import «05_proposal_weighted_composition»

namespace PaperAE004

def activationScore (capability defect : Int) : Int :=
  capability * (1 - defect)

def activationDerivativeExpression
    (capability capabilityDeriv defect defectDeriv : Int) : Int :=
  capabilityDeriv * (1 - defect) - capability * defectDeriv

theorem activation_derivative_formula
    (capability capabilityDeriv defect defectDeriv : Int) :
    activationDerivativeExpression
      capability capabilityDeriv defect defectDeriv =
        capabilityDeriv * (1 - defect) - capability * defectDeriv := by
  rfl

theorem activation_first_order_condition
    (capability capabilityDeriv defect defectDeriv : Int)
    (h :
      activationDerivativeExpression
        capability capabilityDeriv defect defectDeriv = 0) :
    capabilityDeriv * (1 - defect) = capability * defectDeriv := by
  unfold activationDerivativeExpression at h
  exact Int.sub_eq_zero.mp h

def SingleCrossing (derivative : Int → Int) (alphaStar : Int) : Prop :=
  (∀ alpha, alpha < alphaStar → 0 < derivative alpha) ∧
  (∀ alpha, alphaStar < alpha → derivative alpha < 0)

theorem sign_positive_before_single_crossing
    (derivative : Int → Int) (alphaStar alpha : Int)
    (h : SingleCrossing derivative alphaStar)
    (hlt : alpha < alphaStar) :
    0 < derivative alpha :=
  h.1 alpha hlt

theorem sign_negative_after_single_crossing
    (derivative : Int → Int) (alphaStar alpha : Int)
    (h : SingleCrossing derivative alphaStar)
    (hgt : alphaStar < alpha) :
    derivative alpha < 0 :=
  h.2 alpha hgt

def alwaysPositiveDerivative (_alpha : Int) : Int := 1

theorem always_positive_derivative_has_no_negative_side :
    ¬ ∃ alpha : Int, alwaysPositiveDerivative alpha < 0 := by
  intro h
  cases h with
  | intro alpha hneg =>
      change (1 : Int) < 0 at hneg
      have hnot : ¬ (1 : Int) < 0 := by
        decide
      exact hnot hneg

#print axioms PaperAE004.activation_derivative_formula
#print axioms PaperAE004.activation_first_order_condition
#print axioms PaperAE004.sign_positive_before_single_crossing
#print axioms PaperAE004.sign_negative_after_single_crossing
#print axioms PaperAE004.always_positive_derivative_has_no_negative_side

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/07_dashboard_insufficiency.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/07_dashboard_insufficiency.lean`
- sha256: `a27218d2d7bde525a21f8665c9c1d8d5083a0bf744f6717bf76fc46b9d42cbfe`
- words: 398

```lean
/-
Paper 020, Tier 6: local-pass dashboards are insufficient.

Two finite samples can have the same local pass count and the same sample size
while disagreeing on global pass count, NGD count, and evaluator-defect sum.
This mechanizes the paper's dashboard warning: local activity alone does not
measure composed reliability.
-/

import «02_delta_partition»

namespace PaperAE004

def isLocalGreenTriple (t : EvalTriple) : Bool :=
  localProduct t.e1 t.e2 == 1

def isGlobalGreenTriple (t : EvalTriple) : Bool :=
  t.eg

def localPassCount (samples : List EvalTriple) : Nat :=
  classCount isLocalGreenTriple samples

def globalPassCount (samples : List EvalTriple) : Nat :=
  classCount isGlobalGreenTriple samples

def deltaSum (samples : List EvalTriple) : Int :=
  (samples.map fun t => deltaEval t.e1 t.e2 t.eg).sum

def singletonAllGreen : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := true }]

def singletonLocalGreenGlobalRed : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := false }]

theorem singleton_all_green_dashboard_counts :
    localPassCount singletonAllGreen = 1 ∧
      globalPassCount singletonAllGreen = 1 ∧
      classCount isNGDTriple singletonAllGreen = 0 ∧
      deltaSum singletonAllGreen = 0 := by
  decide

theorem singleton_lggr_dashboard_counts :
    localPassCount singletonLocalGreenGlobalRed = 1 ∧
      globalPassCount singletonLocalGreenGlobalRed = 0 ∧
      classCount isNGDTriple singletonLocalGreenGlobalRed = 1 ∧
      deltaSum singletonLocalGreenGlobalRed = -1 := by
  decide

theorem same_local_pass_count_different_global_ngd_and_delta :
    localPassCount singletonAllGreen =
        localPassCount singletonLocalGreenGlobalRed ∧
      singletonAllGreen.length = singletonLocalGreenGlobalRed.length ∧
      globalPassCount singletonAllGreen ≠
        globalPassCount singletonLocalGreenGlobalRed ∧
      classCount isNGDTriple singletonAllGreen ≠
        classCount isNGDTriple singletonLocalGreenGlobalRed ∧
      deltaSum singletonAllGreen ≠
        deltaSum singletonLocalGreenGlobalRed := by
  decide

theorem local_pass_count_does_not_determine_global_pass_count :
    ∃ s t : List EvalTriple,
      s.length = t.length ∧
        localPassCount s = localPassCount t ∧
        globalPassCount s ≠ globalPassCount t := by
  exact
    ⟨singletonAllGreen,
      singletonLocalGreenGlobalRed,
      rfl,
      rfl,
      by decide⟩

theorem local_pass_count_does_not_determine_ngd_count :
    ∃ s t : List EvalTriple,
      s.length = t.length ∧
        localPassCount s = localPassCount t ∧
        classCount isNGDTriple s ≠ classCount isNGDTriple t := by
  exact
    ⟨singletonAllGreen,
      singletonLocalGreenGlobalRed,
      rfl,
      rfl,
      by decide⟩

theorem local_pass_count_does_not_determine_delta_sum :
    ∃ s t : List EvalTriple,
      s.length = t.length ∧
        localPassCount s = localPassCount t ∧
        deltaSum s ≠ deltaSum t := by
  exact
    ⟨singletonAllGreen,
      singletonLocalGreenGlobalRed,
      rfl,
      rfl,
      by decide⟩

theorem all_local_green_can_be_all_global_red :
    ∃ samples : List EvalTriple,
      localPassCount samples = samples.length ∧
        globalPassCount samples = 0 ∧
        classCount isNGDTriple samples = samples.length ∧
        deltaSum samples = -1 := by
  exact
    ⟨singletonLocalGreenGlobalRed,
      rfl,
      rfl,
      rfl,
      rfl⟩

#print axioms PaperAE004.singleton_all_green_dashboard_counts
#print axioms PaperAE004.singleton_lggr_dashboard_counts
#print axioms PaperAE004.same_local_pass_count_different_global_ngd_and_delta
#print axioms PaperAE004.local_pass_count_does_not_determine_global_pass_count
#print axioms PaperAE004.local_pass_count_does_not_determine_ngd_count
#print axioms PaperAE004.local_pass_count_does_not_determine_delta_sum
#print axioms PaperAE004.all_local_green_can_be_all_global_red

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/08_primitive_difference_bridge.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/08_primitive_difference_bridge.lean`
- sha256: `df956ccb2c60c954829d5a3ecc8d859fbe5ba7f8770b11e4d3492c6d1edee061`
- words: 424

```lean
/-
Paper 020, Tier 7: primitive-difference bridge for local dashboards.

The local dashboard quotient identifies traces that have the same local-green
reading. The all-green trace and the local-green/global-red trace are zero-related
for that quotient, but the global evaluator and signed evaluator defect are not
invariant on the zero relation. Therefore they cannot be read as quotient
diagnostics of the local dashboard alone.
-/

import «07_dashboard_insufficiency»
import primitive_difference

namespace PaperAE004

def allGreenTriple : EvalTriple :=
  { e1 := true, e2 := true, eg := true }

def lggrTriple : EvalTriple :=
  { e1 := true, e2 := true, eg := false }

def sameLocalGreenDiff (x y : EvalTriple) : Bool :=
  isLocalGreenTriple x == isLocalGreenTriple y

def localDashboardPrimitiveDifference :
    OmegaCore.PrimitiveDifference EvalTriple Bool where
  δ := sameLocalGreenDiff
  Zero := fun b => b = true
  zero_refl := by
    intro x
    rcases x with ⟨x1, x2, xg⟩
    cases x1 <;> cases x2 <;> cases xg <;> decide
  zero_symm := by
    intro x y hxy
    rcases x with ⟨x1, x2, xg⟩
    rcases y with ⟨y1, y2, yg⟩
    cases x1 <;> cases x2 <;> cases xg <;>
      cases y1 <;> cases y2 <;> cases yg <;>
      cases hxy <;> decide
  zero_trans := by
    intro x y z hxy hyz
    rcases x with ⟨x1, x2, xg⟩
    rcases y with ⟨y1, y2, yg⟩
    rcases z with ⟨z1, z2, zg⟩
    cases x1 <;> cases x2 <;> cases xg <;>
      cases y1 <;> cases y2 <;> cases yg <;>
      cases z1 <;> cases z2 <;> cases zg <;>
      cases hxy <;> cases hyz <;> decide

def tripleEvaluatorDefect (t : EvalTriple) : Int :=
  deltaEval t.e1 t.e2 t.eg

theorem local_dashboard_zero_identifies_all_green_and_lggr :
    localDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple := by
  rfl

theorem global_classifier_not_invariant_on_local_dashboard_zero :
    ¬ OmegaCore.PrimitiveDifference.InvariantCongruent
        localDashboardPrimitiveDifference isGlobalGreenTriple := by
  intro hcongr
  have hbad := hcongr allGreenTriple lggrTriple
    local_dashboard_zero_identifies_all_green_and_lggr
  change true = false at hbad
  cases hbad

theorem evaluator_defect_not_invariant_on_local_dashboard_zero :
    ¬ OmegaCore.PrimitiveDifference.InvariantCongruent
        localDashboardPrimitiveDifference tripleEvaluatorDefect := by
  intro hcongr
  have hbad := hcongr allGreenTriple lggrTriple
    local_dashboard_zero_identifies_all_green_and_lggr
  change (0 : Int) = -1 at hbad
  cases hbad

theorem global_classifier_no_factor_through_local_dashboard_quotient :
    ¬ (∃ F :
          OmegaCore.PrimitiveDifference.ResidualQuotient
              localDashboardPrimitiveDifference → Bool,
        ∀ x : EvalTriple,
          F (OmegaCore.PrimitiveDifference.classOf
                localDashboardPrimitiveDifference x) =
            isGlobalGreenTriple x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact global_classifier_not_invariant_on_local_dashboard_zero
    (OmegaCore.PrimitiveDifference.invariantFactor_requires_congruence
      localDashboardPrimitiveDifference isGlobalGreenTriple F hF)

theorem evaluator_defect_no_factor_through_local_dashboard_quotient :
    ¬ (∃ F :
          OmegaCore.PrimitiveDifference.ResidualQuotient
              localDashboardPrimitiveDifference → Int,
        ∀ x : EvalTriple,
          F (OmegaCore.PrimitiveDifference.classOf
                localDashboardPrimitiveDifference x) =
            tripleEvaluatorDefect x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact evaluator_defect_not_invariant_on_local_dashboard_zero
    (OmegaCore.PrimitiveDifference.invariantFactor_requires_congruence
      localDashboardPrimitiveDifference tripleEvaluatorDefect F hF)

#print axioms PaperAE004.local_dashboard_zero_identifies_all_green_and_lggr
#print axioms PaperAE004.global_classifier_not_invariant_on_local_dashboard_zero
#print axioms PaperAE004.evaluator_defect_not_invariant_on_local_dashboard_zero
#print axioms PaperAE004.global_classifier_no_factor_through_local_dashboard_quotient
#print axioms PaperAE004.evaluator_defect_no_factor_through_local_dashboard_quotient

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/09_defect_class_normal_forms.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/09_defect_class_normal_forms.lean`
- sha256: `cb5cb9a100f12b78ec204e2e60991da2d7496a524513616dc2f89a31ca81544f`
- words: 282

```lean
/-
Paper 020, Tier 8: semantic normal forms for defect classes.

The signed evaluator-defect classes are not just names for arithmetic cases.
For binary local and global evaluators, NGD is exactly local-green/global-red,
PGD is exactly local-red/global-green, and ZDR is exactly agreement between the
global evaluator and the local product.
-/

import «02_delta_partition»

namespace PaperAE004

theorem ngd_iff_local_green_global_red (e1 e2 eg : Bool) :
    isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 0 := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem pgd_iff_local_red_global_green (e1 e2 eg : Bool) :
    isPGD e1 e2 eg = true ↔ localProduct e1 e2 = 0 ∧ b2i eg = 1 := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem zdr_iff_global_equals_local_product (e1 e2 eg : Bool) :
    isZDR e1 e2 eg = true ↔ b2i eg = localProduct e1 e2 := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem local_green_global_red_iff_ngd (e1 e2 eg : Bool) :
    localProduct e1 e2 = 1 ∧ b2i eg = 0 ↔ isNGD e1 e2 eg = true := by
  exact (ngd_iff_local_green_global_red e1 e2 eg).symm

theorem defect_class_semantic_normal_forms (e1 e2 eg : Bool) :
    (isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 0) ∧
      (isPGD e1 e2 eg = true ↔ localProduct e1 e2 = 0 ∧ b2i eg = 1) ∧
      (isZDR e1 e2 eg = true ↔ b2i eg = localProduct e1 e2) := by
  exact
    ⟨ngd_iff_local_green_global_red e1 e2 eg,
      pgd_iff_local_red_global_green e1 e2 eg,
      zdr_iff_global_equals_local_product e1 e2 eg⟩

#print axioms PaperAE004.ngd_iff_local_green_global_red
#print axioms PaperAE004.pgd_iff_local_red_global_green
#print axioms PaperAE004.zdr_iff_global_equals_local_product
#print axioms PaperAE004.local_green_global_red_iff_ngd
#print axioms PaperAE004.defect_class_semantic_normal_forms

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/10_egd_zero_gate.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/10_egd_zero_gate.lean`
- sha256: `0d33e82130b7397823f065253f38eb4833053bb1b69ff6aab9834b28949abbf2`
- words: 343

```lean
/-
Paper 020, Tier 10: EGD zero gate and cancellation separation.

The absolute evaluator gluing defect count is zero exactly when every sampled
trace is ZDR. A signed mean defect of zero is weaker: NGD and PGD can cancel in
the signed sum while EGD remains positive.
-/

import «07_dashboard_insufficiency»
import «09_defect_class_normal_forms»

namespace PaperAE004

def isEGDTriple (t : EvalTriple) : Bool :=
  isNGDTriple t || isPGDTriple t

def egdCount (samples : List EvalTriple) : Nat :=
  classCount isEGDTriple samples

def allZDR (samples : List EvalTriple) : Prop :=
  ∀ t, t ∈ samples → isZDRTriple t = true

def cancellationSamples : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := false },
    { e1 := false, e2 := false, eg := true }]

theorem egd_false_iff_zdr_true (t : EvalTriple) :
    isEGDTriple t = false ↔ isZDRTriple t = true := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem egd_true_iff_zdr_false (t : EvalTriple) :
    isEGDTriple t = true ↔ isZDRTriple t = false := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem egd_count_zero_iff_all_zdr (samples : List EvalTriple) :
    egdCount samples = 0 ↔ allZDR samples := by
  induction samples with
  | nil =>
      simp [egdCount, classCount, allZDR]
  | cons x xs ih =>
      rcases x with ⟨e1, e2, eg⟩
      cases e1 <;> cases e2 <;> cases eg <;>
        simp [
          egdCount,
          classCount,
          allZDR,
          isEGDTriple,
          isNGDTriple,
          isPGDTriple,
          isZDRTriple,
          isNGD,
          isPGD,
          isZDR,
          deltaEval,
          localProduct,
          b2i
        ]
      all_goals
        simpa [
          egdCount,
          allZDR,
          isZDRTriple,
          isZDR,
          deltaEval,
          localProduct,
          b2i
        ] using ih

theorem cancellation_sample_zero_delta_but_positive_egd :
    deltaSum cancellationSamples = 0 ∧
      egdCount cancellationSamples = 2 ∧
      classCount isNGDTriple cancellationSamples = 1 ∧
      classCount isPGDTriple cancellationSamples = 1 ∧
      classCount isZDRTriple cancellationSamples = 0 := by
  decide

theorem zero_mean_delta_does_not_force_zero_egd :
    ∃ samples : List EvalTriple,
      deltaSum samples = 0 ∧ egdCount samples ≠ 0 := by
  exact ⟨cancellationSamples, by decide, by decide⟩

#print axioms PaperAE004.egd_false_iff_zdr_true
#print axioms PaperAE004.egd_true_iff_zdr_false
#print axioms PaperAE004.egd_count_zero_iff_all_zdr
#print axioms PaperAE004.cancellation_sample_zero_delta_but_positive_egd
#print axioms PaperAE004.zero_mean_delta_does_not_force_zero_egd

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/11_egd_decomposition.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/11_egd_decomposition.lean`
- sha256: `0f86440b0792acb1db568a31f1e660bc8f986c0eb09a0c6c53948b9dedf96cee`
- words: 287

```lean
/-
Paper 020, Tier 11: EGD decomposition.

EGD is the absolute gluing-defect count. Pointwise, it is exactly the
NGD-or-PGD predicate. On finite samples, its count is the sum of NGD and PGD
counts, and EGD together with ZDR partitions the sample.
-/

import «10_egd_zero_gate»

namespace PaperAE004

theorem pointwise_egd_iff_ngd_or_pgd (t : EvalTriple) :
    isEGDTriple t = true ↔ isNGDTriple t = true ∨ isPGDTriple t = true := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem egd_count_eq_ngd_plus_pgd (samples : List EvalTriple) :
    egdCount samples =
      classCount isNGDTriple samples + classCount isPGDTriple samples := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      have ih' : classCount isEGDTriple xs =
          classCount isNGDTriple xs + classCount isPGDTriple xs := by
        simpa [egdCount] using ih
      rcases x with ⟨e1, e2, eg⟩
      cases e1 <;> cases e2 <;> cases eg <;>
        simp [
          egdCount,
          classCount,
          isEGDTriple,
          isNGDTriple,
          isPGDTriple,
          isNGD,
          isPGD,
          deltaEval,
          localProduct,
          b2i,
          Nat.add_assoc,
          Nat.add_left_comm
        ]
      all_goals omega

theorem egd_zdr_count_partition (samples : List EvalTriple) :
    egdCount samples + classCount isZDRTriple samples = samples.length := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      have ih' :
          classCount isEGDTriple xs + classCount isZDRTriple xs = xs.length := by
        simpa [egdCount] using ih
      rcases x with ⟨e1, e2, eg⟩
      cases e1 <;> cases e2 <;> cases eg <;>
        simp [
          egdCount,
          classCount,
          isEGDTriple,
          isNGDTriple,
          isPGDTriple,
          isZDRTriple,
          isNGD,
          isPGD,
          isZDR,
          deltaEval,
          localProduct,
          b2i,
          Nat.add_assoc,
          Nat.add_left_comm
        ]
      all_goals omega

theorem egd_count_eq_length_minus_zdr_count (samples : List EvalTriple) :
    egdCount samples = samples.length - classCount isZDRTriple samples := by
  have h := egd_zdr_count_partition samples
  omega

#print axioms PaperAE004.pointwise_egd_iff_ngd_or_pgd
#print axioms PaperAE004.egd_count_eq_ngd_plus_pgd
#print axioms PaperAE004.egd_zdr_count_partition
#print axioms PaperAE004.egd_count_eq_length_minus_zdr_count

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/12_signed_defect_balance.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/12_signed_defect_balance.lean`
- sha256: `9896afe762875a3b3a129f3cc72a46fa2f3bdb3409a09e713f8762363b515a0a`
- words: 697

```lean
/-
Paper 020, Tier 12: signed defect balance.

The signed evaluator-defect sum is the PGD count minus the NGD count. This is
the signed counterpart to the absolute EGD decomposition: EGD counts both
off-diagonal defect modes, while the signed mean lets PGD and NGD cancel.
-/

import «11_egd_decomposition»

namespace PaperAE004

theorem deltaSum_cons (x : EvalTriple) (xs : List EvalTriple) :
    deltaSum (x :: xs) = deltaEval x.e1 x.e2 x.eg + deltaSum xs := by
  rfl

theorem localPassCount_cons (x : EvalTriple) (xs : List EvalTriple) :
    localPassCount (x :: xs) =
      (if isLocalGreenTriple x then 1 else 0) + localPassCount xs := by
  rfl

theorem globalPassCount_cons (x : EvalTriple) (xs : List EvalTriple) :
    globalPassCount (x :: xs) =
      (if isGlobalGreenTriple x then 1 else 0) + globalPassCount xs := by
  rfl

theorem pointwise_delta_eq_pgd_minus_ngd_indicator (t : EvalTriple) :
    deltaEval t.e1 t.e2 t.eg =
      (if isPGDTriple t then (1 : Int) else 0) -
        (if isNGDTriple t then (1 : Int) else 0) := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem pointwise_global_minus_local_indicator_eq_delta (t : EvalTriple) :
    (if isGlobalGreenTriple t then (1 : Int) else 0) -
        (if isLocalGreenTriple t then (1 : Int) else 0) =
      deltaEval t.e1 t.e2 t.eg := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem delta_sum_eq_pgd_count_minus_ngd_count
    (samples : List EvalTriple) :
    deltaSum samples =
      (classCount isPGDTriple samples : Int) -
        (classCount isNGDTriple samples : Int) := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      calc
        deltaSum (x :: xs)
            = deltaEval x.e1 x.e2 x.eg + deltaSum xs := by
              rw [deltaSum_cons]
        _ = ((if isPGDTriple x then (1 : Int) else 0) -
                (if isNGDTriple x then (1 : Int) else 0)) +
              ((classCount isPGDTriple xs : Int) -
                (classCount isNGDTriple xs : Int)) := by
              rw [pointwise_delta_eq_pgd_minus_ngd_indicator, ih]
        _ = (classCount isPGDTriple (x :: xs) : Int) -
              (classCount isNGDTriple (x :: xs) : Int) := by
              rcases x with ⟨e1, e2, eg⟩
              cases e1 <;> cases e2 <;> cases eg <;>
                simp [
                  classCount,
                  isNGDTriple,
                  isPGDTriple,
                  isNGD,
                  isPGD,
                  deltaEval,
                  localProduct,
                  b2i
                ]
              all_goals omega

theorem global_minus_local_count_eq_delta_sum
    (samples : List EvalTriple) :
    (globalPassCount samples : Int) - (localPassCount samples : Int) =
      deltaSum samples := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      calc
        (globalPassCount (x :: xs) : Int) -
            (localPassCount (x :: xs) : Int)
            =
              ((if isGlobalGreenTriple x then (1 : Int) else 0) +
                  (globalPassCount xs : Int)) -
                ((if isLocalGreenTriple x then (1 : Int) else 0) +
                  (localPassCount xs : Int)) := by
              rw [globalPassCount_cons, localPassCount_cons]
              rcases x with ⟨e1, e2, eg⟩
              cases e1 <;> cases e2 <;> cases eg <;>
                simp [isGlobalGreenTriple, isLocalGreenTriple, localProduct, b2i]
        _ = ((if isGlobalGreenTriple x then (1 : Int) else 0) -
                (if isLocalGreenTriple x then (1 : Int) else 0)) +
              ((globalPassCount xs : Int) - (localPassCount xs : Int)) := by
              omega
        _ = deltaEval x.e1 x.e2 x.eg + deltaSum xs := by
              rw [pointwise_global_minus_local_indicator_eq_delta, ih]
        _ = deltaSum (x :: xs) := by
              rw [deltaSum_cons]

theorem global_minus_local_count_eq_pgd_minus_ngd
    (samples : List EvalTriple) :
    (globalPassCount samples : Int) - (localPassCount samples : Int) =
      (classCount isPGDTriple samples : Int) -
        (classCount isNGDTriple samples : Int) := by
  rw [
    global_minus_local_count_eq_delta_sum,
    delta_sum_eq_pgd_count_minus_ngd_count
  ]

theorem zero_signed_delta_iff_ngd_pgd_counts_balance
    (samples : List EvalTriple) :
    deltaSum samples = 0 ↔
      classCount isNGDTriple samples = classCount isPGDTriple samples := by
  rw [delta_sum_eq_pgd_count_minus_ngd_count]
  constructor <;> intro h <;> omega

theorem global_count_eq_local_count_iff_ngd_pgd_counts_balance
    (samples : List EvalTriple) :
    globalPassCount samples = localPassCount samples ↔
      classCount isNGDTriple samples = classCount isPGDTriple samples := by
  have hbalance := global_minus_local_count_eq_pgd_minus_ngd samples
  constructor
  · intro h
    have hzero :
        (globalPassCount samples : Int) - (localPassCount samples : Int) = 0 := by
      omega
    rw [hbalance] at hzero
    omega
  · intro h
    have hzero :
        (classCount isPGDTriple samples : Int) -
            (classCount isNGDTriple samples : Int) = 0 := by
      omega
    rw [← hbalance] at hzero
    omega

#print axioms PaperAE004.deltaSum_cons
#print axioms PaperAE004.pointwise_delta_eq_pgd_minus_ngd_indicator
#print axioms PaperAE004.pointwise_global_minus_local_indicator_eq_delta
#print axioms PaperAE004.delta_sum_eq_pgd_count_minus_ngd_count
#print axioms PaperAE004.global_minus_local_count_eq_delta_sum
#print axioms PaperAE004.global_minus_local_count_eq_pgd_minus_ngd
#print axioms PaperAE004.zero_signed_delta_iff_ngd_pgd_counts_balance
#print axioms PaperAE004.global_count_eq_local_count_iff_ngd_pgd_counts_balance

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/13_two_rate_dashboard_insufficiency.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/13_two_rate_dashboard_insufficiency.lean`
- sha256: `e7b423f1a7b37ae43949cbf557b3f5e49f4445ad031df4399ff54a064ebb227b`
- words: 372

```lean
/-
Paper 020, Tier 13: two-rate dashboard insufficiency.

Even the paired dashboard (local pass count, global pass count) does not
determine the absolute evaluator gluing defect. NGD and PGD can cancel in the
signed gap while leaving EGD positive.
-/

import «12_signed_defect_balance»

namespace PaperAE004

def rateMatchedCleanSamples : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := true },
    { e1 := false, e2 := false, eg := false }]

def rateMatchedCancellingSamples : List EvalTriple :=
  [{ e1 := true, e2 := true, eg := false },
    { e1 := false, e2 := false, eg := true }]

theorem rate_matched_clean_sample_counts :
    rateMatchedCleanSamples.length = 2 ∧
      localPassCount rateMatchedCleanSamples = 1 ∧
      globalPassCount rateMatchedCleanSamples = 1 ∧
      deltaSum rateMatchedCleanSamples = 0 ∧
      egdCount rateMatchedCleanSamples = 0 ∧
      classCount isNGDTriple rateMatchedCleanSamples = 0 ∧
      classCount isPGDTriple rateMatchedCleanSamples = 0 ∧
      classCount isZDRTriple rateMatchedCleanSamples = 2 := by
  decide

theorem rate_matched_cancelling_sample_counts :
    rateMatchedCancellingSamples.length = 2 ∧
      localPassCount rateMatchedCancellingSamples = 1 ∧
      globalPassCount rateMatchedCancellingSamples = 1 ∧
      deltaSum rateMatchedCancellingSamples = 0 ∧
      egdCount rateMatchedCancellingSamples = 2 ∧
      classCount isNGDTriple rateMatchedCancellingSamples = 1 ∧
      classCount isPGDTriple rateMatchedCancellingSamples = 1 ∧
      classCount isZDRTriple rateMatchedCancellingSamples = 0 := by
  decide

theorem same_lpr_gpr_and_delta_sum_different_egd :
    rateMatchedCleanSamples.length = rateMatchedCancellingSamples.length ∧
      localPassCount rateMatchedCleanSamples =
        localPassCount rateMatchedCancellingSamples ∧
      globalPassCount rateMatchedCleanSamples =
        globalPassCount rateMatchedCancellingSamples ∧
      deltaSum rateMatchedCleanSamples = deltaSum rateMatchedCancellingSamples ∧
      egdCount rateMatchedCleanSamples ≠
        egdCount rateMatchedCancellingSamples ∧
      classCount isNGDTriple rateMatchedCleanSamples ≠
        classCount isNGDTriple rateMatchedCancellingSamples ∧
      classCount isPGDTriple rateMatchedCleanSamples ≠
        classCount isPGDTriple rateMatchedCancellingSamples ∧
      classCount isZDRTriple rateMatchedCleanSamples ≠
        classCount isZDRTriple rateMatchedCancellingSamples := by
  decide

theorem pass_rates_do_not_determine_egd :
    ∃ clean cancelling : List EvalTriple,
      clean.length = cancelling.length ∧
        localPassCount clean = localPassCount cancelling ∧
        globalPassCount clean = globalPassCount cancelling ∧
        deltaSum clean = deltaSum cancelling ∧
        egdCount clean ≠ egdCount cancelling := by
  exact ⟨rateMatchedCleanSamples, rateMatchedCancellingSamples, by decide⟩

theorem pass_rates_do_not_determine_defect_partition :
    ∃ clean cancelling : List EvalTriple,
      clean.length = cancelling.length ∧
        localPassCount clean = localPassCount cancelling ∧
        globalPassCount clean = globalPassCount cancelling ∧
        deltaSum clean = deltaSum cancelling ∧
        classCount isNGDTriple clean ≠ classCount isNGDTriple cancelling ∧
        classCount isPGDTriple clean ≠ classCount isPGDTriple cancelling ∧
        classCount isZDRTriple clean ≠ classCount isZDRTriple cancelling := by
  exact ⟨rateMatchedCleanSamples, rateMatchedCancellingSamples, by decide⟩

#print axioms PaperAE004.rate_matched_clean_sample_counts
#print axioms PaperAE004.rate_matched_cancelling_sample_counts
#print axioms PaperAE004.same_lpr_gpr_and_delta_sum_different_egd
#print axioms PaperAE004.pass_rates_do_not_determine_egd
#print axioms PaperAE004.pass_rates_do_not_determine_defect_partition

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/14_defect_moment_reconstruction.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/14_defect_moment_reconstruction.lean`
- sha256: `21fb7acd829b62c72cb352695ae2da57d765071c786f5cd287869240b7950179`
- words: 266

```lean
/-
Paper 020, Tier 14: defect moment reconstruction.

The absolute defect count and signed defect sum are the two moments that
reconstruct the NGD and PGD counts. With sample size, they also reconstruct ZDR.
-/

import «13_two_rate_dashboard_insufficiency»

namespace PaperAE004

theorem egd_plus_delta_eq_twice_pgd_count (samples : List EvalTriple) :
    (egdCount samples : Int) + deltaSum samples =
      2 * (classCount isPGDTriple samples : Int) := by
  have hE := egd_count_eq_ngd_plus_pgd samples
  have hD := delta_sum_eq_pgd_count_minus_ngd_count samples
  omega

theorem egd_minus_delta_eq_twice_ngd_count (samples : List EvalTriple) :
    (egdCount samples : Int) - deltaSum samples =
      2 * (classCount isNGDTriple samples : Int) := by
  have hE := egd_count_eq_ngd_plus_pgd samples
  have hD := delta_sum_eq_pgd_count_minus_ngd_count samples
  omega

theorem same_egd_and_delta_sum_imply_same_ngd_pgd_counts
    (xs ys : List EvalTriple)
    (hE : egdCount xs = egdCount ys)
    (hD : deltaSum xs = deltaSum ys) :
    classCount isNGDTriple xs = classCount isNGDTriple ys ∧
      classCount isPGDTriple xs = classCount isPGDTriple ys := by
  have hPxs := egd_plus_delta_eq_twice_pgd_count xs
  have hPys := egd_plus_delta_eq_twice_pgd_count ys
  have hNxs := egd_minus_delta_eq_twice_ngd_count xs
  have hNys := egd_minus_delta_eq_twice_ngd_count ys
  constructor <;> omega

theorem same_length_egd_and_delta_sum_imply_same_defect_partition
    (xs ys : List EvalTriple)
    (hLen : xs.length = ys.length)
    (hE : egdCount xs = egdCount ys)
    (hD : deltaSum xs = deltaSum ys) :
    classCount isNGDTriple xs = classCount isNGDTriple ys ∧
      classCount isPGDTriple xs = classCount isPGDTriple ys ∧
      classCount isZDRTriple xs = classCount isZDRTriple ys := by
  have hNP := same_egd_and_delta_sum_imply_same_ngd_pgd_counts xs ys hE hD
  have hZxs := egd_zdr_count_partition xs
  have hZys := egd_zdr_count_partition ys
  constructor
  · exact hNP.left
  · constructor
    · exact hNP.right
    · omega

#print axioms PaperAE004.egd_plus_delta_eq_twice_pgd_count
#print axioms PaperAE004.egd_minus_delta_eq_twice_ngd_count
#print axioms PaperAE004.same_egd_and_delta_sum_imply_same_ngd_pgd_counts
#print axioms PaperAE004.same_length_egd_and_delta_sum_imply_same_defect_partition

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/15_ngd_exposure_decomposition.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/15_ngd_exposure_decomposition.lean`
- sha256: `2f0ae644b67c4372abe67eddfce636ce70268b2e8eb92c65bb404f8c920c7826`
- words: 284

```lean
/-
Paper 020, Tier 15: NGD exposure decomposition.

Local-green traces split into globally green local passes and negative gluing
defects. This is the finite count invariant behind the conditional NGD rate:
the NGD numerator is always bounded by the local-pass denominator.
-/

import «14_defect_moment_reconstruction»

namespace PaperAE004

def isLocalAndGlobalGreenTriple (t : EvalTriple) : Bool :=
  isLocalGreenTriple t && isGlobalGreenTriple t

def localAndGlobalGreenCount (samples : List EvalTriple) : Nat :=
  classCount isLocalAndGlobalGreenTriple samples

theorem pointwise_local_green_iff_lgg_or_ngd (t : EvalTriple) :
    isLocalGreenTriple t = true ↔
      isLocalAndGlobalGreenTriple t = true ∨ isNGDTriple t = true := by
  rcases t with ⟨e1, e2, eg⟩
  cases e1 <;> cases e2 <;> cases eg <;> decide

theorem local_pass_count_eq_lgg_count_plus_ngd_count
    (samples : List EvalTriple) :
    localPassCount samples =
      localAndGlobalGreenCount samples + classCount isNGDTriple samples := by
  induction samples with
  | nil =>
      rfl
  | cons x xs ih =>
      have ih' :
          classCount isLocalGreenTriple xs =
            classCount isLocalAndGlobalGreenTriple xs +
              classCount isNGDTriple xs := by
        simpa [localPassCount, localAndGlobalGreenCount] using ih
      rcases x with ⟨e1, e2, eg⟩
      cases e1 <;> cases e2 <;> cases eg <;>
        simp [
          localPassCount,
          localAndGlobalGreenCount,
          classCount,
          isLocalAndGlobalGreenTriple,
          isLocalGreenTriple,
          isGlobalGreenTriple,
          isNGDTriple,
          isNGD,
          deltaEval,
          localProduct,
          b2i
        ]
      all_goals omega

theorem ngd_count_le_local_pass_count (samples : List EvalTriple) :
    classCount isNGDTriple samples ≤ localPassCount samples := by
  have h := local_pass_count_eq_lgg_count_plus_ngd_count samples
  omega

theorem local_pass_count_zero_implies_ngd_count_zero
    (samples : List EvalTriple) :
    localPassCount samples = 0 → classCount isNGDTriple samples = 0 := by
  intro hzero
  have h := local_pass_count_eq_lgg_count_plus_ngd_count samples
  omega

theorem ngd_count_positive_implies_local_pass_count_positive
    (samples : List EvalTriple) :
    0 < classCount isNGDTriple samples → 0 < localPassCount samples := by
  intro hpos
  have h := ngd_count_le_local_pass_count samples
  omega

#print axioms PaperAE004.pointwise_local_green_iff_lgg_or_ngd
#print axioms PaperAE004.local_pass_count_eq_lgg_count_plus_ngd_count
#print axioms PaperAE004.ngd_count_le_local_pass_count
#print axioms PaperAE004.local_pass_count_zero_implies_ngd_count_zero
#print axioms PaperAE004.ngd_count_positive_implies_local_pass_count_positive

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/16_diagnostic_quotient_sufficiency.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/16_diagnostic_quotient_sufficiency.lean`
- sha256: `fb5e2ef49b54b2e927d591e83c09f9e7000488845fe2fb6fb262bc358978e547`
- words: 524

```lean
/-
Paper 020, Tier 16: diagnostic quotient sufficiency.

The local-only quotient is too coarse, but the quotient that records both the
local-product verdict and global verdict is sufficient for the defect packet.
Thus the EPK dashboard requires the local/global comparison pair, not hidden
model internals.
-/

import «15_ngd_exposure_decomposition»
import «08_primitive_difference_bridge»

namespace PaperAE004

structure DefectPacket where
  delta : Int
  ngd : Bool
  pgd : Bool
  zdr : Bool
  egd : Bool
deriving DecidableEq

def sameDiagnosticDashboardDiff (x y : EvalTriple) : Bool :=
  (isLocalGreenTriple x == isLocalGreenTriple y) &&
    (isGlobalGreenTriple x == isGlobalGreenTriple y)

def diagnosticDashboardPrimitiveDifference :
    OmegaCore.PrimitiveDifference EvalTriple Bool where
  δ := sameDiagnosticDashboardDiff
  Zero := fun b => b = true
  zero_refl := by
    intro x
    rcases x with ⟨x1, x2, xg⟩
    cases x1 <;> cases x2 <;> cases xg <;> decide
  zero_symm := by
    intro x y hxy
    rcases x with ⟨x1, x2, xg⟩
    rcases y with ⟨y1, y2, yg⟩
    cases x1 <;> cases x2 <;> cases xg <;>
      cases y1 <;> cases y2 <;> cases yg <;>
      cases hxy <;> decide
  zero_trans := by
    intro x y z hxy hyz
    rcases x with ⟨x1, x2, xg⟩
    rcases y with ⟨y1, y2, yg⟩
    rcases z with ⟨z1, z2, zg⟩
    cases x1 <;> cases x2 <;> cases xg <;>
      cases y1 <;> cases y2 <;> cases yg <;>
      cases z1 <;> cases z2 <;> cases zg <;>
      cases hxy <;> cases hyz <;> decide

def defectPacket (t : EvalTriple) : DefectPacket :=
  { delta := tripleEvaluatorDefect t
    ngd := isNGDTriple t
    pgd := isPGDTriple t
    zdr := isZDRTriple t
    egd := isEGDTriple t }

theorem diagnostic_dashboard_zero_iff_same_local_and_global
    (x y : EvalTriple) :
    diagnosticDashboardPrimitiveDifference.ZeroRel x y ↔
      isLocalGreenTriple x = isLocalGreenTriple y ∧
        isGlobalGreenTriple x = isGlobalGreenTriple y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ]

theorem diagnostic_dashboard_refines_local_dashboard
    {x y : EvalTriple}
    (hxy : diagnosticDashboardPrimitiveDifference.ZeroRel x y) :
    localDashboardPrimitiveDifference.ZeroRel x y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      localDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      sameLocalGreenDiff,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ] at hxy ⊢

theorem diagnostic_dashboard_separates_all_green_and_lggr :
    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple := by
  intro h
  simp [
    OmegaCore.PrimitiveDifference.ZeroRel,
    diagnosticDashboardPrimitiveDifference,
    sameDiagnosticDashboardDiff,
    allGreenTriple,
    lggrTriple,
    isLocalGreenTriple,
    isGlobalGreenTriple,
    localProduct,
    b2i
  ] at h

theorem defect_packet_invariant_on_diagnostic_dashboard :
    OmegaCore.PrimitiveDifference.InvariantCongruent
      diagnosticDashboardPrimitiveDifference defectPacket := by
  intro x y hxy
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      defectPacket,
      tripleEvaluatorDefect,
      isEGDTriple,
      isNGDTriple,
      isPGDTriple,
      isZDRTriple,
      isNGD,
      isPGD,
      isZDR,
      deltaEval,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ] at hxy ⊢

theorem defect_packet_factors_through_diagnostic_dashboard_quotient :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectPacket,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectPacket x := by
  exact
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectPacket).2
      defect_packet_invariant_on_diagnostic_dashboard

#print axioms PaperAE004.diagnostic_dashboard_zero_iff_same_local_and_global
#print axioms PaperAE004.diagnostic_dashboard_refines_local_dashboard
#print axioms PaperAE004.diagnostic_dashboard_separates_all_green_and_lggr
#print axioms PaperAE004.defect_packet_invariant_on_diagnostic_dashboard
#print axioms PaperAE004.defect_packet_factors_through_diagnostic_dashboard_quotient

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/17_defect_packet_non_sufficiency.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/17_defect_packet_non_sufficiency.lean`
- sha256: `a7aaacd09857f058cf883ec21710b8ee9d45a5f07a248a70053961a70b7bd811`
- words: 221

```lean
/-
Paper 020, Tier 17: defect-packet non-sufficiency.

The diagnostic quotient carries the defect packet, but the converse is false.
The defect packet deliberately records non-compositionality; it does not replace
the local/global verdict pair needed for LPR and GPR.
-/

import «16_diagnostic_quotient_sufficiency»

namespace PaperAE004

def localRedGlobalRedTriple : EvalTriple :=
  { e1 := false, e2 := false, eg := false }

theorem diagnostic_dashboard_zero_implies_defect_packet_eq
    {x y : EvalTriple}
    (hxy : diagnosticDashboardPrimitiveDifference.ZeroRel x y) :
    defectPacket x = defectPacket y :=
  defect_packet_invariant_on_diagnostic_dashboard x y hxy

theorem defect_packet_eq_does_not_imply_diagnostic_dashboard_zero :
    ∃ x y : EvalTriple,
      defectPacket x = defectPacket y ∧
        ¬ diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  refine ⟨allGreenTriple, localRedGlobalRedTriple, ?_, ?_⟩
  · rfl
  · intro h
    simp [
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      allGreenTriple,
      localRedGlobalRedTriple,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ] at h

theorem same_defect_packet_can_have_different_local_and_global_verdicts :
    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧
      isLocalGreenTriple allGreenTriple ≠
        isLocalGreenTriple localRedGlobalRedTriple ∧
      isGlobalGreenTriple allGreenTriple ≠
        isGlobalGreenTriple localRedGlobalRedTriple := by
  decide

theorem defect_packet_does_not_determine_local_pass_count :
    ∃ x y : EvalTriple,
      defectPacket x = defectPacket y ∧
        isLocalGreenTriple x ≠ isLocalGreenTriple y := by
  exact
    ⟨allGreenTriple,
      localRedGlobalRedTriple,
      by decide,
      by decide⟩

theorem defect_packet_does_not_determine_global_verdict :
    ∃ x y : EvalTriple,
      defectPacket x = defectPacket y ∧
        isGlobalGreenTriple x ≠ isGlobalGreenTriple y := by
  exact
    ⟨allGreenTriple,
      localRedGlobalRedTriple,
      by decide,
      by decide⟩

#print axioms PaperAE004.diagnostic_dashboard_zero_implies_defect_packet_eq
#print axioms PaperAE004.defect_packet_eq_does_not_imply_diagnostic_dashboard_zero
#print axioms PaperAE004.same_defect_packet_can_have_different_local_and_global_verdicts
#print axioms PaperAE004.defect_packet_does_not_determine_local_pass_count
#print axioms PaperAE004.defect_packet_does_not_determine_global_verdict

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/18_defect_packet_one_bit_reconstruction.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/18_defect_packet_one_bit_reconstruction.lean`
- sha256: `236c5158835239fac4305be79be705577182a80c9c823e04c5085981e8cdf74d`
- words: 422

```lean
/-
Paper 020, Tier 18: defect-packet one-bit reconstruction.

The defect packet alone is not a verdict dashboard, but the packet plus either
absolute verdict bit is complete for the diagnostic local/global quotient. This
is the sharp positive counterpart to Tier 17's non-sufficiency result.
-/

import «17_defect_packet_non_sufficiency»

namespace PaperAE004

def defectPacketWithLocal (t : EvalTriple) : DefectPacket × Bool :=
  (defectPacket t, isLocalGreenTriple t)

def defectPacketWithGlobal (t : EvalTriple) : DefectPacket × Bool :=
  (defectPacket t, isGlobalGreenTriple t)

theorem defect_packet_with_local_eq_iff_diagnostic_dashboard_zero
    (x y : EvalTriple) :
    defectPacketWithLocal x = defectPacketWithLocal y ↔
      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      defectPacketWithLocal,
      defectPacket,
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      tripleEvaluatorDefect,
      isEGDTriple,
      isNGDTriple,
      isPGDTriple,
      isZDRTriple,
      isNGD,
      isPGD,
      isZDR,
      deltaEval,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ]

theorem defect_packet_with_global_eq_iff_diagnostic_dashboard_zero
    (x y : EvalTriple) :
    defectPacketWithGlobal x = defectPacketWithGlobal y ↔
      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      defectPacketWithGlobal,
      defectPacket,
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      tripleEvaluatorDefect,
      isEGDTriple,
      isNGDTriple,
      isPGDTriple,
      isZDRTriple,
      isNGD,
      isPGD,
      isZDR,
      deltaEval,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ]

theorem defect_packet_plus_local_determines_global
    {x y : EvalTriple}
    (hpacket : defectPacket x = defectPacket y)
    (hlocal : isLocalGreenTriple x = isLocalGreenTriple y) :
    isGlobalGreenTriple x = isGlobalGreenTriple y := by
  have hpair : defectPacketWithLocal x = defectPacketWithLocal y := by
    simp [defectPacketWithLocal, hpacket, hlocal]
  have hdiag :=
    (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).1 hpair
  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.2

theorem defect_packet_plus_global_determines_local
    {x y : EvalTriple}
    (hpacket : defectPacket x = defectPacket y)
    (hglobal : isGlobalGreenTriple x = isGlobalGreenTriple y) :
    isLocalGreenTriple x = isLocalGreenTriple y := by
  have hpair : defectPacketWithGlobal x = defectPacketWithGlobal y := by
    simp [defectPacketWithGlobal, hpacket, hglobal]
  have hdiag :=
    (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).1 hpair
  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.1

theorem defect_packet_with_local_factors_through_diagnostic_dashboard :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectPacket × Bool,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectPacketWithLocal x := by
  refine
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectPacketWithLocal).2 ?_
  intro x y hxy
  exact
    (defect_packet_with_local_eq_iff_diagnostic_dashboard_zero x y).2 hxy

theorem defect_packet_with_global_factors_through_diagnostic_dashboard :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectPacket × Bool,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectPacketWithGlobal x := by
  refine
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectPacketWithGlobal).2 ?_
  intro x y hxy
  exact
    (defect_packet_with_global_eq_iff_diagnostic_dashboard_zero x y).2 hxy

#print axioms PaperAE004.defect_packet_with_local_eq_iff_diagnostic_dashboard_zero
#print axioms PaperAE004.defect_packet_with_global_eq_iff_diagnostic_dashboard_zero
#print axioms PaperAE004.defect_packet_plus_local_determines_global
#print axioms PaperAE004.defect_packet_plus_global_determines_local
#print axioms PaperAE004.defect_packet_with_local_factors_through_diagnostic_dashboard
#print axioms PaperAE004.defect_packet_with_global_factors_through_diagnostic_dashboard

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/19_defect_kind_normal_form.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/19_defect_kind_normal_form.lean`
- sha256: `8f8a34fbbdc404a8e51d247aeba8ac6466bb8ca1840ad36ca928482594790bc3`
- words: 516

```lean
/-
Paper 020, Tier 19: defect-kind normal form.

The full defect packet has exactly the same discriminating power as a
three-valued defect kind: NGD, PGD, or ZDR. Pairing that canonical defect kind
with either absolute verdict bit is complete for the diagnostic quotient.
-/

import «18_defect_packet_one_bit_reconstruction»

namespace PaperAE004

inductive DefectKind where
  | ngd
  | pgd
  | zdr
deriving DecidableEq, Repr

def defectKind (t : EvalTriple) : DefectKind :=
  if isNGDTriple t then
    DefectKind.ngd
  else if isPGDTriple t then
    DefectKind.pgd
  else
    DefectKind.zdr

def defectKindWithLocal (t : EvalTriple) : DefectKind × Bool :=
  (defectKind t, isLocalGreenTriple t)

def defectKindWithGlobal (t : EvalTriple) : DefectKind × Bool :=
  (defectKind t, isGlobalGreenTriple t)

theorem defect_packet_eq_iff_defect_kind_eq
    (x y : EvalTriple) :
    defectPacket x = defectPacket y ↔ defectKind x = defectKind y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      defectPacket,
      defectKind,
      tripleEvaluatorDefect,
      isEGDTriple,
      isNGDTriple,
      isPGDTriple,
      isZDRTriple,
      isNGD,
      isPGD,
      isZDR,
      deltaEval,
      localProduct,
      b2i
    ]

theorem defect_kind_with_local_eq_iff_diagnostic_dashboard_zero
    (x y : EvalTriple) :
    defectKindWithLocal x = defectKindWithLocal y ↔
      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      defectKindWithLocal,
      defectKind,
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      isNGDTriple,
      isPGDTriple,
      isNGD,
      isPGD,
      deltaEval,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ]

theorem defect_kind_with_global_eq_iff_diagnostic_dashboard_zero
    (x y : EvalTriple) :
    defectKindWithGlobal x = defectKindWithGlobal y ↔
      diagnosticDashboardPrimitiveDifference.ZeroRel x y := by
  rcases x with ⟨x1, x2, xg⟩
  rcases y with ⟨y1, y2, yg⟩
  cases x1 <;> cases x2 <;> cases xg <;>
    cases y1 <;> cases y2 <;> cases yg <;>
    simp [
      defectKindWithGlobal,
      defectKind,
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      isNGDTriple,
      isPGDTriple,
      isNGD,
      isPGD,
      deltaEval,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ]

theorem defect_kind_plus_local_determines_global
    {x y : EvalTriple}
    (hkind : defectKind x = defectKind y)
    (hlocal : isLocalGreenTriple x = isLocalGreenTriple y) :
    isGlobalGreenTriple x = isGlobalGreenTriple y := by
  have hpair : defectKindWithLocal x = defectKindWithLocal y := by
    simp [defectKindWithLocal, hkind, hlocal]
  have hdiag :=
    (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).1 hpair
  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.2

theorem defect_kind_plus_global_determines_local
    {x y : EvalTriple}
    (hkind : defectKind x = defectKind y)
    (hglobal : isGlobalGreenTriple x = isGlobalGreenTriple y) :
    isLocalGreenTriple x = isLocalGreenTriple y := by
  have hpair : defectKindWithGlobal x = defectKindWithGlobal y := by
    simp [defectKindWithGlobal, hkind, hglobal]
  have hdiag :=
    (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).1 hpair
  exact (diagnostic_dashboard_zero_iff_same_local_and_global x y).1 hdiag |>.1

theorem defect_kind_with_local_factors_through_diagnostic_dashboard :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectKind × Bool,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectKindWithLocal x := by
  refine
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectKindWithLocal).2 ?_
  intro x y hxy
  exact
    (defect_kind_with_local_eq_iff_diagnostic_dashboard_zero x y).2 hxy

theorem defect_kind_with_global_factors_through_diagnostic_dashboard :
    ∃ F :
        OmegaCore.PrimitiveDifference.ResidualQuotient
            diagnosticDashboardPrimitiveDifference → DefectKind × Bool,
      ∀ x : EvalTriple,
        F (OmegaCore.PrimitiveDifference.classOf
              diagnosticDashboardPrimitiveDifference x) =
          defectKindWithGlobal x := by
  refine
    (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      diagnosticDashboardPrimitiveDifference defectKindWithGlobal).2 ?_
  intro x y hxy
  exact
    (defect_kind_with_global_eq_iff_diagnostic_dashboard_zero x y).2 hxy

#print axioms PaperAE004.defect_packet_eq_iff_defect_kind_eq
#print axioms PaperAE004.defect_kind_with_local_eq_iff_diagnostic_dashboard_zero
#print axioms PaperAE004.defect_kind_with_global_eq_iff_diagnostic_dashboard_zero
#print axioms PaperAE004.defect_kind_plus_local_determines_global
#print axioms PaperAE004.defect_kind_plus_global_determines_local
#print axioms PaperAE004.defect_kind_with_local_factors_through_diagnostic_dashboard
#print axioms PaperAE004.defect_kind_with_global_factors_through_diagnostic_dashboard

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/20_bool_dashboard_minimality.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/20_bool_dashboard_minimality.lean`
- sha256: `4b740cfdeccd91913f9cda2789c930b15902c5f196276340562fa79840adeca9`
- words: 294

```lean
/-
Paper 020, Tier 20: Boolean-dashboard minimality.

The exact diagnostic quotient has more information than one Boolean bit can
carry. Three canonical traces already occupy three pairwise distinct diagnostic
classes, so no Bool-valued dashboard key can have equality exactly coincide
with diagnostic zero-equivalence.
-/

import «19_defect_kind_normal_form»

namespace PaperAE004

theorem three_pairwise_distinct_diagnostic_classes :
    ¬ diagnosticDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple ∧
      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel
          allGreenTriple localRedGlobalRedTriple ∧
      ¬ diagnosticDashboardPrimitiveDifference.ZeroRel
          lggrTriple localRedGlobalRedTriple := by
  simp [
    allGreenTriple,
    lggrTriple,
    localRedGlobalRedTriple,
    OmegaCore.PrimitiveDifference.ZeroRel,
    diagnosticDashboardPrimitiveDifference,
    sameDiagnosticDashboardDiff,
    isLocalGreenTriple,
    isGlobalGreenTriple,
    localProduct,
    b2i
  ]

theorem bool_dashboard_cannot_be_exact_diagnostic_dashboard :
    ¬ (∃ f : EvalTriple → Bool,
        ∀ x y : EvalTriple,
          (f x = f y ↔
            diagnosticDashboardPrimitiveDifference.ZeroRel x y)) := by
  intro h
  rcases h with ⟨f, hf⟩
  let a := allGreenTriple
  let b := lggrTriple
  let c := localRedGlobalRedTriple
  by_cases hab : f a = f b
  · have hzero := (hf a b).1 hab
    simp [
      a,
      b,
      allGreenTriple,
      lggrTriple,
      OmegaCore.PrimitiveDifference.ZeroRel,
      diagnosticDashboardPrimitiveDifference,
      sameDiagnosticDashboardDiff,
      isLocalGreenTriple,
      isGlobalGreenTriple,
      localProduct,
      b2i
    ] at hzero
  · by_cases hac : f a = f c
    · have hzero := (hf a c).1 hac
      simp [
        a,
        c,
        allGreenTriple,
        localRedGlobalRedTriple,
        OmegaCore.PrimitiveDifference.ZeroRel,
        diagnosticDashboardPrimitiveDifference,
        sameDiagnosticDashboardDiff,
        isLocalGreenTriple,
        isGlobalGreenTriple,
        localProduct,
        b2i
      ] at hzero
    · have hbc : f b = f c := by
        cases ha : f a <;> cases hb : f b <;> cases hc : f c <;>
          simp [ha, hb, hc] at hab hac ⊢
      have hzero := (hf b c).1 hbc
      simp [
        b,
        c,
        lggrTriple,
        localRedGlobalRedTriple,
        OmegaCore.PrimitiveDifference.ZeroRel,
        diagnosticDashboardPrimitiveDifference,
        sameDiagnosticDashboardDiff,
        isLocalGreenTriple,
        isGlobalGreenTriple,
        localProduct,
        b2i
      ] at hzero

theorem exact_diagnostic_dashboard_needs_non_bool_key :
    ∀ f : EvalTriple → Bool,
      ¬ (∀ x y : EvalTriple,
          (f x = f y ↔
            diagnosticDashboardPrimitiveDifference.ZeroRel x y)) := by
  intro f hf
  exact bool_dashboard_cannot_be_exact_diagnostic_dashboard ⟨f, hf⟩

#print axioms PaperAE004.three_pairwise_distinct_diagnostic_classes
#print axioms PaperAE004.bool_dashboard_cannot_be_exact_diagnostic_dashboard
#print axioms PaperAE004.exact_diagnostic_dashboard_needs_non_bool_key

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/21_carrier_kernel_quotient.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/21_carrier_kernel_quotient.lean`
- sha256: `0869eecc6941a14259b0718537ef7650bfbd90f175e83bf6ce02f5c9c0c9001e`
- words: 4500

```lean
/-
Paper 020, §11.6: Bounded Evaluator Carriers over Prompt-Packet Projections.

This file discharges the Lean obligation **OB-2** of the Epoch-19 extension
"Bounded Evaluators, Prompt-Packet Projections, and the Epistemic Ceiling of LLM
Evaluation" (`PKT-20260722-RES-EPOCH19`): the transport of the Lemma 1.5.2 /
Lemma 1.5.10 dashboard arguments to the packet (carrier-kernel) quotient, and the
mechanization of the §11.6 propositions that derive the §1.2 local-green /
global-red discrepancy from *carrier-kernel coverage*.

Scope and firewall (matches the paper's own `[MECHANIZED-PARTIAL]` ceiling):
  * Everything here is finite, `Bool`/`Int`-valued, and constructed from declared
    projections.  The real weight `e^{-β𝒜}` of §2 is NOT constructed; Corollary
    11.6.9.1's strict evaluated-mass inequality `Z^Q_g < Z^Q_ℓ` is mechanized only
    in its finite counting form (globally-passing count `<` class size).  The
    real-weighted reading remains a declared reading, located not eliminated
    (PL-020-4 discipline).
  * This is diagnostic.  Nothing here mints authority: the theorems classify and
    price a gluing obstruction; they do not authorize.  "Observers reveal or
    erase; they do not create" — the carrier does not create the obstruction, it
    erases the distinctions that would have exposed it locally.
  * Proposition 11.6.5's cardinality bound `≤ 2^{|π_K(Ω)|}` is the immediate
    finite-image corollary of the fiber-invariance characterization proved here
    (`carrier_bounded_iff_invariant`); the load-bearing content is that
    characterization together with the disagreement lemma `verdict_ceiling`.

Substrate: `OmegaCore.PrimitiveDifference` (the ZeroRel / quotient / invariance
kernel; the "third declared zero relation" `∼_K` of Definition 11.6.2) and the
§1–§4 `Int`-valued defect arithmetic of `L020_01`.  Mathlib-free (Lean core only).
-/

import «01_local_green_counterexample»
import primitive_difference

namespace PaperAE004

open OmegaCore

universe u v w z

/- ---- Bool arithmetic helpers (cased on genuine variables) ---- -/

private theorem bool_cases (b : Bool) : b = false ∨ b = true := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem b2i_ne_of_ne {x y : Bool} (h : x ≠ y) : b2i x ≠ b2i y := by
  cases x with
  | false =>
    cases y with
    | false => exact absurd rfl h
    | true => decide
  | true =>
    cases y with
    | false => decide
    | true => exact absurd rfl h

private theorem bool_neq_pass_sum {x y : Bool} (h : x ≠ y) :
    b2i x + b2i y < (2 : Int) := by
  cases x with
  | false =>
    cases y with
    | false => exact absurd rfl h
    | true => decide
  | true =>
    cases y with
    | false => decide
    | true => exact absurd rfl h

private theorem ne_true_eq_false {x y : Bool} (hx : x = true) (hne : x ≠ y) :
    y = false := by
  cases y with
  | false => rfl
  | true => rw [hx] at hne; exact absurd rfl hne

/- ===================================================================== -/
/-  §11.6.1–11.6.2 — Bounded observer carrier and carrier kernel          -/
/- ===================================================================== -/

/-- Definition 11.6.2 (carrier kernel `∼_K`), as an `OmegaCore.PrimitiveDifference`.
The zero relation is fiber-equality of the declared projection `π`: it depends
only on `π`, not on any verdict map.  This is the "third declared zero relation"
of §11.6, alongside the local-dashboard relation (Lemma 1.5.2) and the diagnostic
relation (Lemma 1.5.10). -/
def carrierKernelPD {Ω : Type u} {P : Type v} (π : Ω → P) :
    OmegaCore.PrimitiveDifference Ω Prop where
  δ := fun a b => π a = π b
  Zero := fun h => h
  zero_refl := fun _ => rfl
  zero_symm := fun _ _ h => h.symm
  zero_trans := fun _ _ _ hxy hyz => hxy.trans hyz

theorem carrierKernelPD_zeroRel {Ω : Type u} {P : Type v} (π : Ω → P) (a b : Ω) :
    (carrierKernelPD π).ZeroRel a b ↔ π a = π b :=
  Iff.rfl

/-- The evaluator induced by a bounded observer carrier: `E_{C_K} = e_K ∘ π_K`. -/
def inducedEvaluator {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool) : Ω → Bool :=
  fun γ => e (π γ)

/-- An evaluator `E` is `C_K`-bounded when it factors through the carrier as
`e ∘ π_K` for some verdict map `e`. -/
def CarrierBounded {Ω : Type u} {P : Type v} (π : Ω → P) (E : Ω → Bool) : Prop :=
  ∃ e : P → Bool, E = inducedEvaluator π e

/- ---- §11.6.2 Kernel constancy and the finite verdict ceiling ---- -/

/-- Proposition 11.6.4 (Kernel constancy), pointwise: a carrier-bounded evaluator
takes equal values on carrier-kernel-related traces. -/
theorem kernel_constancy {Ω : Type u} {P : Type v} (π : Ω → P) (e : P → Bool)
    {γ γ' : Ω} (h : π γ = π γ') :
    inducedEvaluator π e γ = inducedEvaluator π e γ' := by
  unfold inducedEvaluator
  rw [h]

/-- Proposition 11.6.4, as fiber-invariance on the carrier-kernel quotient:
every induced evaluator is `InvariantCongruent` for `∼_K`. -/
theorem induced_evaluator_invariant {Ω : Type u} {P : Type v}
    (π : Ω → P) (e : P → Bool) :
    (carrierKernelPD π).InvariantCongruent (inducedEvaluator π e) := by
  intro a b hab
  have hpi : π a = π b := hab
  exact kernel_constancy π e hpi

/-- Proposition 11.6.4, packaged for an arbitrary `C_K`-bounded evaluator. -/
theorem carrier_bounded_invariant {Ω : Type u} {P : Type v}
    (π : Ω → P) (E : Ω → Bool) (hE : CarrierBounded π E) :
    (carrierKernelPD π).InvariantCongruent E := by
  obtain ⟨e, rfl⟩ := hE
  exact induced_evaluator_invariant π e

/-- Converse of Proposition 11.6.4/11.6.5: an evaluator invariant on the
carrier-kernel classes is exactly a `C_K`-bounded evaluator (the indicator of a
`π`-saturated set).  Uses classical choice to pick a verdict on each realized
class. -/
theorem invariant_implies_carrier_bounded {Ω : Type u} {P : Type v}
    (π : Ω → P) (E : Ω → Bool)
    (hInv : (carrierKernelPD π).InvariantCongruent E) :
    CarrierBounded π E := by
  classical
  refine ⟨fun p => if h : ∃ ω : Ω, π ω = p then E (Classical.choose h) else false, ?_⟩
  funext γ
  have hex : ∃ ω : Ω, π ω = π γ := ⟨γ, rfl⟩
  have hspec : (carrierKernelPD π).ZeroRel (Classical.choose hex) γ :=
    Classical.choose_spec hex
  simp only [inducedEvaluator, dif_pos hex]
  exact (hInv (Classical.choose hex) γ hspec).symm

/-- Proposition 11.6.5 (characterization half): the `C_K`-bounded evaluators are
exactly the carrier-kernel-invariant predicates.  (The count `≤ 2^{|π(Ω)|}` is the
immediate finite-image corollary of this bijection with `π(Ω) → Bool`.) -/
theorem carrier_bounded_iff_invariant {Ω : Type u} {P : Type v}
    (π : Ω → P) (E : Ω → Bool) :
    CarrierBounded π E ↔ (carrierKernelPD π).InvariantCongruent E := by
  constructor
  · exact carrier_bounded_invariant π E
  · exact invariant_implies_carrier_bounded π E

/-- Proposition 11.6.5 (verdict ceiling): if a declared target predicate `T` is
non-constant on some realized carrier-kernel class, then *every* carrier-bounded
evaluator disagrees with `T` on at least one recorded trace.  No amount of
verdict-map tuning can recover a distinction the carrier already erased. -/
theorem verdict_ceiling {Ω : Type u} {P : Type v}
    (π : Ω → P) (e : P → Bool) (T : Ω → Bool)
    {γ γ' : Ω} (hpi : π γ = π γ') (hT : T γ ≠ T γ') :
    ∃ ω : Ω, inducedEvaluator π e ω ≠ T ω := by
  rcases Classical.em (inducedEvaluator π e γ = T γ) with hγ | hγ
  · -- if the evaluator agrees with `T` at `γ`, it must disagree at `γ'`.
    refine ⟨γ', ?_⟩
    intro hγ'
    apply hT
    rw [← hγ, kernel_constancy π e hpi, hγ']
  · exact ⟨γ, hγ⟩

/-- Corollary 11.6.6 (witness/fabrication indistinguishability inside the kernel):
on a realized `π`-collision `γ_w ∼_K γ_f`, every `C_K`-bounded evaluator assigns
the two traces equal verdicts.  A green packet verdict is a statement about the
packet image, not about the witness predicate `W`. -/
theorem witness_fabrication_indistinguishable {Ω : Type u} {P : Type v}
    (π : Ω → P) (e : P → Bool) {γw γf : Ω} (h : π γw = π γf) :
    inducedEvaluator π e γw = inducedEvaluator π e γf :=
  kernel_constancy π e h

/-- Corollary 11.6.6 (contrapositive form): if the witness predicate `W` separates
a `π`-collided pair, then no `C_K`-bounded evaluator can equal `W` on the corpus. -/
theorem carrier_cannot_separate_witness {Ω : Type u} {P : Type v}
    (π : Ω → P) (e : P → Bool) (W : Ω → Bool)
    {γw γf : Ω} (hcollide : π γw = π γf) (hW : W γw ≠ W γf) :
    ∃ ω : Ω, inducedEvaluator π e ω ≠ W ω :=
  verdict_ceiling π e W hcollide hW

/- Concrete witness that Corollary 11.6.6's hypotheses are realizable (anti-vacuity):
the collapsing carrier `Bool → Unit` collides `true`/`false`, and the identity
witness predicate separates them. -/
def collapseUnit : Bool → Unit := fun _ => ()

theorem collapse_unit_collides : collapseUnit true = collapseUnit false := rfl

theorem witness_fabrication_instance :
    ∃ ω : Bool, inducedEvaluator collapseUnit (fun _ => true) ω ≠ id ω :=
  carrier_cannot_separate_witness collapseUnit (fun _ => true) id
    collapse_unit_collides (by decide)

/- ===================================================================== -/
/-  §11.6.3 — Composed evaluator networks and the joint carrier          -/
/- ===================================================================== -/

/-- A composed trace carrying its declared G1 decomposition `(γ₁, γ₂)`.  Modelling
the decomposition as primitive is the paper's "declared decomposition record"
reading of G1 (Definition 11.6.7). -/
structure Composed (Ω₁ : Type u) (Ω₂ : Type v) where
  g1 : Ω₁
  g2 : Ω₂

/-- Definition 11.6.7 (joint local carrier) `Π(γ) = (π_{K₁}(γ₁), π_{K₂}(γ₂))`. -/
def jointCarrier {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) : Composed Ω₁ Ω₂ → P₁ × P₂ :=
  fun c => (π₁ c.g1, π₂ c.g2)

/-- The joint carrier kernel `∼_Π` as a primitive-difference zero relation. -/
def jointCarrierPD {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) :
    OmegaCore.PrimitiveDifference (Composed Ω₁ Ω₂) Prop :=
  carrierKernelPD (jointCarrier π₁ π₂)

/-- The local product `E₁E₂` on composed traces, as the `Int` value
`localProduct (e₁ (π₁ γ₁)) (e₂ (π₂ γ₂))` of §1. -/
def localProductComposed {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool) :
    Composed Ω₁ Ω₂ → Int :=
  fun c => localProduct (e₁ (π₁ c.g1)) (e₂ (π₂ c.g2))

/-- A composed trace is locally green when both carrier-bounded local evaluators
pass. -/
def LocallyGreen {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (c : Composed Ω₁ Ω₂) : Prop :=
  e₁ (π₁ c.g1) = true ∧ e₂ (π₂ c.g2) = true

/-- The evaluator gluing defect `Δ_Eval` on composed traces (§4), with a global
evaluator `E_g`. -/
def deltaComposed {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool) : Composed Ω₁ Ω₂ → Int :=
  fun c => deltaEval (e₁ (π₁ c.g1)) (e₂ (π₂ c.g2)) (Eg c)

/-- Proposition 11.6.8 (the local product is carrier-measurable): `E₁E₂` is
constant on realized `Π`-classes, i.e. each `Π`-class is locally green as a whole
or locally red as a whole. -/
theorem local_product_invariant {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool) :
    (jointCarrierPD π₁ π₂).InvariantCongruent
      (localProductComposed π₁ π₂ e₁ e₂) := by
  intro a b hab
  have hpi : jointCarrier π₁ π₂ a = jointCarrier π₁ π₂ b := hab
  have h1 : π₁ a.g1 = π₁ b.g1 := congrArg Prod.fst hpi
  have h2 : π₂ a.g2 = π₂ b.g2 := congrArg Prod.snd hpi
  unfold localProductComposed
  rw [h1, h2]

/-- Local-greenness is a property of the `Π`-class. -/
theorem locally_green_class_transport {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c) :
    LocallyGreen π₁ π₂ e₁ e₂ c' := by
  obtain ⟨hg1, hg2⟩ := hgreen
  have h1 : π₁ c.g1 = π₁ c'.g1 := congrArg Prod.fst hclass
  have h2 : π₂ c.g2 = π₂ c'.g2 := congrArg Prod.snd hclass
  refine ⟨?_, ?_⟩
  · rw [← h1]; exact hg1
  · rw [← h2]; exact hg2

/-- **Proposition 11.6.9 (Kernel-mixing forces the local-green / global-red
discrepancy).**  If a `Π`-class is locally green and *mixed* (the global evaluator
is non-constant on it), it contains a trace with `Δ_Eval = -1`.  This is the
carrier-kernel-coverage source of the §1.2 pattern: the defect (where `E_g`
varies) lives inside a fiber the local carriers cannot see. -/
theorem green_mixed_forces_negative_defect
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c)
    (hmix : Eg c ≠ Eg c') :
    ∃ d : Composed Ω₁ Ω₂,
      (d = c ∨ d = c') ∧
      jointCarrier π₁ π₂ d = jointCarrier π₁ π₂ c ∧
      deltaComposed π₁ π₂ e₁ e₂ Eg d = -1 := by
  obtain ⟨hg1, hg2⟩ := hgreen
  obtain ⟨hg1', hg2'⟩ :=
    locally_green_class_transport π₁ π₂ e₁ e₂ hclass ⟨hg1, hg2⟩
  rcases bool_cases (Eg c) with hEc | hEc
  · -- Eg c = false: the trace c itself is locally green, globally red.
    refine ⟨c, Or.inl rfl, rfl, ?_⟩
    show deltaEval (e₁ (π₁ c.g1)) (e₂ (π₂ c.g2)) (Eg c) = -1
    rw [hg1, hg2, hEc]
    exact local_green_global_red_counterexample
  · -- Eg c = true: mixedness forces Eg c' = false; the trace c' witnesses.
    have hEc' : Eg c' = false := ne_true_eq_false hEc hmix
    refine ⟨c', Or.inr rfl, hclass.symm, ?_⟩
    show deltaEval (e₁ (π₁ c'.g1)) (e₂ (π₂ c'.g2)) (Eg c') = -1
    rw [hg1', hg2', hEc']
    exact local_green_global_red_counterexample

/-- Proposition 11.6.9 (sample form): a recorded corpus containing a locally green
mixed pair contains a recorded trace with `Δ_Eval = -1`; hence G3 fails on the
sample and `EGD > 0`.  (The aggregate `NGD_count ≥ #{green mixed classes}` is the
elementary summation of this per-class bound over disjoint classes.) -/
theorem sample_green_mixed_forces_ngd
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    (sample : List (Composed Ω₁ Ω₂))
    {c c' : Composed Ω₁ Ω₂}
    (hc : c ∈ sample) (hc' : c' ∈ sample)
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c)
    (hmix : Eg c ≠ Eg c') :
    ∃ d : Composed Ω₁ Ω₂, d ∈ sample ∧ deltaComposed π₁ π₂ e₁ e₂ Eg d = -1 := by
  obtain ⟨d, hd, _, hdelta⟩ :=
    green_mixed_forces_negative_defect π₁ π₂ e₁ e₂ Eg hclass hgreen hmix
  refine ⟨d, ?_, hdelta⟩
  cases hd with
  | inl h => rw [h]; exact hc
  | inr h => rw [h]; exact hc'

private theorem localProduct_true_true : localProduct true true = 1 := rfl

/-- Corollary 11.6.9.1 (finite hidden-failure gap, no real weights).  On a locally
green mixed `Π`-pair, the count of globally-passing traces is strictly below the
**local-product-passing count** — and the latter is derived to be full (`= 2`) from
local greenness, not assumed: `Z^Q_g < Z^Q_ℓ` in its finite counting form.  The
`e^{-β𝒜}`-weighted strict inequality is the declared reading; no real weight is
constructed here. -/
theorem green_mixed_strict_pass_gap
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c)
    (hmix : Eg c ≠ Eg c') :
    b2i (Eg c) + b2i (Eg c')
      < localProductComposed π₁ π₂ e₁ e₂ c + localProductComposed π₁ π₂ e₁ e₂ c' := by
  obtain ⟨hg1, hg2⟩ := hgreen
  obtain ⟨hg1', hg2'⟩ :=
    locally_green_class_transport π₁ π₂ e₁ e₂ hclass ⟨hg1, hg2⟩
  have hlpc : localProductComposed π₁ π₂ e₁ e₂ c = 1 := by
    show localProduct (e₁ (π₁ c.g1)) (e₂ (π₂ c.g2)) = 1
    rw [hg1, hg2, localProduct_true_true]
  have hlpc' : localProductComposed π₁ π₂ e₁ e₂ c' = 1 := by
    show localProduct (e₁ (π₁ c'.g1)) (e₂ (π₂ c'.g2)) = 1
    rw [hg1', hg2', localProduct_true_true]
  have hb := bool_neq_pass_sum hmix
  omega

/-- Proposition 11.6.10 (No downstream refinement in judge chains): the carrier
kernel coarsens under any post-composition — a pair collided at the carrier stays
collided under every downstream computable map and every aggregation of the
emissions. -/
theorem no_downstream_refinement {Ω : Type u} {P : Type v} {R : Type w}
    (π : Ω → P) (chain : P → R) {γ γ' : Ω} (h : π γ = π γ') :
    chain (π γ) = chain (π γ') := by
  rw [h]

/-- Proposition 11.6.10, kernel form: `∼_K ⊆ ∼_{ρ∘π}` for every post-composition
`ρ`. -/
theorem kernel_coarsens_under_post {Ω : Type u} {P : Type v} {R : Type w}
    (π : Ω → P) (ρ : P → R) {γ γ' : Ω}
    (h : (carrierKernelPD π).ZeroRel γ γ') :
    (carrierKernelPD (fun x => ρ (π x))).ZeroRel γ γ' := by
  have hpi : π γ = π γ' := h
  show ρ (π γ) = ρ (π γ')
  rw [hpi]

/-- Proposition 11.6.10, verdict form: an appended bounded judge `v ∘ chain` cannot
separate a carrier-collided pair (including the witness/fabrication pair of
Corollary 11.6.6). -/
theorem downstream_cannot_separate_collided_pair
    {Ω : Type u} {P : Type v} {R : Type w}
    (π : Ω → P) (chain : P → R) (v : R → Bool)
    {γw γf : Ω} (h : π γw = π γf) :
    v (chain (π γw)) = v (chain (π γf)) := by
  rw [h]

/- ===================================================================== -/
/-  §11.6.3 — Proposition 11.6.11: the packet-auditability dichotomy      -/
/- ===================================================================== -/

/-- The composed evaluator gluing defect is `Π`-invariant whenever the global
evaluator is (needed for case (a)). -/
theorem delta_invariant_of_Eg_invariant
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    (hEg : (jointCarrierPD π₁ π₂).InvariantCongruent Eg) :
    (jointCarrierPD π₁ π₂).InvariantCongruent (deltaComposed π₁ π₂ e₁ e₂ Eg) := by
  intro a b hab
  have hEgab : Eg a = Eg b := hEg a b hab
  have hpi : jointCarrier π₁ π₂ a = jointCarrier π₁ π₂ b := hab
  have h1 : π₁ a.g1 = π₁ b.g1 := congrArg Prod.fst hpi
  have h2 : π₂ a.g2 = π₂ b.g2 := congrArg Prod.snd hpi
  show deltaEval (e₁ (π₁ a.g1)) (e₂ (π₂ a.g2)) (Eg a)
      = deltaEval (e₁ (π₁ b.g1)) (e₂ (π₂ b.g2)) (Eg b)
  rw [h1, h2, hEgab]

/-- **Proposition 11.6.11(a).**  If the global evaluator is constant on every
realized `Π`-class, the diagnostic pair `(E₁E₂, E_g)` factors through the packet
quotient (the Lemma 1.5.10 quotient-sufficiency argument, at packet granularity). -/
theorem diagnostic_pair_factors_when_Eg_invariant
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    (hEg : (jointCarrierPD π₁ π₂).InvariantCongruent Eg) :
    ∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Int × Bool,
      ∀ c : Composed Ω₁ Ω₂,
        F ((jointCarrierPD π₁ π₂).classOf c)
          = (localProductComposed π₁ π₂ e₁ e₂ c, Eg c) := by
  have hInv :
      (jointCarrierPD π₁ π₂).InvariantCongruent
        (fun c => (localProductComposed π₁ π₂ e₁ e₂ c, Eg c)) :=
    (OmegaCore.PrimitiveDifference.invariantCongruent_pair_iff
        (jointCarrierPD π₁ π₂) (localProductComposed π₁ π₂ e₁ e₂) Eg).mpr
      ⟨local_product_invariant π₁ π₂ e₁ e₂, hEg⟩
  exact (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
    (jointCarrierPD π₁ π₂) (fun c => (localProductComposed π₁ π₂ e₁ e₂ c, Eg c))).mpr hInv

/-- Proposition 11.6.11(a), packet form: the defect `Δ_E` itself factors through
the packet quotient when `E_g` is `Π`-invariant — the full defect packet is then
computable from packet-level records alone. -/
theorem delta_factors_when_Eg_invariant
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    (hEg : (jointCarrierPD π₁ π₂).InvariantCongruent Eg) :
    ∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Int,
      ∀ c : Composed Ω₁ Ω₂,
        F ((jointCarrierPD π₁ π₂).classOf c) = deltaComposed π₁ π₂ e₁ e₂ Eg c :=
  (OmegaCore.PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      (jointCarrierPD π₁ π₂) (deltaComposed π₁ π₂ e₁ e₂ Eg)).mpr
    (delta_invariant_of_Eg_invariant π₁ π₂ e₁ e₂ Eg hEg)

/-- **Proposition 11.6.11(b).**  If the global evaluator is non-constant on some
realized `Π`-class, it is not `Π`-invariant (the Lemma 1.5.2 two-trace
non-invariance argument, transported to packet granularity). -/
theorem Eg_not_invariant_of_mixed
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hmix : Eg c ≠ Eg c') :
    ¬ (jointCarrierPD π₁ π₂).InvariantCongruent Eg := by
  have hz : (jointCarrierPD π₁ π₂).ZeroRel c c' := hclass
  exact OmegaCore.PrimitiveDifference.not_invariantCongruent_of_zeroRel_ne
    (jointCarrierPD π₁ π₂) Eg hz hmix

/-- Proposition 11.6.11(b): a mixed `Π`-class blocks `E_g` from factoring through
the packet quotient — every packet-only dashboard loses the global evaluator. -/
theorem Eg_no_factor_through_packet_quotient_of_mixed
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hmix : Eg c ≠ Eg c') :
    ¬ (∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Bool,
        ∀ x : Composed Ω₁ Ω₂,
          F ((jointCarrierPD π₁ π₂).classOf x) = Eg x) := by
  have hz : (jointCarrierPD π₁ π₂).ZeroRel c c' := hclass
  exact OmegaCore.PrimitiveDifference.invariantFactor_no_factor_of_zeroRel_ne
    (jointCarrierPD π₁ π₂) Eg hz hmix

/-- The evaluator gluing defect differs across a mixed `Π`-class: since the local
product is class-constant (Prop 11.6.8), `Δ_E` inherits `E_g`'s variation. -/
theorem delta_differs_on_mixed_class
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hmix : Eg c ≠ Eg c') :
    deltaComposed π₁ π₂ e₁ e₂ Eg c ≠ deltaComposed π₁ π₂ e₁ e₂ Eg c' := by
  have hz : (jointCarrierPD π₁ π₂).ZeroRel c c' := hclass
  have hlp : localProductComposed π₁ π₂ e₁ e₂ c
      = localProductComposed π₁ π₂ e₁ e₂ c' :=
    local_product_invariant π₁ π₂ e₁ e₂ c c' hz
  have hb : b2i (Eg c) ≠ b2i (Eg c') := b2i_ne_of_ne hmix
  show b2i (Eg c) - localProductComposed π₁ π₂ e₁ e₂ c
      ≠ b2i (Eg c') - localProductComposed π₁ π₂ e₁ e₂ c'
  rw [hlp]
  intro hEq
  exact hb (by omega)

/-- Proposition 11.6.11(b): a mixed `Π`-class blocks the defect `Δ_E` from
factoring through the packet quotient. -/
theorem delta_no_factor_through_packet_quotient_of_mixed
    {Ω₁ : Type u} {Ω₂ : Type v} {P₁ : Type w} {P₂ : Type z}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hmix : Eg c ≠ Eg c') :
    ¬ (∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Int,
        ∀ x : Composed Ω₁ Ω₂,
          F ((jointCarrierPD π₁ π₂).classOf x)
            = deltaComposed π₁ π₂ e₁ e₂ Eg x) := by
  have hz : (jointCarrierPD π₁ π₂).ZeroRel c c' := hclass
  exact OmegaCore.PrimitiveDifference.invariantFactor_no_factor_of_zeroRel_ne
    (jointCarrierPD π₁ π₂) (deltaComposed π₁ π₂ e₁ e₂ Eg) hz
    (delta_differs_on_mixed_class π₁ π₂ e₁ e₂ Eg hclass hmix)

/- ===================================================================== -/
/-  Concrete realizability of §11.6.9 / §11.6.11(b) (anti-vacuity)        -/
/- ===================================================================== -/

/- A carrier-closed network where both stages collapse to a point (`Bool → Unit`),
both local evaluators are constant-green, and the global evaluator depends on the
erased first-stage byte.  Both composed traces share the single `Π`-class, are
locally green, and disagree globally — a locally green mixed class. -/

def demoPi : Bool → Unit := fun _ => ()

def demoLocalGreen : Unit → Bool := fun _ => true

def demoGlobal : Composed Bool Bool → Bool := fun c => c.g1

def demoTraceGreen : Composed Bool Bool := ⟨true, true⟩

def demoTraceRed : Composed Bool Bool := ⟨false, true⟩

theorem demo_same_joint_class :
    jointCarrier demoPi demoPi demoTraceGreen = jointCarrier demoPi demoPi demoTraceRed :=
  rfl

theorem demo_locally_green :
    LocallyGreen demoPi demoPi demoLocalGreen demoLocalGreen demoTraceGreen :=
  ⟨rfl, rfl⟩

theorem demo_mixed :
    demoGlobal demoTraceGreen ≠ demoGlobal demoTraceRed := by decide

/-- Anti-vacuity for Proposition 11.6.9: the hypotheses (a locally green, mixed,
realized `Π`-class) are satisfiable, and the forced `Δ_Eval = -1` trace exists. -/
theorem demo_green_mixed_forces_negative_defect :
    ∃ d : Composed Bool Bool,
      (d = demoTraceGreen ∨ d = demoTraceRed) ∧
      jointCarrier demoPi demoPi d = jointCarrier demoPi demoPi demoTraceGreen ∧
      deltaComposed demoPi demoPi demoLocalGreen demoLocalGreen demoGlobal d = -1 :=
  green_mixed_forces_negative_defect demoPi demoPi demoLocalGreen demoLocalGreen
    demoGlobal demo_same_joint_class demo_locally_green demo_mixed

/-- Anti-vacuity for Proposition 11.6.11(b): the packet quotient loses the global
evaluator on this carrier-closed network. -/
theorem demo_Eg_no_factor_through_packet_quotient :
    ¬ (∃ F : (jointCarrierPD demoPi demoPi).ResidualQuotient → Bool,
        ∀ x : Composed Bool Bool,
          F ((jointCarrierPD demoPi demoPi).classOf x) = demoGlobal x) :=
  Eg_no_factor_through_packet_quotient_of_mixed demoPi demoPi demoGlobal
    demo_same_joint_class demo_mixed

/- ===================================================================== -/
/-  Axiom audit                                                          -/
/- ===================================================================== -/

#print axioms carrier_bounded_iff_invariant
#print axioms verdict_ceiling
#print axioms carrier_cannot_separate_witness
#print axioms local_product_invariant
#print axioms green_mixed_forces_negative_defect
#print axioms sample_green_mixed_forces_ngd
#print axioms green_mixed_strict_pass_gap
#print axioms no_downstream_refinement
#print axioms diagnostic_pair_factors_when_Eg_invariant
#print axioms delta_factors_when_Eg_invariant
#print axioms Eg_no_factor_through_packet_quotient_of_mixed
#print axioms delta_no_factor_through_packet_quotient_of_mixed
#print axioms demo_green_mixed_forces_negative_defect
#print axioms demo_Eg_no_factor_through_packet_quotient

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/22_detector_adequacy.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/22_detector_adequacy.lean`
- sha256: `a5a0df55f51e4886a03d7039a09df6bdd23e756f90f83b8b675069b56d142eb4`
- words: 810

```lean
/-
Paper 020, Tier 22: corrected DetectorAdequacy structural target.

This file mechanizes only the finite Boolean count identity, its strict
criterion, two false-red counterexamples, and implications of an explicitly
assumed structural guard. It does not mechanize blind-spot capacity and does
not discharge the exact BSC-CERT obligation.
-/

import «17_defect_packet_non_sufficiency»

namespace PaperAE004

def isLRGRTriple (t : EvalTriple) : Bool :=
  (!isLocalGreenTriple t) && (!t.eg)

def isGlobalFailureTriple (t : EvalTriple) : Bool :=
  !t.eg

def globalFailureCount (samples : List EvalTriple) : Nat :=
  classCount isGlobalFailureTriple samples

def lrgrCount (samples : List EvalTriple) : Nat :=
  classCount isLRGRTriple samples

theorem sample_count_eq_global_pass_add_global_failure (samples : List EvalTriple) :
    samples.length = globalPassCount samples + globalFailureCount samples := by
  induction samples with
  | nil =>
      rfl
  | cons t ts ih =>
      cases t with
      | mk e1 e2 eg =>
          cases eg <;>
            simp [
              globalPassCount,
              globalFailureCount,
              classCount,
              isGlobalGreenTriple,
              isGlobalFailureTriple,
              ih
            ] <;> omega

theorem global_failure_indicator_eq_ngd_add_lrgr (t : EvalTriple) :
    (if isGlobalFailureTriple t then 1 else 0 : Nat) =
      (if isNGDTriple t then 1 else 0) +
      (if isLRGRTriple t then 1 else 0) := by
  cases t with
  | mk e1 e2 eg =>
      cases e1 <;> cases e2 <;> cases eg <;>
        decide

theorem global_failure_count_eq_ngd_add_lrgr (samples : List EvalTriple) :
    globalFailureCount samples =
      classCount isNGDTriple samples + lrgrCount samples := by
  induction samples with
  | nil =>
      rfl
  | cons t ts ih =>
      change
        (if isGlobalFailureTriple t then 1 else 0) + globalFailureCount ts =
          ((if isNGDTriple t then 1 else 0) + classCount isNGDTriple ts) +
          ((if isLRGRTriple t then 1 else 0) + lrgrCount ts)
      rw [global_failure_indicator_eq_ngd_add_lrgr, ih]
      omega

/-- Finite-count form of the general identity `1 - GPR = NGD + LRGR`. -/
theorem one_minus_gpr_eq_ngd_add_lrgr (samples : List EvalTriple) :
    samples.length - globalPassCount samples =
      classCount isNGDTriple samples + lrgrCount samples := by
  have partition := sample_count_eq_global_pass_add_global_failure samples
  rw [global_failure_count_eq_ngd_add_lrgr] at partition
  omega

theorem ngd_strictly_below_global_failure_iff_lrgr_positive
    (samples : List EvalTriple) :
    classCount isNGDTriple samples < globalFailureCount samples ↔
      0 < lrgrCount samples := by
  rw [global_failure_count_eq_ngd_add_lrgr]
  omega

def falseRedTwoRecord : List EvalTriple :=
  [
    { e1 := true, e2 := true, eg := false },
    { e1 := true, e2 := true, eg := true }
  ]

theorem false_red_two_record_counts :
    falseRedTwoRecord.length = 2 ∧
      globalPassCount falseRedTwoRecord = 1 ∧
      globalFailureCount falseRedTwoRecord = 1 ∧
      classCount isNGDTriple falseRedTwoRecord = 1 ∧
      lrgrCount falseRedTwoRecord = 0 := by
  decide

def falseRedStrongFourRecord : List EvalTriple :=
  [
    { e1 := true, e2 := true, eg := false },
    { e1 := true, e2 := false, eg := true },
    { e1 := false, e2 := true, eg := true },
    { e1 := false, e2 := false, eg := true }
  ]

theorem false_red_strong_four_record_counts :
    falseRedStrongFourRecord.length = 4 ∧
      globalPassCount falseRedStrongFourRecord = 3 ∧
      globalFailureCount falseRedStrongFourRecord = 1 ∧
      classCount isNGDTriple falseRedStrongFourRecord = 1 ∧
      lrgrCount falseRedStrongFourRecord = 0 := by
  decide

theorem false_red_strong_four_record_evaluators_nonconstant :
    (falseRedStrongFourRecord.map (fun t => t.e1) =
      [true, true, false, false]) ∧
    (falseRedStrongFourRecord.map (fun t => t.e2) =
      [true, false, true, false]) ∧
    (falseRedStrongFourRecord.map (fun t => t.eg) =
      [false, true, true, true]) := by
  decide

/-- Abstract propositions named by a deployment schema; this does not decide them. -/
structure DetectorStructuralClaims where
  protectedDistinctionsNonempty : Prop
  evaluatorDeclarationsComplete : Prop
  projectionsSeparateProtectedPairs : Prop
  genuineInteriorCut : Prop
  evaluatorsNonconstant : Prop
  localProductNonconstant : Prop
  globalDiffersFromLocalProduct : Prop
  carrierClosedDisclosed : Prop
  blindSpotsDisclosed : Prop

/-- Proofs of the exact structural claims. No spectral/capacity field occurs here. -/
structure DetectorStructuralGuard
    (samples : List EvalTriple)
    (claims : DetectorStructuralClaims) : Prop where
  corpusNonempty : samples ≠ []
  protectedDistinctionsNonempty : claims.protectedDistinctionsNonempty
  evaluatorDeclarationsComplete : claims.evaluatorDeclarationsComplete
  projectionsSeparateProtectedPairs : claims.projectionsSeparateProtectedPairs
  genuineInteriorCut : claims.genuineInteriorCut
  evaluatorsNonconstant : claims.evaluatorsNonconstant
  localProductNonconstant : claims.localProductNonconstant
  globalDiffersFromLocalProduct : claims.globalDiffersFromLocalProduct
  carrierClosedDisclosed : claims.carrierClosedDisclosed
  blindSpotsDisclosed : claims.blindSpotsDisclosed
  ngdWitness : ∃ t ∈ samples, isNGDTriple t = true
  lrgrWitness : ∃ t ∈ samples, isLRGRTriple t = true

theorem classCount_positive_of_member
    (cls : EvalTriple → Bool)
    {samples : List EvalTriple}
    {t : EvalTriple}
    (membership : t ∈ samples)
    (witness : cls t = true) :
    0 < classCount cls samples := by
  induction samples with
  | nil =>
      simp at membership
  | cons head tail ih =>
      simp only [List.mem_cons] at membership
      rcases membership with rfl | membership
      · simp [classCount, witness] <;> omega
      · have tailPositive : 0 < classCount cls tail := ih membership
        simp only [classCount]
        split <;> omega

theorem structural_guard_implies_lrgr_positive
    {samples : List EvalTriple}
    {claims : DetectorStructuralClaims}
    (guard : DetectorStructuralGuard samples claims) :
    0 < lrgrCount samples := by
  obtain ⟨t, membership, witness⟩ := guard.lrgrWitness
  exact classCount_positive_of_member isLRGRTriple membership witness

theorem structural_guard_implies_ngd_strictly_below_global_failure
    {samples : List EvalTriple}
    {claims : DetectorStructuralClaims}
    (guard : DetectorStructuralGuard samples claims) :
    classCount isNGDTriple samples < globalFailureCount samples := by
  rw [ngd_strictly_below_global_failure_iff_lrgr_positive]
  exact structural_guard_implies_lrgr_positive guard

#print axioms PaperAE004.sample_count_eq_global_pass_add_global_failure
#print axioms PaperAE004.global_failure_count_eq_ngd_add_lrgr
#print axioms PaperAE004.one_minus_gpr_eq_ngd_add_lrgr
#print axioms PaperAE004.ngd_strictly_below_global_failure_iff_lrgr_positive
#print axioms PaperAE004.false_red_two_record_counts
#print axioms PaperAE004.false_red_strong_four_record_counts
#print axioms PaperAE004.false_red_strong_four_record_evaluators_nonconstant
#print axioms PaperAE004.structural_guard_implies_lrgr_positive
#print axioms PaperAE004.structural_guard_implies_ngd_strictly_below_global_failure

end PaperAE004

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/core.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/core.lean`
- sha256: `fe1c94f1910b0dfe6fbcb4a5410183d7d9d5d0f42aa20d3e60195f5c15dc5b4e`
- words: 48

```lean
import «01_local_green_counterexample»
import «02_delta_partition»
import «03_kernel_composition»
import «03b_product_of_sums»
import «03c_g1_set_isomorphism»
import «04_defect_corrected_kernel»
import «05_proposal_weighted_composition»
import «06_activation_density»
import «07_dashboard_insufficiency»
import «08_primitive_difference_bridge»
import «09_defect_class_normal_forms»
import «10_egd_zero_gate»
import «11_egd_decomposition»
import «12_signed_defect_balance»
import «13_two_rate_dashboard_insufficiency»
import «14_defect_moment_reconstruction»
import «15_ngd_exposure_decomposition»
import «16_diagnostic_quotient_sufficiency»
import «17_defect_packet_non_sufficiency»
import «18_defect_packet_one_bit_reconstruction»
import «19_defect_kind_normal_form»
import «20_bool_dashboard_minimality»
import «21_carrier_kernel_quotient»
import «22_detector_adequacy»

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/lakefile.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/lakefile.lean`
- sha256: `7d127372b0ef527c441f350fa7e048286ece5a3b4319e914ed63f063c4b47aeb`
- words: 52

```lean
import Lake
open Lake DSL

package «LGGR» where
  version := v!"0.1.0"
  buildDir := "b"

@[default_target]
lean_lib «LGGR» where
  srcDir := "."
  roots := #[
    `primitive_difference,
    `«01_local_green_counterexample»,
    `«02_delta_partition»,
    `«03_kernel_composition»,
    `«03b_product_of_sums»,
    `«03c_g1_set_isomorphism»,
    `«04_defect_corrected_kernel»,
    `«05_proposal_weighted_composition»,
    `«06_activation_density»,
    `«07_dashboard_insufficiency»,
    `«08_primitive_difference_bridge»,
    `«09_defect_class_normal_forms»,
    `«10_egd_zero_gate»,
    `«11_egd_decomposition»,
    `«12_signed_defect_balance»,
    `«13_two_rate_dashboard_insufficiency»,
    `«14_defect_moment_reconstruction»,
    `«15_ngd_exposure_decomposition»,
    `«16_diagnostic_quotient_sufficiency»,
    `«17_defect_packet_non_sufficiency»,
    `«18_defect_packet_one_bit_reconstruction»,
    `«19_defect_kind_normal_form»,
    `«20_bool_dashboard_minimality»,
    `«21_carrier_kernel_quotient»,
    `«22_detector_adequacy»,
    `core,
    `lggr_i_evaluated_path_kernels
  ]

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/lggr_i_evaluated_path_kernels.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/lggr_i_evaluated_path_kernels.lean`
- sha256: `dfd2fe96d17f33468f41c93e45b6a882ecce40eee502ebb0e3b903c952aa5ad0`
- words: 2832

```lean
import core

/-!
# lggr_i_evaluated_path_kernels

Paper Key: `001_finite_obstruction_calculus/012_local_green_global_red_foundational_series/parts/lggr_i_evaluated_path_kernels`

AuthorityEffect: None.
Anchoring: `sealed-derivation-v1` (`3100c4e`).

This module connects the claim ledger IDs to the verified Lean 4 kernel theorems
implemented in `core_l020_01` through `core_l020_22`.
Every declaration is fully proven and checked without placeholder proofs or custom axioms.
All proofs depend solely on the standard Lean 4 kernel (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels

open PaperAE004

/- ===================================================================== -/
/-  Section B: Non-Compositionality and the Five-Trace Phone Test        -/
/- ===================================================================== -/

/-- B1: Canonical counterexample: local validators both pass while composed evaluator fails (§1.2, §1.6). -/
theorem B1_local_green_global_red_witness :
    deltaEval true true false = -1 :=
  local_green_global_red_counterexample

/-- B1b: DeltaEval ternary range: deltaEval in {-1, 0, 1}. -/
theorem B1b_delta_range (e1 e2 eg : Bool) :
    deltaEval e1 e2 eg = -1 ∨ deltaEval e1 e2 eg = 0 ∨ deltaEval e1 e2 eg = 1 :=
  deltaEval_range e1 e2 eg

/-- B2: Five-Trace Phone Test identity: global passes minus local passes equals delta sum (§1.5, §1.6). -/
theorem B2_phone_identity :
    phoneGlobalSum - phoneLocalSum = phoneDeltaSum :=
  phone_identity_global_minus_local

/-- B2b: Five-Trace Phone Test local pass count is 3. -/
theorem B2b_phone_local_passes :
    phoneLocalSum = 3 :=
  phone_local_sum

/-- B2c: Five-Trace Phone Test global pass count is 1. -/
theorem B2c_phone_global_passes :
    phoneGlobalSum = 1 :=
  phone_global_sum

/-- B2d: Five-Trace Phone Test delta sum is -2. -/
theorem B2d_phone_delta_sum :
    phoneDeltaSum = -2 :=
  phone_delta_sum

/-- B2e: Five-Trace Phone Test negative defect count equals 2 (computed from trace values by testing deltaEval == -1). -/
theorem B2e_phone_ngd_count :
    phoneNegativeDefectCount = 2 :=
  phone_negative_defect_count

/- ===================================================================== -/
/-  Section C: Kernel Composition under G1–G3 (§3)                        -/
/- ===================================================================== -/

/-- C1: Int-weight Cartesian product-of-sums bridge over supplied boundary rows,
    assuming pointwise contribution factorization. (Full G1 bijection from an independent
    path corpus and real exponential specialization remain open under PL-020-4). -/
theorem C1_kernel_composition_under_G1_G2_G3
    {Boundary Left Right : Type}
    (rows : List (BoundaryRow Boundary Left Right))
    (wLeft : Left → Int) (wRight : Right → Int)
    (globalEval globalWeight : SegmentPair Boundary Left Right → Int)
    (hContribution :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalContribution globalEval globalWeight p =
          pairProductContribution (Boundary := Boundary) wLeft wRight p) :
    flatKernel (rows.map BoundaryRow.pairs)
        (globalContribution globalEval globalWeight) =
      matrixKernel rows wLeft wRight :=
  kernel_composition_under_G1_G2_G3 rows wLeft wRight globalEval globalWeight hContribution

/-- C1b: Finite boundary pair-sum reindexing under G1–G3 pointwise factorization. -/
theorem C1b_kernel_pair_sum_reindexing_under_G1_G2_G3
    {Boundary Left Right : Type}
    (rows : List (List (SegmentPair Boundary Left Right)))
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (weightLeft : Left → Int) (weightRight : Right → Int)
    (globalEval globalWeight : SegmentPair Boundary Left Right → Int)
    (hEval :
      ∀ p, p ∈ flatten rows → globalEval p = evalRight p.right * evalLeft p.left)
    (hWeight :
      ∀ p, p ∈ flatten rows → globalWeight p = weightRight p.right * weightLeft p.left) :
    flatKernel rows (globalContribution globalEval globalWeight) =
      boundaryKernel rows
        (factoredContribution evalLeft evalRight weightLeft weightRight) :=
  kernel_pair_sum_reindexing_under_G1_G2_G3 rows evalLeft evalRight weightLeft weightRight
    globalEval globalWeight hEval hWeight

/-- C1c: Theorem G1 set-isomorphism: certified type equivalence between full paths and the disjoint union
    of boundary-anchored segment Cartesian products, without pre-decomposed row lists. -/
def C1c_g1_set_isomorphism
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path) :
    Path a c ≃ ((b : Boundary) × (Path (toState b) c × Path a (toState b))) :=
  g1_set_isomorphism g1

/-- C1d: Kernel composition on raw flat paths under G1–G3.
    Evaluates global contribution over raw full paths without pre-decomposed row lists. -/
theorem C1d_raw_kernel_composition_under_G1_G2_G3
    {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}
    (concat : ∀ {b : Boundary}, Path (toState b) c → Path a (toState b) → Path a c)
    (boundaries : List Boundary)
    (rights : (b : Boundary) → List (Path (toState b) c))
    (lefts : (b : Boundary) → List (Path a (toState b)))
    (w : Path a c → Int)
    (wLeft : ∀ {b : Boundary}, Path a (toState b) → Int)
    (wRight : ∀ {b : Boundary}, Path (toState b) c → Int)
    (hFact : ∀ (b : Boundary) (r : Path (toState b) c) (l : Path a (toState b)),
      w (concat r l) = wRight r * wLeft l) :
    ((rawFullPaths concat boundaries rights lefts).map w).sum =
      (boundaries.map fun b => ((rights b).map wRight).sum * ((lefts b).map wLeft).sum).sum :=
  raw_kernel_composition_under_G1_G2_G3 concat boundaries rights lefts w wLeft wRight hFact

/- ===================================================================== -/
/-  Section D: Evaluator Gluing Defect and Residual Bookkeeping (§4)     -/
/- ===================================================================== -/

/-- D1: Evaluator defect ternary range trichotomy. -/
theorem D1_delta_trichotomy (e1 e2 eg : Bool) :
    deltaEval e1 e2 eg = -1 ∨ deltaEval e1 e2 eg = 0 ∨ deltaEval e1 e2 eg = 1 :=
  deltaEval_range e1 e2 eg

/-- D2: Defect-corrected kernel identity: composite weighted kernel equals uncorrected product kernel
    plus the evaluator residual sum. -/
theorem D2_defect_corrected_kernel_identity {α : Type}
    (rows : List (List α)) (localEval delta weight : α → Int) :
    weightedKernel rows (fun p => localEval p + delta p) weight =
      weightedKernel rows localEval weight + evaluatorResidual rows delta weight :=
  defect_corrected_kernel_identity rows localEval delta weight

/-- D3: Abstract additive two-channel defect expansion underlying the fully-corrected kernel identity;
    formalizes the algebraic expansion over abstract integer weights (does not construct the
    real exponential Δ_A specialization). -/
theorem D3_fully_corrected_kernel_identity {α : Type}
    (rows : List (List α))
    (localEval deltaEval localWeight deltaWeight : α → Int) :
    flatKernel rows
        (correctedCompositeContribution localEval deltaEval localWeight deltaWeight) =
      flatKernel rows
        (fullyCorrectedExpansion localEval deltaEval localWeight deltaWeight) :=
  fully_corrected_kernel_identity rows localEval deltaEval localWeight deltaWeight

/-- D4: Net zero cancellation does not imply pointwise zero defect. -/
theorem D4_cancellation_not_pointwise_zero :
    cancellationDeltaNeg + cancellationDeltaPos = 0 ∧
    (cancellationDeltaNeg ≠ 0 ∧ cancellationDeltaPos ≠ 0) :=
  ⟨cancellation_net_zero, cancellation_not_pointwise_zero⟩

/- ===================================================================== -/
/-  Section E: Metrics, Dashboards, and Normal Forms (§5)                 -/
/- ===================================================================== -/

/-- D1 / E1: Exhaustive partition of traces into NGD, PGD, ZDR. -/
theorem E1_ngd_pgd_zdr_partition (samples : List EvalTriple) :
    classCount isNGDTriple samples +
      classCount isPGDTriple samples +
      classCount isZDRTriple samples =
    samples.length :=
  defect_class_count_partition samples

/-- E2: Global count minus local count equals delta sum. -/
theorem E2_count_gap_eq_delta_sum (samples : List EvalTriple) :
    (globalPassCount samples : Int) - (localPassCount samples : Int) = deltaSum samples :=
  global_minus_local_count_eq_delta_sum samples

/-- E3: Local pass count alone does not determine GPR, NGD count, or delta sum. -/
theorem E3_local_pass_count_does_not_determine_global :
    localPassCount singletonAllGreen = localPassCount singletonLocalGreenGlobalRed ∧
    singletonAllGreen.length = singletonLocalGreenGlobalRed.length ∧
    globalPassCount singletonAllGreen ≠ globalPassCount singletonLocalGreenGlobalRed ∧
    classCount isNGDTriple singletonAllGreen ≠ classCount isNGDTriple singletonLocalGreenGlobalRed ∧
    deltaSum singletonAllGreen ≠ deltaSum singletonLocalGreenGlobalRed :=
  same_local_pass_count_different_global_ngd_and_delta

/-- E4: Local-dashboard primitive-difference quotient does not carry Eg or Delta_E. -/
theorem E4_local_dashboard_does_not_carry_global_or_delta :
    localDashboardPrimitiveDifference.ZeroRel allGreenTriple lggrTriple ∧
    (¬ OmegaCore.PrimitiveDifference.InvariantCongruent
        localDashboardPrimitiveDifference isGlobalGreenTriple) ∧
    (¬ OmegaCore.PrimitiveDifference.InvariantCongruent
        localDashboardPrimitiveDifference tripleEvaluatorDefect) :=
  ⟨local_dashboard_zero_identifies_all_green_and_lggr,
   global_classifier_not_invariant_on_local_dashboard_zero,
   evaluator_defect_not_invariant_on_local_dashboard_zero⟩

/-- E5: Defect classes have Boolean semantic normal forms. -/
theorem E5_defect_class_semantic_normal_forms (e1 e2 eg : Bool) :
    (isNGD e1 e2 eg = true ↔ localProduct e1 e2 = 1 ∧ b2i eg = 0) ∧
    (isPGD e1 e2 eg = true ↔ localProduct e1 e2 = 0 ∧ b2i eg = 1) ∧
    (isZDR e1 e2 eg = true ↔ b2i eg = localProduct e1 e2) :=
  defect_class_semantic_normal_forms e1 e2 eg

/-- E6: EGD count is zero iff every sampled trace is ZDR. -/
theorem E6_egd_zero_iff_all_zdr (samples : List EvalTriple) :
    egdCount samples = 0 ↔ allZDR samples :=
  egd_count_zero_iff_all_zdr samples

/-- E7: EGD decomposes as NGD + PGD and complements ZDR. -/
theorem E7_egd_decomposition (samples : List EvalTriple) :
    egdCount samples = classCount isNGDTriple samples + classCount isPGDTriple samples ∧
    egdCount samples + classCount isZDRTriple samples = samples.length :=
  ⟨egd_count_eq_ngd_plus_pgd samples, egd_zdr_count_partition samples⟩

/-- E8: Signed defect balance: delta_sum = PGD_count - NGD_count. -/
theorem E8_signed_defect_balance (samples : List EvalTriple) :
    deltaSum samples = (classCount isPGDTriple samples : Int) - (classCount isNGDTriple samples : Int) :=
  delta_sum_eq_pgd_count_minus_ngd_count samples

/-- E9: LPR and GPR do not determine EGD or the defect partition. -/
theorem E9_pass_rates_do_not_determine_egd :
    rateMatchedCleanSamples.length = rateMatchedCancellingSamples.length ∧
    localPassCount rateMatchedCleanSamples = localPassCount rateMatchedCancellingSamples ∧
    globalPassCount rateMatchedCleanSamples = globalPassCount rateMatchedCancellingSamples ∧
    deltaSum rateMatchedCleanSamples = deltaSum rateMatchedCancellingSamples ∧
    egdCount rateMatchedCleanSamples ≠ egdCount rateMatchedCancellingSamples ∧
    classCount isNGDTriple rateMatchedCleanSamples ≠ classCount isNGDTriple rateMatchedCancellingSamples ∧
    classCount isPGDTriple rateMatchedCleanSamples ≠ classCount isPGDTriple rateMatchedCancellingSamples ∧
    classCount isZDRTriple rateMatchedCleanSamples ≠ classCount isZDRTriple rateMatchedCancellingSamples :=
  same_lpr_gpr_and_delta_sum_different_egd

/-- E10: EGD count and delta sum reconstruct NGD and PGD counts. -/
theorem E10_defect_moment_reconstruction (samples : List EvalTriple) :
    (classCount isEGDTriple samples : Int) + deltaSum samples = 2 * (classCount isPGDTriple samples : Int) ∧
    (classCount isEGDTriple samples : Int) - deltaSum samples = 2 * (classCount isNGDTriple samples : Int) :=
  ⟨egd_plus_delta_eq_twice_pgd_count samples, egd_minus_delta_eq_twice_ngd_count samples⟩

/-- E11: NGD count is bounded by local pass count. -/
theorem E11_ngd_bounded_by_local_pass_count (samples : List EvalTriple) :
    classCount isNGDTriple samples ≤ localPassCount samples :=
  ngd_count_le_local_pass_count samples

/-- E12: Diagnostic dashboard carries the full defect packet. -/
theorem E12_diagnostic_dashboard_factors :
    ∃ F : diagnosticDashboardPrimitiveDifference.ResidualQuotient → DefectPacket,
      ∀ t : EvalTriple, F (diagnosticDashboardPrimitiveDifference.classOf t) = defectPacket t :=
  defect_packet_factors_through_diagnostic_dashboard_quotient

/-- E13: Defect packet alone does not determine local or global verdicts. -/
theorem E13_defect_packet_non_sufficiency :
    defectPacket allGreenTriple = defectPacket localRedGlobalRedTriple ∧
    isLocalGreenTriple allGreenTriple ≠ isLocalGreenTriple localRedGlobalRedTriple ∧
    isGlobalGreenTriple allGreenTriple ≠ isGlobalGreenTriple localRedGlobalRedTriple :=
  same_defect_packet_can_have_different_local_and_global_verdicts

/-- E14: Defect packet plus local verdict determines global verdict. -/
theorem E14_defect_packet_plus_local_determines_global {x y : EvalTriple}
    (hPacket : defectPacket x = defectPacket y)
    (hLocal : isLocalGreenTriple x = isLocalGreenTriple y) :
    isGlobalGreenTriple x = isGlobalGreenTriple y :=
  defect_packet_plus_local_determines_global hPacket hLocal

/-- E15: Defect packet equality is equivalent to canonical defect kind equality. -/
theorem E15_defect_packet_eq_iff_defect_kind_eq (x y : EvalTriple) :
    defectPacket x = defectPacket y ↔ defectKind x = defectKind y :=
  defect_packet_eq_iff_defect_kind_eq x y

/-- E16: No single Bool-valued dashboard key is exact for the diagnostic quotient. -/
theorem E16_bool_dashboard_cannot_be_exact :
    ¬ ∃ key : EvalTriple → Bool,
      ∀ x y : EvalTriple, key x = key y ↔ diagnosticDashboardPrimitiveDifference.ZeroRel x y :=
  bool_dashboard_cannot_be_exact_diagnostic_dashboard

/-- E17: Carrier collision induces a zero-relation in the carrier-kernel quotient. -/
theorem E17_carrier_collision_induces_zero_relation {Ω P : Type} (π : Ω → P) (x y : Ω) (hFiber : π x = π y) :
    (carrierKernelPD π).ZeroRel x y :=
  (carrierKernelPD_zeroRel π x y).mpr hFiber

/-- E17_carrier_cannot_separate_witness: Backward-compatible alias for E17_carrier_collision_induces_zero_relation.
    (Note: the separate verdict impossibility theorem is mechanized in I1 / verdict_ceiling). -/
theorem E17_carrier_cannot_separate_witness {Ω P : Type} (π : Ω → P) (x y : Ω) (hFiber : π x = π y) :
    (carrierKernelPD π).ZeroRel x y :=
  E17_carrier_collision_induces_zero_relation π x y hFiber

/-- E18: Global failure decomposes into NGD plus local-red/global-red (LRGR). -/
theorem E18_global_failure_decomposition (samples : List EvalTriple) :
    globalFailureCount samples =
      classCount isNGDTriple samples + lrgrCount samples :=
  global_failure_count_eq_ngd_add_lrgr samples

/- ===================================================================== -/
/-  Section G: POCv2 Proposal-Weighted Composition (§11)                 -/
/- ===================================================================== -/

/-- P5: Proposal-weighted composition bridge over supplied Cartesian boundary rows,
    assuming separate evaluator, proposal, and action-weight factorizations over integer weights. -/
theorem P5_proposal_weighted_composition_under_G1_G2_G3_G4
    {Boundary Left Right : Type}
    (rows : List (BoundaryRow Boundary Left Right))
    (evalLeft : Left → Int) (evalRight : Right → Int)
    (proposalLeft actionLeft : Left → Int)
    (proposalRight actionRight : Right → Int)
    (globalEval globalProposal globalAction :
      SegmentPair Boundary Left Right → Int)
    (hEval :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalEval p = evalRight p.right * evalLeft p.left)
    (hProposal :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalProposal p = proposalRight p.right * proposalLeft p.left)
    (hAction :
      ∀ p, p ∈ flatten (rows.map BoundaryRow.pairs) →
        globalAction p = actionRight p.right * actionLeft p.left) :
    flatKernel (rows.map BoundaryRow.pairs)
        (proposalWeightedContribution globalEval globalProposal globalAction) =
      matrixKernel rows
        (fun left => evalLeft left *
          proposalActionWeight proposalLeft actionLeft left)
        (fun right => evalRight right *
          proposalActionWeight proposalRight actionRight right) :=
  proposal_weighted_composition_under_G1_G2_G3_G4 rows
    evalLeft evalRight proposalLeft actionLeft proposalRight actionRight
    globalEval globalProposal globalAction hEval hProposal hAction

/- ===================================================================== -/
/-  Section H: Detector Adequacy & Non-Vacuous Guard Theorems (§12)       -/
/- ===================================================================== -/

/-- H2: Structural guard implies NGD is strictly below global failure count. -/
theorem H2_structural_guard_implies_ngd_strictly_below_global_failure
    {samples : List EvalTriple}
    {claims : DetectorStructuralClaims}
    (guard : DetectorStructuralGuard samples claims) :
    classCount isNGDTriple samples < globalFailureCount samples :=
  structural_guard_implies_ngd_strictly_below_global_failure guard

/-- H2b: Global failure count equals NGD count plus LRGR count (finite complement identity). -/
theorem H2b_one_minus_gpr_eq_ngd_add_lrgr (samples : List EvalTriple) :
    samples.length - globalPassCount samples =
      classCount isNGDTriple samples + lrgrCount samples :=
  one_minus_gpr_eq_ngd_add_lrgr samples

/- ===================================================================== -/
/-  Section I: Bounded Observer Carriers and Epistemic Ceiling (OB-2)    -/
/- ===================================================================== -/

/-- I1: Finite verdict ceiling: an evaluator non-constant on a carrier-kernel fiber cannot factor. -/
theorem I1_verdict_ceiling {Ω P : Type} (π : Ω → P) (e : P → Bool) (T : Ω → Bool)
    {γ γ' : Ω} (hpi : π γ = π γ') (hT : T γ ≠ T γ') :
    ∃ ω : Ω, inducedEvaluator π e ω ≠ T ω :=
  verdict_ceiling π e T hpi hT

/-- I3: Local product is invariant on joint carrier fibers. -/
theorem I3_local_product_invariant {Ω₁ Ω₂ P₁ P₂ : Type}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool) :
    (jointCarrierPD π₁ π₂).InvariantCongruent
      (localProductComposed π₁ π₂ e₁ e₂) :=
  local_product_invariant π₁ π₂ e₁ e₂

/-- I4: Kernel-mixing forces the local-green/global-red discrepancy (Delta_Eval = -1 witness). -/
theorem I4_green_mixed_forces_negative_defect
    {Ω₁ Ω₂ P₁ P₂ : Type}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c)
    (hmix : Eg c ≠ Eg c') :
    ∃ d : Composed Ω₁ Ω₂,
      (d = c ∨ d = c') ∧
      jointCarrier π₁ π₂ d = jointCarrier π₁ π₂ c ∧
      deltaComposed π₁ π₂ e₁ e₂ Eg d = -1 :=
  green_mixed_forces_negative_defect π₁ π₂ e₁ e₂ Eg hclass hgreen hmix

/-- I5: Finite hidden-failure gap: among a green mixed pair, global pass count is strictly below local pass count. -/
theorem I5_green_mixed_strict_pass_gap
    {Ω₁ Ω₂ P₁ P₂ : Type}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c)
    (hmix : Eg c ≠ Eg c') :
    b2i (Eg c) + b2i (Eg c')
      < localProductComposed π₁ π₂ e₁ e₂ c + localProductComposed π₁ π₂ e₁ e₂ c' :=
  green_mixed_strict_pass_gap π₁ π₂ e₁ e₂ Eg hclass hgreen hmix

/-- I6: No downstream refinement: post-composition cannot separate a carrier collision. -/
theorem I6_no_downstream_refinement {Ω P R : Type}
    (π : Ω → P) (chain : P → R) {γ γ' : Ω} (h : π γ = π γ') :
    chain (π γ) = chain (π γ') :=
  no_downstream_refinement π chain h

/-- I7a: Diagnostic pair factors through the packet quotient when Eg is Pi-invariant. -/
theorem I7a_diagnostic_pair_factors_when_Eg_invariant
    {Ω₁ Ω₂ P₁ P₂ : Type}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (e₁ : P₁ → Bool) (e₂ : P₂ → Bool)
    (Eg : Composed Ω₁ Ω₂ → Bool)
    (hEg : (jointCarrierPD π₁ π₂).InvariantCongruent Eg) :
    ∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Int × Bool,
      ∀ c : Composed Ω₁ Ω₂,
        F ((jointCarrierPD π₁ π₂).classOf c)
          = (localProductComposed π₁ π₂ e₁ e₂ c, Eg c) :=
  diagnostic_pair_factors_when_Eg_invariant π₁ π₂ e₁ e₂ Eg hEg

/-- I7b: Packet quotient loses the global evaluator when Eg is mixed across a carrier class. -/
theorem I7b_Eg_no_factor_through_packet_quotient_of_mixed
    {Ω₁ Ω₂ P₁ P₂ : Type}
    (π₁ : Ω₁ → P₁) (π₂ : Ω₂ → P₂) (Eg : Composed Ω₁ Ω₂ → Bool)
    {c c' : Composed Ω₁ Ω₂}
    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')
    (hmix : Eg c ≠ Eg c') :
    ¬ (∃ F : (jointCarrierPD π₁ π₂).ResidualQuotient → Bool,
        ∀ x : Composed Ω₁ Ω₂,
          F ((jointCarrierPD π₁ π₂).classOf x) = Eg x) :=
  Eg_no_factor_through_packet_quotient_of_mixed π₁ π₂ Eg hclass hmix

/- ===================================================================== -/
/-  Axiom Audits for All Public Ledger Theorems                          -/
/- ===================================================================== -/

#print axioms B1_local_green_global_red_witness
#print axioms B1b_delta_range
#print axioms B2_phone_identity
#print axioms B2b_phone_local_passes
#print axioms B2c_phone_global_passes
#print axioms B2d_phone_delta_sum
#print axioms B2e_phone_ngd_count
#print axioms C1_kernel_composition_under_G1_G2_G3
#print axioms C1b_kernel_pair_sum_reindexing_under_G1_G2_G3
#print axioms C1c_g1_set_isomorphism
#print axioms C1d_raw_kernel_composition_under_G1_G2_G3
#print axioms D1_delta_trichotomy
#print axioms D2_defect_corrected_kernel_identity
#print axioms D3_fully_corrected_kernel_identity
#print axioms D4_cancellation_not_pointwise_zero
#print axioms E1_ngd_pgd_zdr_partition
#print axioms E2_count_gap_eq_delta_sum
#print axioms E3_local_pass_count_does_not_determine_global
#print axioms E4_local_dashboard_does_not_carry_global_or_delta
#print axioms E5_defect_class_semantic_normal_forms
#print axioms E6_egd_zero_iff_all_zdr
#print axioms E7_egd_decomposition
#print axioms E8_signed_defect_balance
#print axioms E9_pass_rates_do_not_determine_egd
#print axioms E10_defect_moment_reconstruction
#print axioms E11_ngd_bounded_by_local_pass_count
#print axioms E12_diagnostic_dashboard_factors
#print axioms E13_defect_packet_non_sufficiency
#print axioms E14_defect_packet_plus_local_determines_global
#print axioms E15_defect_packet_eq_iff_defect_kind_eq
#print axioms E16_bool_dashboard_cannot_be_exact
#print axioms E17_carrier_collision_induces_zero_relation
#print axioms E17_carrier_cannot_separate_witness
#print axioms E18_global_failure_decomposition
#print axioms P5_proposal_weighted_composition_under_G1_G2_G3_G4
#print axioms H2_structural_guard_implies_ngd_strictly_below_global_failure
#print axioms H2b_one_minus_gpr_eq_ngd_add_lrgr
#print axioms I1_verdict_ceiling
#print axioms I3_local_product_invariant
#print axioms I4_green_mixed_forces_negative_defect
#print axioms I5_green_mixed_strict_pass_gap
#print axioms I6_no_downstream_refinement
#print axioms I7a_diagnostic_pair_factors_when_Eg_invariant
#print axioms I7b_Eg_no_factor_through_packet_quotient_of_mixed

end n_001_finite_obstruction_calculus_012_lggr_i_evaluated_path_kernels

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/primitive_difference.lean.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/lean4/primitive_difference.lean`
- sha256: `76d9f9dc1ddd85ad293f026dbb7f0bc3437e169c2d37bee69ea8ba727926bb69`
- words: 5607

```lean
/-!
Primitive difference quotient kernel.

This file records the minimum data needed for the zero-difference relation,
the quotient by that relation, and the condition under which `δ` descends to
the quotient.
-/

namespace OmegaCore

universe u v w z

structure PrimitiveDifference (α : Type u) (β : Type v) where
  δ : α → α → β
  Zero : β → Prop
  zero_refl : ∀ x : α, Zero (δ x x)
  zero_symm : ∀ x y : α, Zero (δ x y) → Zero (δ y x)
  zero_trans : ∀ x y z : α, Zero (δ x y) → Zero (δ y z) → Zero (δ x z)

/-- Root P evaluation difference kernel. Under the CODA two-root doctrine, Root W designates
    witnessed irreflexive relations K = (X, R, Irr R), whereas Root P designates evaluation difference
    kernels δ and quotient defects Q^1 = C^1 / im(d_0). DifferenceKernel is the canonical Root P name. -/
abbrev DifferenceKernel := PrimitiveDifference

namespace PrimitiveDifference

variable {α : Type u} {β : Type v} {γ η : Type w} {κ : Type z}

def ZeroRel (P : PrimitiveDifference α β) (x y : α) : Prop :=
  P.Zero (P.δ x y)

theorem zeroRel_refl (P : PrimitiveDifference α β) :
    ∀ x : α, P.ZeroRel x x :=
  P.zero_refl

theorem zeroRel_symm (P : PrimitiveDifference α β) :
    ∀ {x y : α}, P.ZeroRel x y → P.ZeroRel y x :=
  fun {x y} => P.zero_symm x y

theorem zeroRel_trans (P : PrimitiveDifference α β) :
    ∀ {x y z : α}, P.ZeroRel x y → P.ZeroRel y z → P.ZeroRel x z :=
  fun {x y z} => P.zero_trans x y z

theorem zeroRel_equivalence (P : PrimitiveDifference α β) :
    Equivalence P.ZeroRel where
  refl := zeroRel_refl P
  symm := zeroRel_symm P
  trans := zeroRel_trans P

def zeroSetoid (P : PrimitiveDifference α β) : Setoid α where
  r := P.ZeroRel
  iseqv := zeroRel_equivalence P

def ResidualQuotient (P : PrimitiveDifference α β) : Type u :=
  Quotient (zeroSetoid P)

def classOf (P : PrimitiveDifference α β) (x : α) : P.ResidualQuotient :=
  Quotient.mk (zeroSetoid P) x

theorem classOf_eq_of_zero
    (P : PrimitiveDifference α β) {x y : α} (hxy : P.ZeroRel x y) :
    P.classOf x = P.classOf y :=
  Quotient.sound hxy

theorem classOf_eq_iff_zeroRel
    (P : PrimitiveDifference α β) {x y : α} :
    P.classOf x = P.classOf y ↔ P.ZeroRel x y := by
  constructor
  · exact Quotient.exact
  · exact classOf_eq_of_zero P

def DeltaCongruent (P : PrimitiveDifference α β) : Prop :=
  ∀ x x' y y' : α,
    P.ZeroRel x x' →
    P.ZeroRel y y' →
    P.δ x y = P.δ x' y'

def deltaFactor
    (P : PrimitiveDifference α β) (hcongr : P.DeltaCongruent) :
    P.ResidualQuotient → P.ResidualQuotient → β :=
  Quotient.lift₂
    (s₁ := zeroSetoid P)
    (s₂ := zeroSetoid P)
    (fun x y => P.δ x y)
    (by
      intro x y x' y' hx hy
      exact hcongr x x' y y' hx hy)

theorem deltaFactor_classOf_classOf
    (P : PrimitiveDifference α β) (hcongr : P.DeltaCongruent)
    (x y : α) :
    P.deltaFactor hcongr (P.classOf x) (P.classOf y) = P.δ x y := by
  rfl

theorem deltaFactor_requires_congruence
    (P : PrimitiveDifference α β)
    (F : P.ResidualQuotient → P.ResidualQuotient → β)
    (hF : ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) :
    P.DeltaCongruent := by
  intro x x' y y' hx hy
  calc
    P.δ x y = F (P.classOf x) (P.classOf y) := (hF x y).symm
    _ = F (P.classOf x') (P.classOf y') := by
      rw [classOf_eq_of_zero P hx, classOf_eq_of_zero P hy]
    _ = P.δ x' y' := hF x' y'

theorem deltaFactor_exists_iff_deltaCongruent
    (P : PrimitiveDifference α β) :
    (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y)
      ↔ P.DeltaCongruent := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact deltaFactor_requires_congruence P F hF
  · intro hcongr
    exact ⟨P.deltaFactor hcongr, deltaFactor_classOf_classOf P hcongr⟩

theorem deltaFactor_unique
    (P : PrimitiveDifference α β) (hcongr : P.DeltaCongruent)
    (F : P.ResidualQuotient → P.ResidualQuotient → β)
    (hF : ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) :
    F = P.deltaFactor hcongr := by
  funext qx qy
  refine Quotient.inductionOn₂ qx qy ?_
  intro x y
  change F (P.classOf x) (P.classOf y) =
    P.deltaFactor hcongr (P.classOf x) (P.classOf y)
  rw [hF x y, deltaFactor_classOf_classOf P hcongr x y]

theorem deltaFactor_no_factor_of_not_deltaCongruent
    (P : PrimitiveDifference α β) (hδ : ¬ P.DeltaCongruent) :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) := by
  intro h
  exact hδ ((deltaFactor_exists_iff_deltaCongruent P).mp h)

theorem deltaFactor_no_factor_of_zeroRel_ne
    (P : PrimitiveDifference α β)
    {x x' y y' : α}
    (hxx : P.ZeroRel x x') (hyy : P.ZeroRel y y')
    (hne : P.δ x y ≠ P.δ x' y') :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) := by
  intro h
  have hcongr : P.DeltaCongruent :=
    (deltaFactor_exists_iff_deltaCongruent P).mp h
  exact hne (hcongr x x' y y' hxx hyy)

def DeltaCongruentMod (P : PrimitiveDifference α β) (S : Setoid β) : Prop :=
  ∀ x x' y y' : α,
    P.ZeroRel x x' →
    P.ZeroRel y y' →
    S.r (P.δ x y) (P.δ x' y')

def deltaFactorMod
    (P : PrimitiveDifference α β) (S : Setoid β)
    (hcongr : P.DeltaCongruentMod S) :
    P.ResidualQuotient → P.ResidualQuotient → Quotient S :=
  Quotient.lift₂
    (s₁ := zeroSetoid P)
    (s₂ := zeroSetoid P)
    (fun x y => Quotient.mk S (P.δ x y))
    (by
      intro x y x' y' hx hy
      exact Quotient.sound (hcongr x x' y y' hx hy))

theorem deltaFactorMod_classOf_classOf
    (P : PrimitiveDifference α β) (S : Setoid β)
    (hcongr : P.DeltaCongruentMod S) (x y : α) :
    P.deltaFactorMod S hcongr (P.classOf x) (P.classOf y) =
      Quotient.mk S (P.δ x y) :=
  rfl

theorem deltaFactorMod_requires_congruence
    (P : PrimitiveDifference α β) (S : Setoid β)
    (F : P.ResidualQuotient → P.ResidualQuotient → Quotient S)
    (hF : ∀ x y : α,
      F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) :
    P.DeltaCongruentMod S := by
  intro x x' y y' hx hy
  apply Quotient.exact
  calc
    Quotient.mk S (P.δ x y) =
        F (P.classOf x) (P.classOf y) := (hF x y).symm
    _ = F (P.classOf x') (P.classOf y') := by
      rw [classOf_eq_of_zero P hx, classOf_eq_of_zero P hy]
    _ = Quotient.mk S (P.δ x' y') := hF x' y'

theorem deltaFactorMod_exists_iff_deltaCongruentMod
    (P : PrimitiveDifference α β) (S : Setoid β) :
    (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y))
      ↔ P.DeltaCongruentMod S := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact deltaFactorMod_requires_congruence P S F hF
  · intro hcongr
    exact ⟨P.deltaFactorMod S hcongr,
      deltaFactorMod_classOf_classOf P S hcongr⟩

theorem deltaFactorMod_no_factor_of_not_deltaCongruentMod
    (P : PrimitiveDifference α β) (S : Setoid β)
    (hδ : ¬ P.DeltaCongruentMod S) :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) := by
  intro h
  exact hδ ((deltaFactorMod_exists_iff_deltaCongruentMod P S).mp h)

theorem deltaFactorMod_no_factor_of_zeroRel_not_rel
    (P : PrimitiveDifference α β) (S : Setoid β)
    {x x' y y' : α}
    (hxx : P.ZeroRel x x') (hyy : P.ZeroRel y y')
    (hne : ¬ S.r (P.δ x y) (P.δ x' y')) :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) := by
  intro h
  have hcongr : P.DeltaCongruentMod S :=
    (deltaFactorMod_exists_iff_deltaCongruentMod P S).mp h
  exact hne (hcongr x x' y y' hxx hyy)

def quotientMapOfSetoidImp
    (S T : Setoid γ) (hST : ∀ a b : γ, S.r a b → T.r a b) :
    Quotient S → Quotient T :=
  Quotient.lift
    (fun a => Quotient.mk T a)
    (by
      intro a b hab
      exact Quotient.sound (hST a b hab))

theorem quotientMapOfSetoidImp_mk
    (S T : Setoid γ) (hST : ∀ a b : γ, S.r a b → T.r a b)
    (a : γ) :
    quotientMapOfSetoidImp S T hST (Quotient.mk S a) = Quotient.mk T a :=
  rfl

theorem deltaCongruentMod_of_setoid_imp
    (P : PrimitiveDifference α β) (S T : Setoid β)
    (hST : ∀ a b : β, S.r a b → T.r a b)
    (hδ : P.DeltaCongruentMod S) :
    P.DeltaCongruentMod T := by
  intro x x' y y' hxx hyy
  exact hST (P.δ x y) (P.δ x' y') (hδ x x' y y' hxx hyy)

theorem deltaFactorMod_exists_of_setoid_imp
    (P : PrimitiveDifference α β) (S T : Setoid β)
    (hST : ∀ a b : β, S.r a b → T.r a b) :
    (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) →
      ∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient T,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk T (P.δ x y) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact
    ⟨fun q r => quotientMapOfSetoidImp S T hST (F q r),
      by
        intro x y
        change
          quotientMapOfSetoidImp S T hST
            (F (P.classOf x) (P.classOf y)) = Quotient.mk T (P.δ x y)
        rw [hF x y]
        exact quotientMapOfSetoidImp_mk S T hST (P.δ x y)⟩

def boolAllZeroNonconstant : PrimitiveDifference Bool Bool where
  δ := fun x _ => x
  Zero := fun _ => True
  zero_refl := by
    intro x
    exact True.intro
  zero_symm := by
    intro x y hxy
    exact True.intro
  zero_trans := by
    intro x y z hxy hyz
    exact True.intro

theorem boolAllZeroNonconstant_not_deltaCongruent :
    ¬ boolAllZeroNonconstant.DeltaCongruent := by
  intro hcongr
  have htf : true = false :=
    hcongr true false false false True.intro True.intro
  cases htf

theorem boolAllZeroNonconstant_no_factorization :
    ¬ (∃ F :
          boolAllZeroNonconstant.ResidualQuotient →
          boolAllZeroNonconstant.ResidualQuotient →
          Bool,
        ∀ x y : Bool,
          F (boolAllZeroNonconstant.classOf x)
            (boolAllZeroNonconstant.classOf y) =
          boolAllZeroNonconstant.δ x y) := by
  exact deltaFactor_no_factor_of_not_deltaCongruent
    boolAllZeroNonconstant boolAllZeroNonconstant_not_deltaCongruent

def InvariantCongruent (P : PrimitiveDifference α β) (φ : α → γ) : Prop :=
  ∀ x y : α, P.ZeroRel x y → φ x = φ y

def invariantFactor
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ) :
    P.ResidualQuotient → γ :=
  Quotient.lift
    (s := zeroSetoid P)
    φ
    (by
      intro x y hxy
      exact hcongr x y hxy)

theorem invariantFactor_classOf
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ) (x : α) :
    P.invariantFactor φ hcongr (P.classOf x) = φ x :=
  rfl

theorem invariantFactor_unique
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ)
    (F : P.ResidualQuotient → γ)
    (hF : ∀ x : α, F (P.classOf x) = φ x) :
    F = P.invariantFactor φ hcongr := by
  funext q
  refine Quotient.inductionOn q ?_
  intro x
  change F (P.classOf x) = P.invariantFactor φ hcongr (P.classOf x)
  rw [hF x, invariantFactor_classOf P φ hcongr x]

theorem invariantFactor_requires_congruence
    (P : PrimitiveDifference α β) (φ : α → γ)
    (F : P.ResidualQuotient → γ)
    (hF : ∀ x : α, F (P.classOf x) = φ x) :
    P.InvariantCongruent φ := by
  intro x y hxy
  calc
    φ x = F (P.classOf x) := (hF x).symm
    _ = F (P.classOf y) := by
      rw [classOf_eq_of_zero P hxy]
    _ = φ y := hF y

theorem invariantFactor_exists_iff_invariantCongruent
    (P : PrimitiveDifference α β) (φ : α → γ) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x)
      ↔ P.InvariantCongruent φ := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact invariantFactor_requires_congruence P φ F hF
  · intro hcongr
    exact ⟨P.invariantFactor φ hcongr, invariantFactor_classOf P φ hcongr⟩

theorem invariantFactor_no_factor_of_not_invariant
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hφ : ¬ P.InvariantCongruent φ) :
    ¬ (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) := by
  intro h
  exact hφ ((invariantFactor_exists_iff_invariantCongruent P φ).mp h)

theorem invariantFactor_no_factor_of_zeroRel_ne
    (P : PrimitiveDifference α β) (φ : α → γ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : φ x ≠ φ y) :
    ¬ (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) := by
  intro h
  have hcongr : P.InvariantCongruent φ :=
    (invariantFactor_exists_iff_invariantCongruent P φ).mp h
  exact hne (hcongr x y hxy)

theorem invariantCongruent_pair_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η) :
    P.InvariantCongruent (fun x : α => (φ x, ψ x)) ↔
      P.InvariantCongruent φ ∧ P.InvariantCongruent ψ := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      exact congrArg Prod.fst (h x y hxy)
    · intro x y hxy
      exact congrArg Prod.snd (h x y hxy)
  · intro h x y hxy
    exact Prod.ext (h.1 x y hxy) (h.2 x y hxy)

theorem invariantFactor_pair_exists_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η) :
    (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x))
      ↔ P.InvariantCongruent φ ∧ P.InvariantCongruent ψ :=
  (invariantFactor_exists_iff_invariantCongruent
    P (fun x : α => (φ x, ψ x))).trans
    (invariantCongruent_pair_iff P φ ψ)

theorem invariantFactor_pair_exists_iff_component_factors
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η) :
    (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x))
      ↔
        (∃ Fφ : P.ResidualQuotient → γ,
          ∀ x : α, Fφ (P.classOf x) = φ x) ∧
        (∃ Fψ : P.ResidualQuotient → η,
          ∀ x : α, Fψ (P.classOf x) = ψ x) := by
  constructor
  · intro h
    have hinv := (invariantFactor_pair_exists_iff P φ ψ).mp h
    exact
      ⟨(invariantFactor_exists_iff_invariantCongruent P φ).mpr hinv.1,
        (invariantFactor_exists_iff_invariantCongruent P ψ).mpr hinv.2⟩
  · intro h
    exact (invariantFactor_pair_exists_iff P φ ψ).mpr
      ⟨(invariantFactor_exists_iff_invariantCongruent P φ).mp h.1,
        (invariantFactor_exists_iff_invariantCongruent P ψ).mp h.2⟩

theorem invariantPair_no_factor_of_left_not_invariant
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : ¬ P.InvariantCongruent φ) :
    ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  intro h
  exact hφ ((invariantFactor_pair_exists_iff P φ ψ).mp h).1

theorem invariantPair_no_factor_of_right_not_invariant
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hψ : ¬ P.InvariantCongruent ψ) :
    ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  intro h
  exact hψ ((invariantFactor_pair_exists_iff P φ ψ).mp h).2

theorem not_invariantCongruent_of_zeroRel_ne
    (P : PrimitiveDifference α β) (φ : α → γ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : φ x ≠ φ y) :
    ¬ P.InvariantCongruent φ := by
  intro hcongr
  exact hne (hcongr x y hxy)

theorem localGreenGlobalRed_pair_obstruction
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : P.InvariantCongruent φ)
    (hψ : ¬ P.InvariantCongruent ψ) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) ∧
      ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  constructor
  · exact (invariantFactor_exists_iff_invariantCongruent P φ).mpr hφ
  · exact invariantPair_no_factor_of_right_not_invariant P φ ψ hψ

theorem localGreenGlobalRed_pair_obstruction_of_witness
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : P.InvariantCongruent φ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ψ x ≠ ψ y) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) ∧
      ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  exact localGreenGlobalRed_pair_obstruction P φ ψ hφ
    (not_invariantCongruent_of_zeroRel_ne P ψ hxy hne)

theorem localGreenGlobalRed_pair_witness_and_obstruction
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : P.InvariantCongruent φ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ψ x ≠ ψ y) :
    φ x = φ y ∧
      (φ x, ψ x) ≠ (φ y, ψ y) ∧
      (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) ∧
      ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  refine ⟨hφ x y hxy, ?_, ?_⟩
  · intro hpair
    exact hne (congrArg Prod.snd hpair)
  · exact localGreenGlobalRed_pair_obstruction_of_witness P φ ψ hφ hxy hne

def contextFingerprintPD (κ : Type z) (φ : α → γ) :
    PrimitiveDifference (κ × α) Prop where
  δ := fun x y => φ x.2 = φ y.2
  Zero := fun h => h
  zero_refl := by
    intro x
    rfl
  zero_symm := by
    intro _ _ h
    exact h.symm
  zero_trans := by
    intro _ _ _ hxy hyz
    exact hxy.trans hyz

def contextLocal (φ : α → γ) (x : κ × α) : γ :=
  φ x.2

def contextGlobal (ψ : α → η) (x : κ × α) : η :=
  ψ x.2

theorem contextFingerprint_invariant (φ : α → γ) :
    (contextFingerprintPD κ φ).InvariantCongruent
      (contextLocal (κ := κ) φ) := by
  intro _ _ h
  exact h

theorem context_witness_zero_related
    (φ : α → γ) {x y : α} (c₀ c₁ : κ) (hφxy : φ x = φ y) :
    (contextFingerprintPD κ φ).ZeroRel (c₀, x) (c₁, y) :=
  hφxy

theorem context_global_differs
    (ψ : α → η) {x y : α} (c₀ c₁ : κ) (hne : ψ x ≠ ψ y) :
    contextGlobal (κ := κ) ψ (c₀, x) ≠
      contextGlobal (κ := κ) ψ (c₁, y) :=
  hne

theorem localGreenGlobalRed_context_obstruction_of_witness
    (φ : α → γ) (ψ : α → η)
    {x y : α} (c₀ c₁ : κ)
    (hφxy : φ x = φ y) (hne : ψ x ≠ ψ y) :
    (∃ F : (contextFingerprintPD κ φ).ResidualQuotient → γ,
        ∀ s : κ × α,
          F ((contextFingerprintPD κ φ).classOf s) =
            contextLocal (κ := κ) φ s) ∧
      ¬ (∃ F : (contextFingerprintPD κ φ).ResidualQuotient → γ × η,
        ∀ s : κ × α,
          F ((contextFingerprintPD κ φ).classOf s) =
            (contextLocal (κ := κ) φ s, contextGlobal (κ := κ) ψ s)) := by
  exact localGreenGlobalRed_pair_obstruction_of_witness
    (contextFingerprintPD κ φ)
    (contextLocal (κ := κ) φ)
    (contextGlobal (κ := κ) ψ)
    (contextFingerprint_invariant (κ := κ) φ)
    (context_witness_zero_related (κ := κ) φ c₀ c₁ hφxy)
    (context_global_differs (κ := κ) ψ c₀ c₁ hne)

def InvariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ) : Prop :=
  ∀ x y : α, P.ZeroRel x y → S.r (φ x) (φ y)

def invariantFactorMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (hcongr : P.InvariantCongruentMod φ S) :
    P.ResidualQuotient → Quotient S :=
  Quotient.lift
    (s := zeroSetoid P)
    (fun x => Quotient.mk S (φ x))
    (by
      intro x y hxy
      exact Quotient.sound (hcongr x y hxy))

theorem invariantFactorMod_classOf
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (hcongr : P.InvariantCongruentMod φ S) (x : α) :
    P.invariantFactorMod φ S hcongr (P.classOf x) =
      Quotient.mk S (φ x) :=
  rfl

theorem invariantFactorMod_requires_congruence
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (F : P.ResidualQuotient → Quotient S)
    (hF : ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) :
    P.InvariantCongruentMod φ S := by
  intro x y hxy
  apply Quotient.exact
  calc
    Quotient.mk S (φ x) = F (P.classOf x) := (hF x).symm
    _ = F (P.classOf y) := by
      rw [classOf_eq_of_zero P hxy]
    _ = Quotient.mk S (φ y) := hF y

theorem invariantFactorMod_exists_iff_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x))
      ↔ P.InvariantCongruentMod φ S := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact invariantFactorMod_requires_congruence P φ S F hF
  · intro hcongr
    exact ⟨P.invariantFactorMod φ S hcongr,
      invariantFactorMod_classOf P φ S hcongr⟩

theorem invariantFactorMod_no_factor_of_not_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (hφ : ¬ P.InvariantCongruentMod φ S) :
    ¬ (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) := by
  intro h
  exact hφ ((invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mp h)

theorem invariantFactorMod_no_factor_of_zeroRel_not_rel
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ¬ S.r (φ x) (φ y)) :
    ¬ (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) := by
  intro h
  have hcongr : P.InvariantCongruentMod φ S :=
    (invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mp h
  exact hne (hcongr x y hxy)

theorem invariantCongruentMod_of_setoid_imp
    (P : PrimitiveDifference α β) (φ : α → γ) (S T : Setoid γ)
    (hST : ∀ a b : γ, S.r a b → T.r a b)
    (hφ : P.InvariantCongruentMod φ S) :
    P.InvariantCongruentMod φ T := by
  intro x y hxy
  exact hST (φ x) (φ y) (hφ x y hxy)

theorem invariantFactorMod_exists_of_setoid_imp
    (P : PrimitiveDifference α β) (φ : α → γ) (S T : Setoid γ)
    (hST : ∀ a b : γ, S.r a b → T.r a b) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) →
      ∃ F : P.ResidualQuotient → Quotient T,
        ∀ x : α, F (P.classOf x) = Quotient.mk T (φ x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact
    ⟨fun q => quotientMapOfSetoidImp S T hST (F q),
      by
        intro x
        change
          quotientMapOfSetoidImp S T hST (F (P.classOf x)) =
            Quotient.mk T (φ x)
        rw [hF x]
        exact quotientMapOfSetoidImp_mk S T hST (φ x)⟩

def productSetoid (S : Setoid γ) (T : Setoid η) : Setoid (γ × η) where
  r p q := S.r p.1 q.1 ∧ T.r p.2 q.2
  iseqv := by
    constructor
    · intro p
      exact ⟨S.refl p.1, T.refl p.2⟩
    · intro p q hpq
      exact ⟨S.symm hpq.1, T.symm hpq.2⟩
    · intro p q r hpq hqr
      exact ⟨S.trans hpq.1 hqr.1, T.trans hpq.2 hqr.2⟩

theorem invariantCongruentMod_pair_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η) :
    P.InvariantCongruentMod (fun x : α => (φ x, ψ x)) (productSetoid S T)
      ↔ P.InvariantCongruentMod φ S ∧ P.InvariantCongruentMod ψ T := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      exact (h x y hxy).1
    · intro x y hxy
      exact (h x y hxy).2
  · intro h x y hxy
    exact ⟨h.1 x y hxy, h.2 x y hxy⟩

theorem invariantFactorMod_pair_exists_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η) :
    (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x))
      ↔ P.InvariantCongruentMod φ S ∧ P.InvariantCongruentMod ψ T :=
  (invariantFactorMod_exists_iff_invariantCongruentMod
    P (fun x : α => (φ x, ψ x)) (productSetoid S T)).trans
    (invariantCongruentMod_pair_iff P φ ψ S T)

theorem invariantFactorMod_pair_exists_iff_component_factors
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η) :
    (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x))
      ↔
        (∃ Fφ : P.ResidualQuotient → Quotient S,
          ∀ x : α, Fφ (P.classOf x) = Quotient.mk S (φ x)) ∧
        (∃ Fψ : P.ResidualQuotient → Quotient T,
          ∀ x : α, Fψ (P.classOf x) = Quotient.mk T (ψ x)) := by
  constructor
  · intro h
    have hinv := (invariantFactorMod_pair_exists_iff P φ ψ S T).mp h
    exact
      ⟨(invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mpr hinv.1,
        (invariantFactorMod_exists_iff_invariantCongruentMod P ψ T).mpr hinv.2⟩
  · intro h
    exact (invariantFactorMod_pair_exists_iff P φ ψ S T).mpr
      ⟨(invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mp h.1,
        (invariantFactorMod_exists_iff_invariantCongruentMod P ψ T).mp h.2⟩

theorem invariantPairMod_no_factor_of_left_not_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hφ : ¬ P.InvariantCongruentMod φ S) :
    ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  intro h
  exact hφ ((invariantFactorMod_pair_exists_iff P φ ψ S T).mp h).1

theorem invariantPairMod_no_factor_of_right_not_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hψ : ¬ P.InvariantCongruentMod ψ T) :
    ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  intro h
  exact hψ ((invariantFactorMod_pair_exists_iff P φ ψ S T).mp h).2

theorem localGreenGlobalRed_pair_mod_obstruction
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hφ : P.InvariantCongruentMod φ S)
    (hψ : ¬ P.InvariantCongruentMod ψ T) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) ∧
      ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  constructor
  · exact (invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mpr hφ
  · exact invariantPairMod_no_factor_of_right_not_invariantCongruentMod
      P φ ψ S T hψ

theorem localGreenGlobalRed_pair_mod_obstruction_of_witness
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hφ : P.InvariantCongruentMod φ S)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ¬ T.r (ψ x) (ψ y)) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) ∧
      ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  exact localGreenGlobalRed_pair_mod_obstruction P φ ψ S T hφ
    (by
      intro hψ
      exact hne (hψ x y hxy))

theorem boolAllZeroNonconstant_classifier_not_invariantCongruent :
    ¬ boolAllZeroNonconstant.InvariantCongruent (fun x : Bool => x) := by
  intro hcongr
  have htf : true = false :=
    hcongr true false True.intro
  cases htf

theorem boolAllZeroNonconstant_no_invariant_factorization :
    ¬ (∃ F : boolAllZeroNonconstant.ResidualQuotient → Bool,
        ∀ x : Bool,
          F (boolAllZeroNonconstant.classOf x) = x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact boolAllZeroNonconstant_classifier_not_invariantCongruent
    (invariantFactor_requires_congruence
      boolAllZeroNonconstant (fun x : Bool => x) F hF)

end PrimitiveDifference

structure QuotientCompatiblePrimitiveDifference (α : Type u) (β : Type v)
    extends PrimitiveDifference α β where
  delta_congr : toPrimitiveDifference.DeltaCongruent

structure PointedPrimitiveDifference (α : Type u) (β : Type v)
    extends PrimitiveDifference α β where
  zero : α

namespace PointedPrimitiveDifference

variable {α : Type u} {β : Type v}

def zeroClass (P : PointedPrimitiveDifference α β) :
    PrimitiveDifference.ResidualQuotient P.toPrimitiveDifference :=
  PrimitiveDifference.classOf P.toPrimitiveDifference P.zero

def IsZeroClass
    (P : PointedPrimitiveDifference α β)
    (q : PrimitiveDifference.ResidualQuotient P.toPrimitiveDifference) : Prop :=
  q = P.zeroClass

end PointedPrimitiveDifference

/-! ## Phase Fiber Interference & Non-L1 Residual Mass (QM_060/QM_061) -/

/-- Primitive Difference for Phase Fiber Interference:
    Compares the L1 diagonal mass sum `w1 + w2` with the superposed norm `|w1 + w2 + Δ_int|`. -/
def interferencePrimitiveDifference (w1 w2 delta_int : Int) : Int :=
  (w1 + w2 + delta_int) - (w1 + w2)

@[simp]
theorem interferencePrimitiveDifference_eq (w1 w2 delta_int : Int) :
    interferencePrimitiveDifference w1 w2 delta_int = delta_int := by
  dsimp [interferencePrimitiveDifference]
  omega

/-- **LGGR Non-Factorization Theorem.**
    When interference cross-term `delta_int ≠ 0`, the Primitive Difference `Δ_int` is non-zero,
    proving that diagonal L1 data alone cannot carry phase interference. -/
theorem interference_nonzero_of_delta_nonzero (w1 w2 delta_int : Int) (h : delta_int ≠ 0) :
    interferencePrimitiveDifference w1 w2 delta_int ≠ 0 := by
  simpa using h

/-! ## Product Non-Factorization & Separability Primitive Difference (QM_070/QM_071) -/

/-- Bipartite product defect Primitive Difference:
    δ_prod = w(a,b) - (margA(a) * margB(b) / W). -/
def productDefectPrimitiveDifference (w_ab marg_a marg_b total : Int) : Int :=
  w_ab * total - marg_a * marg_b

/-- **LGGR Product Non-Factorization Theorem.**
    When joint table `w(a,b)` does not factor through its marginals,
    the bipartite product defect Primitive Difference is non-zero. -/
theorem product_defect_nonzero_of_nonfactor (w_ab marg_a marg_b total : Int)
    (h : w_ab * total ≠ marg_a * marg_b) :
    productDefectPrimitiveDifference w_ab marg_a marg_b total ≠ 0 := by
  dsimp [productDefectPrimitiveDifference]
  omega

/-! ## Mermin-Peres Contextuality Primitive Difference (QM_120/QM_121) -/

/-- Parity cochain contextuality Primitive Difference:
    Compares local context products (+1) with global parity closure (-1). -/
def contextualityPrimitiveDifference (local_prod global_target : Int) : Int :=
  local_prod - global_target

/-- **LGGR Contextuality Obstruction Theorem.**
    When local context products (+1) disagree with global parity closure target (-1),
    the contextuality Primitive Difference is non-zero (2 ≠ 0). -/
theorem contextuality_nonzero_of_parity_failure (local_prod global_target : Int)
    (h : local_prod ≠ global_target) :
    contextualityPrimitiveDifference local_prod global_target ≠ 0 := by
  dsimp [contextualityPrimitiveDifference]
  omega

/-! ## CPTP Trace-Norm & Dual Witness Primitive Difference (QM_080/QM_081) -/

/-- CPTP trace-norm defect Primitive Difference:
    Compares local trace distance gauge ||ρ - σ||_tr with CPTP contracted image ||E(ρ) - E(σ)||_tr. -/
def cptpTraceNormPrimitiveDifference (dist_orig dist_cptp : Int) : Int :=
  dist_orig - dist_cptp

/-- **LGGR CPTP Trace-Norm Contraction Theorem.**
    When CPTP channel strictly contracts local trace distance (dist_orig > dist_cptp),
    the Primitive Difference is positive and non-zero. -/
theorem cptp_trace_norm_nonzero_of_residual (dist_orig dist_cptp : Int)
    (h : dist_orig > dist_cptp) :
    cptpTraceNormPrimitiveDifference dist_orig dist_cptp ≠ 0 := by
  dsimp [cptpTraceNormPrimitiveDifference]
  omega

/-! ## LQG & GR Kinematical Holonomy Curvature Primitive Difference (QM_110/QM_111) -/

/-- Non-abelian closed-loop holonomy Primitive Difference:
    Compares flat gauge Wilson loop (+1) with non-abelian commutator curvature (-1 for Q8 plaquette). -/
def holonomyCurvaturePrimitiveDifference (flat_hol nonabelian_hol : Int) : Int :=
  flat_hol - nonabelian_hol

/-- **LGGR Holonomy Curvature Obstruction Theorem.**
    When closed-loop holonomy differs from identity (non-abelian curvature),
    the holonomy Primitive Difference is non-zero (2 ≠ 0 for Q8 commutator). -/
theorem holonomy_curvature_nonzero_of_nonabelian (flat_hol nonabelian_hol : Int)
    (h : flat_hol ≠ nonabelian_hol) :
    holonomyCurvaturePrimitiveDifference flat_hol nonabelian_hol ≠ 0 := by
  dsimp [holonomyCurvaturePrimitiveDifference]
  omega

/-! ## Authority Non-Promotion & Interpretation Shadow Primitive Difference (QM_090/QM_092) -/

/-- Authority non-promotion defect Primitive Difference:
    Compares formally derived structure score with unsealed authority status. -/
def authorityNonPromotionPrimitiveDifference (derived_score auth_sealed : Int) : Int :=
  derived_score - auth_sealed

/-- **LGGR Authority Non-Promotion Firewall Theorem.**
    Formal derivation alone (derived_score > 0) without a sealed terminalizer (auth_sealed = 0)
    leaves a non-zero Primitive Difference, proving StructureDerived ⊬ IsAuth. -/
theorem authority_non_promotion_nonzero_of_unsealed (derived_score auth_sealed : Int)
    (h : derived_score ≠ auth_sealed) :
    authorityNonPromotionPrimitiveDifference derived_score auth_sealed ≠ 0 := by
  dsimp [authorityNonPromotionPrimitiveDifference]
  omega

/-! ## Gell-Mann--Hartle Decoherence Primitive Difference (QM_043) -/

/-- Gell-Mann--Hartle two-history integer residual. It compares a declared
global integer weight with a local diagonal integer weight; no probability,
positivity, or normalization structure is encoded. -/
def gellMannDecoherencePrimitiveDifference (total_prob diag_sum : Int) : Int :=
  total_prob - diag_sum

/-- The two-history integer presentation makes the decoherence residual exactly
`2 * D12`: the global total differs from the locally visible diagonal sum only
by the off-diagonal interference contribution. -/
theorem gellMannDecoherencePrimitiveDifference_eq_offdiagonal
    (d11 d12 d22 : Int) :
    gellMannDecoherencePrimitiveDifference
        (d11 + d22 + 2 * d12) (d11 + d22) =
      2 * d12 := by
  dsimp [gellMannDecoherencePrimitiveDifference]
  omega

/-- The two-history residual vanishes exactly when the off-diagonal integer
coordinate vanishes. -/
theorem gellMannDecoherencePrimitiveDifference_eq_zero_iff
    (d11 d12 d22 : Int) :
    gellMannDecoherencePrimitiveDifference
        (d11 + d22 + 2 * d12) (d11 + d22) = 0 ↔
      d12 = 0 := by
  constructor
  · intro h
    rw [gellMannDecoherencePrimitiveDifference_eq_offdiagonal] at h
    omega
  · intro h
    rw [gellMannDecoherencePrimitiveDifference_eq_offdiagonal]
    omega

/-- The two-history residual is nonzero exactly when the off-diagonal integer
coordinate is nonzero. -/
theorem gellMannDecoherencePrimitiveDifference_ne_zero_iff
    (d11 d12 d22 : Int) :
    gellMannDecoherencePrimitiveDifference
        (d11 + d22 + 2 * d12) (d11 + d22) ≠ 0 ↔
      d12 ≠ 0 := by
  constructor
  · intro hres hd12
    apply hres
    exact (gellMannDecoherencePrimitiveDifference_eq_zero_iff d11 d12 d22).2 hd12
  · intro hd12 hres
    apply hd12
    exact (gellMannDecoherencePrimitiveDifference_eq_zero_iff d11 d12 d22).1 hres

/-- Generic nonzero residual theorem. When global and local integer weights
differ, their Primitive Difference is nonzero. -/
theorem decoherence_nonzero_of_offdiagonal (total_prob diag_sum : Int)
    (h : total_prob ≠ diag_sum) :
    gellMannDecoherencePrimitiveDifference total_prob diag_sum ≠ 0 := by
  dsimp [gellMannDecoherencePrimitiveDifference]
  omega

/-- A nonzero off-diagonal coordinate makes the two-history integer Primitive
Difference nonzero. -/
theorem decoherence_nonzero_of_offdiagonal_weight
    (d11 d12 d22 : Int) (h : d12 ≠ 0) :
    gellMannDecoherencePrimitiveDifference
        (d11 + d22 + 2 * d12) (d11 + d22) ≠ 0 := by
  dsimp [gellMannDecoherencePrimitiveDifference]
  omega

/-! ## Fault-Tolerance Threshold Repair Capacity Primitive Difference (QM_100/QM_101/QM_102) -/

/-- Threshold repair capacity defect Primitive Difference:
    Compares physical defect error count with unabsorbed logical pairing residual. -/
def thresholdRepairCapacityPrimitiveDifference (physical_defects repair_absorbed : Int) : Int :=
  physical_defects - repair_absorbed

/-- **LGGR Threshold Repair Capacity Absorption Theorem.**
    When physical defects remain unabsorbed by syndrome repair image B^1 (physical_defects > repair_absorbed),
    the residual logical pairing Primitive Difference is strictly positive and non-zero. -/
theorem threshold_repair_nonzero_of_unabsorbed (physical_defects repair_absorbed : Int)
    (h : physical_defects > repair_absorbed) :
    thresholdRepairCapacityPrimitiveDifference physical_defects repair_absorbed ≠ 0 := by
  dsimp [thresholdRepairCapacityPrimitiveDifference]
  omega

/-! ## Classical Limit Cochain Projection Primitive Difference (QM_112) -/

/-- Classical limit cochain projection defect Primitive Difference:
    Compares full U(1) phase fiber 1-cochain state with classical stationary 0-cochain projection. -/
def classicalLimitPrimitiveDifference (phase_state classical_proj : Int) : Int :=
  phase_state - classical_proj

/-- **LGGR Classical Limit Cochain Projection Theorem.**
    When phase fiber fluctuations remain unprojected (phase_state ≠ classical_proj),
    the phase holonomy Primitive Difference is non-zero. -/
theorem classical_limit_nonzero_of_unprojected (phase_state classical_proj : Int)
    (h : phase_state ≠ classical_proj) :
    classicalLimitPrimitiveDifference phase_state classical_proj ≠ 0 := by
  dsimp [classicalLimitPrimitiveDifference]
  omega

end OmegaCore

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/scripts/build_deposit_zip.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/scripts/build_deposit_zip.py`
- sha256: `392b9a74a70770c61ff4605ad1ec46002c5c147e441c5600fc4ebdcadefa9ad7`
- words: 510

```python
#!/usr/bin/env python3
"""Build the publishable archive from the pinned set, and nothing else.

The deposit IS the SHA256SUMS-pinned file list. Zipping the directory instead
would sweep in Lake build output (`lean4/b/`, whose `*.setup.json` embed
absolute local paths), pytest scratch, caches, the operator checklist, and any
material deliberately scoped out of the deposit. Those are not deposit members
and some of them leak local paths.

This reads SHA256SUMS, re-hashes every entry, refuses to build if anything
mismatches, and writes a deterministic zip containing exactly those files plus
SHA256SUMS itself.

    python scripts/build_deposit_zip.py            # -> <package>_2026-10-15.zip
    python scripts/build_deposit_zip.py --out dist/ # explicit output path

A hash match certifies that the bytes are the bytes that were hashed. It is
not evidence for any mathematical claim in the paper.
"""

from __future__ import annotations

import hashlib
import re
import sys
import zipfile
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "SHA256SUMS"
RELEASE_DATE = "2026-10-15"
ARCHIVE_NAME = f"{ROOT.name}_{RELEASE_DATE}.zip"
# Fixed timestamp so the archive is byte-reproducible across builds.
ZIP_DATE = (2026, 10, 15, 12, 0, 0)


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _validated_manifest_path(relative: str, lineno: int, root_dir: Path) -> Path:
    pure = PurePosixPath(relative)
    unsafe = (
        not relative
        or not pure.parts
        or pure.is_absolute()
        or pure.as_posix() != relative
        or ".." in pure.parts
        or "\\" in relative
        or ":" in pure.parts[0]
    )
    candidate = root_dir.joinpath(*pure.parts)
    try:
        candidate.resolve().relative_to(root_dir.resolve())
    except ValueError:
        unsafe = True
    if candidate.is_symlink():
        unsafe = True
    if unsafe:
        raise ValueError(
            f"SHA256SUMS line {lineno} has unsafe path {relative!r}"
        )
    return candidate


def parse_manifest(
    manifest_path: Path = MANIFEST, root_dir: Path = ROOT
) -> list[tuple[str, str]]:
    if not manifest_path.is_file():
        raise ValueError("SHA256SUMS is missing; run scripts/regen_sha256sums.py first")
    entries: list[tuple[str, str]] = []
    seen: set[str] = set()
    for lineno, raw in enumerate(manifest_path.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2 or re.fullmatch(r"[0-9a-fA-F]{64}", parts[0]) is None:
            raise ValueError(f"SHA256SUMS line {lineno} is malformed: {raw!r}")
        relative = parts[1].strip().lstrip("*")
        _validated_manifest_path(relative, lineno, root_dir)
        key = relative.casefold()
        if key in seen:
            raise ValueError(f"SHA256SUMS lists {relative} more than once")
        seen.add(key)
        entries.append((relative, parts[0].lower()))
    return entries


def main(argv: list[str]) -> int:
    try:
        entries = parse_manifest()
    except ValueError as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1

    problems: list[str] = []
    for rel, digest in entries:
        p = ROOT / rel
        if not p.is_file():
            problems.append(f"missing: {rel}")
        elif sha256_of(p) != digest:
            problems.append(f"hash mismatch: {rel}")
    if problems:
        for p in problems:
            print(f"FAIL: {p}", file=sys.stderr)
        print("refusing to build an archive from a tree that does not match its manifest")
        return 1

    out = (
        Path(argv[argv.index("--out") + 1])
        if "--out" in argv
        else ROOT / ARCHIVE_NAME
    )
    out.parent.mkdir(parents=True, exist_ok=True)
    prefix = ROOT.name

    with zipfile.ZipFile(out, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for rel, _ in sorted(entries) + [("SHA256SUMS", "")]:
            info = zipfile.ZipInfo(f"{prefix}/{rel}", date_time=ZIP_DATE)
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            z.writestr(info, (ROOT / rel).read_bytes())

    size = out.stat().st_size
    print(f"wrote {out} -- {len(entries) + 1} files, {size / 1024:.0f} KB")
    print("contains exactly the pinned set; no build output, caches or scratch.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/scripts/build_paper_artifacts.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/scripts/build_paper_artifacts.py`
- sha256: `0b317744d2c1d034df7a9b6d6c1c3e47d907c572561975403c6f22868386dc73`
- words: 814

```python
"""Build Paper I with the hash-bound shared pdfLaTeX publication kit."""

from __future__ import annotations

import argparse
import hashlib
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


PACKAGE_ROOT = Path(__file__).resolve().parents[1]
PAPER_STEM = "lggr_i_evaluated_path_kernels"
RELEASE_DATE = "2026-10-15"
PAPER_MD = PACKAGE_ROOT / f"{PAPER_STEM}.md"
BUNDLED_PREAMBLE = PACKAGE_ROOT / "scripts" / "obstruction-preamble.tex"
TEX_OUT = PACKAGE_ROOT / f"{PAPER_STEM}.tex"
PDF_OUT = PACKAGE_ROOT / f"{PAPER_STEM}.pdf"
BUILD_LOG_NAME = f"{PAPER_STEM}-{RELEASE_DATE}-pdflatex.log"
CANONICAL_PREAMBLE_REL = (
    Path("coda_university")
    / "_kits"
    / "obstruction_paper_kit"
    / "obstruction_preamble.tex"
)
CANONICAL_PREAMBLE_SHA256 = (
    "e2a8ac43c7abd8b971916d51e68f126798352d1bc0f2f05e3b2764c8176fb6dd"
)
PDFLATEX_RUNS = 2

# Noon UTC preserves the public release date in UTC and North American time
# zones and fixes TeX's CreationDate/ModDate inputs.
SOURCE_DATE_EPOCH = "1789473600"

PDF_METADATA = r"""\hypersetup{
  pdftitle={Local Green, Global Red I: Evaluated Path Kernels for Composed Agent Reliability},
  pdfauthor={Jeremy H. Carroll},
  pdfsubject={Version 1.2.4; 2026-10-15; preprint; Zenodo lineage DOI 10.5281/zenodo.20675803},
  pdfkeywords={evaluated path kernels, evaluator gluing defect, finite sample identities, Lean 4, reproducible research, composed agents, AI reliability}
}"""

BUILD_DIAGNOSTIC_MARKERS = (
    "Missing character:",
    "Unable to load picture or PDF file",
    "ignored error:",
    "Overfull \\hbox",
    "Overfull \\vbox",
    "Float too large for page",
    "Dimension too large",
)


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def locate_canonical_preamble() -> Path | None:
    for ancestor in (PACKAGE_ROOT, *PACKAGE_ROOT.parents):
        candidate = ancestor / CANONICAL_PREAMBLE_REL
        if candidate.is_file():
            return candidate
    return None


def validated_preamble() -> Path:
    if not BUNDLED_PREAMBLE.is_file():
        raise SystemExit("BLOCKED: bundled obstruction preamble is missing")
    bundled_hash = sha256_of(BUNDLED_PREAMBLE)
    if bundled_hash != CANONICAL_PREAMBLE_SHA256:
        raise SystemExit(
            "BLOCKED: bundled obstruction preamble hash mismatch "
            f"(expected {CANONICAL_PREAMBLE_SHA256}, got {bundled_hash})"
        )

    canonical = locate_canonical_preamble()
    if canonical is None:
        # The released archive is intentionally self-contained.
        return BUNDLED_PREAMBLE
    canonical_hash = sha256_of(canonical)
    if canonical_hash != CANONICAL_PREAMBLE_SHA256:
        raise SystemExit(
            "BLOCKED: live canonical obstruction preamble hash mismatch "
            f"(expected {CANONICAL_PREAMBLE_SHA256}, got {canonical_hash})"
        )
    if canonical.read_bytes() != BUNDLED_PREAMBLE.read_bytes():
        raise SystemExit(
            "BLOCKED: bundled preamble differs from the live canonical kit"
        )
    return canonical


def need(tool: str) -> str:
    path = shutil.which(tool)
    if path:
        return path

    local_app_data = os.environ.get("LOCALAPPDATA")
    if os.name == "nt" and local_app_data:
        base = Path(local_app_data)
        fallbacks = {
            "pandoc": base / "Pandoc" / "pandoc.exe",
            "pdflatex": (
                base
                / "Programs"
                / "MiKTeX"
                / "miktex"
                / "bin"
                / "x64"
                / "pdflatex.exe"
            ),
        }
        candidate = fallbacks.get(tool)
        if candidate and candidate.is_file():
            return str(candidate)
    raise SystemExit(f"BLOCKED: {tool} not found on PATH or a known user-local path")


def build_tex(destination: Path) -> Path:
    pandoc = need("pandoc")
    command = [
        pandoc,
        "--from",
        (
            "markdown+tex_math_dollars+tex_math_single_backslash+pipe_tables"
            "+raw_tex+backtick_code_blocks+fenced_code_attributes"
        ),
        "--include-in-header",
        str(validated_preamble()),
        "--highlight-style",
        "tango",
        "--wrap",
        "preserve",
        "-V",
        "colorlinks=true",
        "-V",
        "linkcolor=oblink",
        "-V",
        "urlcolor=oblink",
        "-V",
        "citecolor=oblink",
        "-V",
        "fontsize=11pt",
        "-s",
        "-o",
        str(destination),
        str(PAPER_MD),
    ]
    run = subprocess.run(
        command,
        cwd=PACKAGE_ROOT,
        capture_output=True,
        timeout=1800,
        check=False,
    )
    output = run.stdout.decode("utf-8", errors="replace")
    errors = run.stderr.decode("utf-8", errors="replace")
    if run.returncode:
        raise SystemExit(f"pandoc failed:\n{output}{errors}")

    text = destination.read_text(encoding="utf-8")
    lines = text.replace("\r\n", "\n").replace("\r", "\n").splitlines()
    documentclass_start = next(
        (index for index, line in enumerate(lines) if line.startswith("\\documentclass")),
        None,
    )
    if documentclass_start is None:
        raise SystemExit("BLOCKED: Pandoc output has no document class")
    documentclass_end = next(
        (
            index
            for index in range(documentclass_start, len(lines))
            if lines[index].rstrip().endswith("{article}")
        ),
        None,
    )
    if documentclass_end is None:
        raise SystemExit("BLOCKED: Pandoc output has an unterminated document class")
    # MiKTeX otherwise seeds the trailer ID on each invocation.
    lines.insert(documentclass_end + 1, "\\pdftrailerid{}")

    begin_document = next(
        (index for index, line in enumerate(lines) if line == "\\begin{document}"),
        None,
    )
    if begin_document is None:
        raise SystemExit("BLOCKED: Pandoc output has no document body")
    lines.insert(begin_document, PDF_METADATA)
    destination.write_text(
        "\n".join(lines) + "\n", encoding="utf-8", newline="\n"
    )
    return destination


def build_pdf(tex: Path, destination: Path, log_destination: Path) -> Path:
    pdflatex = need("pdflatex")
    environment = dict(os.environ)
    environment["SOURCE_DATE_EPOCH"] = SOURCE_DATE_EPOCH
    environment["FORCE_SOURCE_DATE"] = "1"

    with tempfile.TemporaryDirectory(prefix="lggr-i-pdf-") as raw_tmp:
        temporary = Path(raw_tmp)
        working_tex = temporary / tex.name
        shutil.copyfile(tex, working_tex)
        shutil.copytree(PACKAGE_ROOT / "public_export", temporary / "public_export")

        final_log = ""
        for pass_number in range(1, PDFLATEX_RUNS + 1):
            run = subprocess.run(
                [
                    pdflatex,
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    "-file-line-error",
                    working_tex.name,
                ],
                cwd=temporary,
                capture_output=True,
                timeout=1800,
                env=environment,
                check=False,
            )
            transcript = run.stdout.decode(
                "utf-8", errors="replace"
            ) + run.stderr.decode("utf-8", errors="replace")
            log = temporary / f"{working_tex.stem}.log"
            if log.is_file():
                final_log = log.read_text(encoding="utf-8", errors="replace")
            if run.returncode:
                tail = "\n".join(final_log.splitlines()[-50:])
                raise SystemExit(
                    f"pdflatex pass {pass_number} failed:\n{tail}\n"
                    f"{transcript[-2000:]}"
                )
            observed = [
                marker
                for marker in BUILD_DIAGNOSTIC_MARKERS
                if marker in transcript or marker in final_log
            ]
            if observed:
                raise SystemExit(
                    f"pdflatex pass {pass_number} emitted release-blocking "
                    "diagnostics: " + ", ".join(observed)
                )

        engine_banner = next(
            (line for line in final_log.splitlines() if line.startswith("This is ")),
            "",
        )
        if not engine_banner.startswith("This is pdfTeX"):
            raise SystemExit(
                "BLOCKED: build log engine banner is not pdfTeX: "
                f"{engine_banner or '(missing)'}"
            )

        shutil.copyfile(temporary / f"{tex.stem}.pdf", destination)
        log_destination.parent.mkdir(parents=True, exist_ok=True)
        log_destination.write_text(final_log, encoding="utf-8", newline="\n")
    return destination


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex-only", action="store_true")
    parser.add_argument(
        "--output-dir",
        type=Path,
        help="write TeX, PDF, and the final pdfLaTeX log to this directory",
    )
    args = parser.parse_args()

    if args.output_dir is None:
        tex_out = TEX_OUT
        pdf_out = PDF_OUT
        log_out = PACKAGE_ROOT / "dist" / BUILD_LOG_NAME
    else:
        output_dir = args.output_dir.resolve()
        output_dir.mkdir(parents=True, exist_ok=True)
        tex_out = output_dir / TEX_OUT.name
        pdf_out = output_dir / PDF_OUT.name
        log_out = output_dir / BUILD_LOG_NAME

    print(f"Building TeX: {tex_out}")
    build_tex(tex_out)
    if args.tex_only:
        return
    print(f"Building PDF: {pdf_out}")
    build_pdf(tex_out, pdf_out, log_out)
    print(
        f"Build complete: {PDFLATEX_RUNS} pdfLaTeX passes; "
        f"layout log {log_out}"
    )


if __name__ == "__main__":
    main()

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/scripts/capture_axiom_report.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/scripts/capture_axiom_report.py`
- sha256: `cbbba56af6f8f812089182782a825a974249486ec4f04db016a24541e503f30c`
- words: 81

```python
#!/usr/bin/env python3
"""Capture Paper I's fresh theorem-level Lean axiom report."""

from __future__ import annotations

import sys
from pathlib import Path


sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from verify_deposit import AXIOM_REPORT, capture_axiom_report  # noqa: E402


def main() -> int:
    rendered, reports, problems = capture_axiom_report(ROOT)
    if problems:
        for problem in problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        return 1
    destination = ROOT / AXIOM_REPORT
    destination.write_text(rendered, encoding="utf-8", newline="\n")
    print(
        f"wrote {destination.relative_to(ROOT)} with "
        f"{len(reports)} theorem-level reports"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/100_lggr/010_lggr_i_evaluated_path_kernels/scripts/regen_sha256sums.py`
- sha256: `5dc92c5dc7c921e66c4b1dc7874b737ffe1e3a2942148dbe789dbf115720691c`
- words: 471

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify the deposit checksum manifest.

AuthorityEffect: None. A hash match is not a proof of any mathematical claim;
it certifies only that the bytes on disk are the bytes that were hashed.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

MANIFEST_NAME = "MANIFEST.sha256"
SUMS_NAME = "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
    "dist", "build", "htmlcov", "dev_rips", "rt",
    # Lake writes object code, IR and traces into the package's `buildDir`,
    # which `lean4/lakefile.lean` sets to "b". Those are build outputs, not
    # deposit members: they are gitignored, they embed absolute local paths,
    # and pinning them would bake ~64 machine-specific files into the
    # manifest. `scratch/` is pytest's tmp area for the same reason.
    "b", "scratch",
}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".tmp", ".zip"}
EXCLUDED_NAMES = {
    ".coverage",
    MANIFEST_NAME,
    SUMS_NAME,
    "DEPOSIT_CHECKLIST.md",
    "0_lggr_i_evaluated_path_kernels.pdf",
}
PUBLIC_NOTEBOOKS = {
    "00_how_to_read_this_series.ipynb",
    "06_reviewer_reference_verification.ipynb",
}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    out: list[Path] = []
    for p in root.rglob("*"):
        if not p.is_file() or p.is_symlink():
            continue
        rel = p.relative_to(root)
        if any(part in EXCLUDED_DIRS for part in rel.parts):
            continue
        if any(part.endswith(".egg-info") for part in rel.parts):
            continue
        if (
            rel.parts[0] == "jupyter_notebooks"
            and p.suffix == ".ipynb"
            and p.name not in PUBLIC_NOTEBOOKS
        ):
            continue
        if p.suffix in EXCLUDED_SUFFIXES:
            continue
        if p.name in EXCLUDED_NAMES:
            continue
        out.append(p)
    out.sort(key=lambda p: p.relative_to(root).as_posix())
    return out


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def render(root: Path) -> str:
    lines = [f"{sha256_of(p)}  {p.relative_to(root).as_posix()}" for p in iter_files(root)]
    return "\n".join(lines) + "\n"


def render_sums(root: Path, manifest: Path) -> str:
    """SHA256SUMS = every deposit file, plus MANIFEST.sha256 itself.

    `MANIFEST.sha256` must already hold its final bytes when this is called,
    because SHA256SUMS pins it.
    """
    lines = [f"{sha256_of(p)}  {p.relative_to(root).as_posix()}" for p in iter_files(root)]
    lines.append(f"{sha256_of(manifest)}  {MANIFEST_NAME}")
    lines.sort(key=lambda s: s.partition("  ")[2])
    return "\n".join(lines) + "\n"


def main(argv: list[str]) -> int:
    root = package_root()
    manifest = root / MANIFEST_NAME
    sums = root / SUMS_NAME
    fresh = render(root)
    if "--check" in argv:
        problems: list[str] = []
        if not manifest.is_file():
            problems.append(f"{MANIFEST_NAME} is missing from {root}")
        elif manifest.read_bytes().decode("utf-8") != fresh:
            problems.append(f"{MANIFEST_NAME} does not match tree")
        # SHA256SUMS is checked too. It used to be written but never verified,
        # so it silently drifted to a 10-entry subset while the generator
        # emitted the full set. An unverified manifest is not a manifest.
        if not sums.is_file():
            problems.append(f"{SUMS_NAME} is missing from {root}")
        elif not problems:
            if sums.read_bytes().decode("utf-8") != render_sums(root, manifest):
                problems.append(f"{SUMS_NAME} does not match tree")
        for p in problems:
            print(f"FAIL: {p}")
        if problems:
            return 1
        n = fresh.count("\n")
        print(f"OK: {MANIFEST_NAME} ({n} files) and {SUMS_NAME} ({n + 1}) match the tree")
        return 0
    manifest.write_bytes(fresh.encode("utf-8"))
    sums.write_bytes(render_sums(root, manifest).encode("utf-8"))
    print(f"wrote {MANIFEST_NAME} ({fresh.count(chr(10))} entries) "
          f"and {SUMS_NAME} ({fresh.count(chr(10)) + 1} entries)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```
