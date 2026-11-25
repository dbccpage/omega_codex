# code bundle for atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing

Part 1. Unique sources: 14.

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/verify_deposit.py.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/verify_deposit.py`
- sha256: `d79f308f522311a016584dbe559932e01bc40084c32e2d1bb7629b416bf20dbd`
- words: 2489

```python
#!/usr/bin/env python3
"""Verify the pinned Paper VI public package and optionally replay Lean."""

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
SUMS = ROOT / "SHA256SUMS"
PAPER_STEM = "lggr_vi_nonlinear_aggregation_and_adjoint_probing"
RELEASE_DATE = "2026-10-15"
ARCHIVE_NAME = f"{PAPER_STEM}_{RELEASE_DATE}.zip"
AXIOM_REPORT = "lean4/AXIOM_REPORT.txt"
PRODUCTION_MODULES = ("lggr_vi_core.py", "generate_figures.py")
COVERAGE_THRESHOLD = 95.0
IGNORED_DIR_NAMES = {
    "__pycache__",
    ".pytest_cache",
    ".lake",
    ".venv",
    "venv",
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
    "legacy_omnibus",
}
IGNORED_FILE_NAMES = {"SHA256SUMS", ".coverage", "DEPOSIT_CHECKLIST.md"}
IGNORED_FILE_SUFFIXES = {".zip"}
PUBLIC_NOTEBOOKS = {
    "01_observation_blind_spots.ipynb",
    "02_adjoint_probes_and_falsifiers.ipynb",
}
REQUIRED_FILES = (
    ".gitignore",
    "LICENSE",
    "LICENSE-CODE",
    "MANIFEST.sha256",
    "README.md",
    "code/generate_figures.py",
    "code/lggr_vi_core.py",
    "code/tests/test_figures.py",
    "code/tests/test_lggr_vi_core.py",
    "code/tests/test_notebooks.py",
    "code/tests/test_release_surface.py",
    "docs/claim_code_map.yaml",
    "docs/descriptions.md",
    "docs/lean_claim_map.md",
    "docs/mutation_audit.md",
    "docs/quick_start.md",
    "figures/figure_1_kernel_and_adjoint.pdf",
    "figures/figure_1_kernel_and_adjoint.png",
    "figures/figure_2_sign_probe_error.pdf",
    "figures/figure_2_sign_probe_error.png",
    "jupyter_notebooks/01_observation_blind_spots.ipynb",
    "jupyter_notebooks/02_adjoint_probes_and_falsifiers.ipynb",
    "lean4/Core.lean",
    AXIOM_REPORT,
    "lean4/check_axioms.lean",
    "lean4/lake-manifest.json",
    "lean4/lakefile.lean",
    "lean4/lean-toolchain",
    "lggr_vi_nonlinear_aggregation_and_adjoint_probing.md",
    "lggr_vi_nonlinear_aggregation_and_adjoint_probing.pdf",
    "lggr_vi_nonlinear_aggregation_and_adjoint_probing.tex",
    "lggr_vi_nonlinear_aggregation_and_adjoint_probing_change_log.md",
    "lggr_vi_nonlinear_aggregation_and_adjoint_probing_claim_ledger.md",
    "pyproject.toml",
    "scripts/build_deposit_zip.py",
    "scripts/build_paper_artifacts.py",
    "scripts/capture_axiom_report.py",
    "scripts/obstruction-preamble.tex",
    "scripts/regen_sha256sums.py",
    "uv.lock",
    "verify_deposit.py",
    "zenodo_metadata.json",
)
AXIOM_WHITELIST = frozenset({"propext", "Classical.choice", "Quot.sound"})
EXPECTED_AXIOM_DECLARATIONS = (
    "LGGRVI.postprocessing_invariance",
    "LGGRVI.zero_preserving_accepts_hidden",
    "LGGRVI.gram_zero_iff_hidden",
    "LGGRVI.detectable_has_nonzero_gram",
    "LGGRVI.gram_kernel_iff",
    "LGGRVI.gram_detectable_iff",
    "LGGRVI.centered_directional_identity",
    "LGGRVI.sign_cube_recovers",
)
EXPECTED_AXIOM_REPORTS = len(EXPECTED_AXIOM_DECLARATIONS)
EXPECTED_SHARED_PREAMBLE_SHA256 = (
    "050ff13b2c82b6136fc4bbd9b2fc160fc0483ff7f96508277697b0316c584158"
)
CANONICAL_PREAMBLE_PARTS = (
    "coda_university",
    "_kits",
    "obstruction_paper_kit",
    "obstruction_preamble.tex",
)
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
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _validated_manifest_path(relative: str, line_number: int, root: Path) -> Path:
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
    candidate = root.joinpath(*pure.parts)
    try:
        candidate.resolve().relative_to(root.resolve())
    except ValueError:
        unsafe = True
    if candidate.is_symlink():
        unsafe = True
    if unsafe:
        raise ValueError(
            f"SHA256SUMS line {line_number} has unsafe path {relative!r}"
        )
    return candidate


def parse_manifest(
    manifest_path: Path = SUMS, root: Path = ROOT
) -> dict[str, str]:
    if not manifest_path.is_file():
        raise ValueError("SHA256SUMS is missing")
    entries: dict[str, str] = {}
    for line_number, raw in enumerate(
        manifest_path.read_text(encoding="utf-8").splitlines(), start=1
    ):
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2 or re.fullmatch(r"[0-9a-fA-F]{64}", parts[0]) is None:
            raise ValueError(f"SHA256SUMS line {line_number} is malformed: {raw!r}")
        relative = parts[1].strip().lstrip("*")
        _validated_manifest_path(relative, line_number, root)
        if relative.casefold() in {item.casefold() for item in entries}:
            raise ValueError(f"SHA256SUMS lists {relative} more than once")
        entries[relative] = parts[0].lower()
    return entries


def check_hashes(entries: dict[str, str], root_dir: Path = ROOT) -> list[str]:
    problems: list[str] = []
    for relative, expected in sorted(entries.items()):
        path = root_dir / relative
        if not path.is_file():
            problems.append(f"missing file listed in SHA256SUMS: {relative}")
        else:
            actual = sha256_of(path)
            if actual != expected:
                problems.append(
                    f"hash mismatch for {relative}: manifest {expected}, actual {actual}"
                )
    return problems


def sweep_unlisted(entries: dict[str, str], root_dir: Path = ROOT) -> list[str]:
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
        if path.name in IGNORED_FILE_NAMES or path.suffix in IGNORED_FILE_SUFFIXES:
            continue
        if relative not in entries:
            problems.append(f"file present but not listed in SHA256SUMS: {relative}")
    return problems


def check_required(entries: dict[str, str], root_dir: Path = ROOT) -> list[str]:
    problems: list[str] = []
    for required in REQUIRED_FILES:
        if required not in entries:
            problems.append(f"required file not pinned in SHA256SUMS: {required}")
        elif not (root_dir / required).is_file():
            problems.append(f"required file missing on disk: {required}")
    return problems


def find_canonical_preamble(root_dir: Path = ROOT) -> Path | None:
    """Find the live CODA kit when verifying from a source checkout."""

    for ancestor in (root_dir, *root_dir.parents):
        candidate = ancestor.joinpath(*CANONICAL_PREAMBLE_PARTS)
        if candidate.is_file():
            return candidate
    return None


def fenced_description(text: str, heading: str, language: str) -> str | None:
    pattern = (
        rf"^## {re.escape(heading)}\s*$.*?"
        rf"^``​`{re.escape(language)}\s*$\n(.*?)\n^``​`\s*$"
    )
    match = re.search(pattern, text, re.MULTILINE | re.DOTALL)
    return match.group(1) if match is not None else None


def check_description_contract(root_dir: Path = ROOT) -> list[str]:
    problems: list[str] = []
    description_path = root_dir / "docs" / "descriptions.md"
    metadata_path = root_dir / "zenodo_metadata.json"
    if not description_path.is_file() or not metadata_path.is_file():
        return ["description contract inputs are missing"]
    text = description_path.read_text(encoding="utf-8")
    primary = fenced_description(text, "Primary Description", "html")
    secondary = fenced_description(text, "Secondary Description", "text")
    if primary is None:
        problems.append("docs/descriptions.md lacks the canonical Primary Description HTML block")
    if secondary is None:
        problems.append("docs/descriptions.md lacks the canonical Secondary Description text block")
    try:
        metadata = json.loads(metadata_path.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, OSError) as error:
        problems.append(f"zenodo_metadata.json cannot be read: {error}")
    else:
        if primary is not None and metadata.get("description") != primary:
            problems.append(
                "zenodo_metadata.json.description does not match the canonical Primary Description"
            )
    return problems


def check_public_policy(
    entries: dict[str, str], root_dir: Path = ROOT
) -> list[str]:
    problems: list[str] = []
    notebooks = {
        PurePosixPath(relative).name
        for relative in entries
        if relative.startswith("jupyter_notebooks/") and relative.endswith(".ipynb")
    }
    if notebooks != PUBLIC_NOTEBOOKS:
        problems.append(
            f"public notebook set mismatch: expected {sorted(PUBLIC_NOTEBOOKS)}, "
            f"got {sorted(notebooks)}"
        )
    if any(relative.startswith("research/legacy_omnibus/") for relative in entries):
        problems.append("research/legacy_omnibus must not be pinned for public release")
    bundled = root_dir / "scripts" / "obstruction-preamble.tex"
    if not bundled.is_file():
        problems.append("bundled obstruction preamble is missing")
    elif sha256_of(bundled) != EXPECTED_SHARED_PREAMBLE_SHA256:
        problems.append("bundled obstruction preamble does not match the canonical hash")

    canonical = find_canonical_preamble(root_dir)
    if canonical is not None:
        if sha256_of(canonical) != EXPECTED_SHARED_PREAMBLE_SHA256:
            problems.append("live CODA obstruction preamble does not match the pinned hash")
        elif bundled.is_file() and canonical.read_bytes() != bundled.read_bytes():
            problems.append("bundled obstruction preamble differs from the live CODA kit")

    tex = root_dir / f"{PAPER_STEM}.tex"
    if bundled.is_file() and tex.is_file():
        bundled_text = bundled.read_text(encoding="utf-8").replace("\r\n", "\n")
        tex_text = tex.read_text(encoding="utf-8").replace("\r\n", "\n")
        if bundled_text.strip() not in tex_text:
            problems.append("generated TeX does not contain the bundled canonical preamble")
        if r"\setcounter{secnumdepth}{-\maxdimen}" not in tex_text:
            problems.append("generated TeX does not disable section numbering")

    producer = root_dir / "scripts" / "build_paper_artifacts.py"
    if producer.is_file():
        source = producer.read_text(encoding="utf-8").casefold()
        for forbidden in ("xelatex", "lualatex", "--number-sections"):
            if forbidden in source:
                problems.append(f"paper producer contains forbidden build option {forbidden}")

    problems.extend(check_description_contract(root_dir))
    return problems


def pytest_summary(output: str) -> str:
    """Return pytest's pass summary even when coverage prints after it."""

    lines = [line for line in output.splitlines() if line.strip()]
    for line in reversed(lines):
        if re.search(r"\b\d+ passed\b", line):
            return line
    return lines[-1] if lines else "(no pytest output)"


def coverage_percentages(
    report: dict[str, object], module_names: tuple[str, ...] = PRODUCTION_MODULES
) -> tuple[dict[str, tuple[float, float]], list[str]]:
    """Return independent line and branch percentages for every production module."""

    files = report.get("files")
    if not isinstance(files, dict):
        return {}, ["coverage JSON has no files mapping"]
    rates: dict[str, tuple[float, float]] = {}
    problems: list[str] = []
    for module_name in module_names:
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
        line_rate = 100.0 if statements == 0 else 100.0 * covered_lines / statements
        branch_rate = 100.0 if branches == 0 else 100.0 * covered_branches / branches
        rates[module_name] = (line_rate, branch_rate)
        if line_rate < COVERAGE_THRESHOLD:
            problems.append(
                f"{module_name} line coverage {line_rate:.2f}% is below "
                f"{COVERAGE_THRESHOLD:.2f}%"
            )
        if branch_rate < COVERAGE_THRESHOLD:
            problems.append(
                f"{module_name} branch coverage {branch_rate:.2f}% is below "
                f"{COVERAGE_THRESHOLD:.2f}%"
            )
    return rates, problems


def run_tests(
    root_dir: Path = ROOT,
) -> tuple[int, str, dict[str, tuple[float, float]], list[str]]:
    with tempfile.TemporaryDirectory(prefix="lggr-vi-pytest-") as raw_tmp:
        basetemp = Path(raw_tmp) / "pytest"
        coverage_json = Path(raw_tmp) / "coverage.json"
        environment = dict(os.environ)
        environment["COVERAGE_FILE"] = str(Path(raw_tmp) / ".coverage")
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
                str(basetemp),
                "--cov=lggr_vi_core",
                "--cov=generate_figures",
                "--cov-branch",
                "--cov-report=term",
                f"--cov-report=json:{coverage_json}",
                "--cov-fail-under=0",
            ],
            cwd=str(root_dir),
            capture_output=True,
            text=True,
            timeout=900,
            env=environment,
            check=False,
        )
        output = (process.stdout or "") + (process.stderr or "")
        summary = pytest_summary(output)
        if process.returncode != 0:
            print(output, file=sys.stderr)
            return process.returncode, summary, {}, ["pytest failed"]
        if not coverage_json.is_file():
            return 1, summary, {}, ["pytest did not emit coverage JSON"]
        try:
            coverage_report = json.loads(coverage_json.read_text(encoding="utf-8"))
        except json.JSONDecodeError as error:
            return 1, summary, {}, [f"coverage JSON is invalid: {error}"]
        rates, problems = coverage_percentages(coverage_report)
        return (1 if problems else 0), summary, rates, problems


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
            axiom_tail = line.partition("depends on axioms:")[2]
            while "]" not in axiom_tail and index + 1 < len(lines):
                index += 1
                continuation = lines[index].strip()
                chunks.append(continuation)
                axiom_tail += " " + continuation
            reports.append(" ".join(chunks))
        index += 1
    return reports


def _source_hashes(root: Path) -> dict[str, str]:
    return {
        path.relative_to(root).as_posix(): sha256_of(path)
        for path in root.rglob("*")
        if path.is_file()
        and not any(
            part in {".lake", "__pycache__", ".pytest_cache"}
            for part in path.relative_to(root).parts
        )
        and path.name != "AXIOM_REPORT.txt"
    }


def render_axiom_report(lean_dir: Path, reports: list[str]) -> str:
    """Render only deterministic source bindings and theorem-level results."""

    toolchain = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    lines = [
        "LGGR VI theorem-level axiom report",
        "Format: lggr-vi-axioms-v1",
        f"Toolchain: {toolchain}",
        f"Core.lean SHA-256: {sha256_of(lean_dir / 'Core.lean')}",
        f"check_axioms.lean SHA-256: {sha256_of(lean_dir / 'check_axioms.lean')}",
        "Build command: lake build",
        "Census command: lake env lean check_axioms.lean",
        "",
        "Reports:",
        *reports,
        "",
    ]
    return "\n".join(lines)


def capture_axiom_report(
    root_dir: Path = ROOT,
) -> tuple[str, list[str], list[str]]:
    """Build exact sources in a short path and return the normalized census."""

    problems: list[str] = []
    lean_dir = root_dir / "lean4"
    if shutil.which("lake") is None:
        return "", [], ["lake is not available on PATH"]

    for source in sorted(lean_dir.glob("*.lean")):
        match = re.search(r"\b(sorry|admit)\b", source.read_text(encoding="utf-8"))
        if match:
            problems.append(f"{source.name} contains {match.group(1)}")
    if problems:
        return "", [], problems

    ignored = shutil.ignore_patterns(
        ".lake", "__pycache__", ".pytest_cache", "AXIOM_REPORT.txt"
    )
    with tempfile.TemporaryDirectory(prefix="lggr-vi-lean-") as raw_tmp:
        replay = Path(raw_tmp) / "lean4"
        shutil.copytree(lean_dir, replay, ignore=ignored)
        if _source_hashes(lean_dir) != _source_hashes(replay):
            return "", [], ["short-path Lean replay does not match packaged inputs"]

        build = subprocess.run(
            ["lake", "build"],
            cwd=str(replay),
            capture_output=True,
            text=True,
            timeout=300,
            check=False,
        )
        if build.returncode != 0:
            print(build.stdout + build.stderr, file=sys.stderr)
            return "", [], ["lake build failed in the exact short-path replay"]

        census = subprocess.run(
            ["lake", "env", "lean", "check_axioms.lean"],
            cwd=str(replay),
            capture_output=True,
            text=True,
            timeout=300,
            check=False,
        )
        if census.returncode != 0:
            print(census.stdout + census.stderr, file=sys.stderr)
            return "", [], ["axiom census failed to elaborate"]
        reports = _group_axiom_reports(census.stdout + census.stderr)
        if len(reports) != EXPECTED_AXIOM_REPORTS:
            problems.append(
                f"expected {EXPECTED_AXIOM_REPORTS} axiom reports, got {len(reports)}"
            )
        for index, report in enumerate(reports):
            if index < len(EXPECTED_AXIOM_DECLARATIONS):
                expected_prefix = f"'{EXPECTED_AXIOM_DECLARATIONS[index]}' "
                if not report.startswith(expected_prefix):
                    problems.append(
                        "axiom report order/name mismatch: expected "
                        f"{EXPECTED_AXIOM_DECLARATIONS[index]}, got {report}"
                    )
            if "does not depend on any axioms" in report:
                continue
            match = re.search(r"depends on axioms:\s*\[([^]]*)]", report)
            if match is None:
                problems.append(f"could not parse axiom report: {report}")
                continue
            for name in (item.strip() for item in match.group(1).split(",")):
                if name not in AXIOM_WHITELIST:
                    problems.append(f"axiom outside whitelist: {name} in {report}")

    rendered = render_axiom_report(lean_dir, reports) if not problems else ""
    return rendered, reports, problems


def run_lean(root_dir: Path = ROOT) -> list[str]:
    report, reports, problems = capture_axiom_report(root_dir)
    report_path = root_dir / AXIOM_REPORT
    if not report_path.is_file():
        problems.append(f"bundled axiom report is missing: {AXIOM_REPORT}")
    elif report and report_path.read_text(encoding="utf-8") != report:
        problems.append("bundled axiom report is stale or non-deterministic")
    if not problems:
        print(
            f"lean: build clean, bundled report matches {len(reports)} theorems; "
            "all dependencies within "
            f"{sorted(AXIOM_WHITELIST)}"
        )
    return problems


def check_artifact_reproducibility(root_dir: Path = ROOT) -> list[str]:
    """Build TeX/PDF twice and compare both runs with committed artifacts."""

    problems: list[str] = []
    script = root_dir / "scripts" / "build_paper_artifacts.py"
    environment = dict(os.environ)
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    with tempfile.TemporaryDirectory(prefix="lggr-vi-artifacts-") as raw_tmp:
        outputs: list[Path] = []
        for label in ("first", "second"):
            destination = Path(raw_tmp) / label
            process = subprocess.run(
                [sys.executable, str(script), "--output-dir", str(destination)],
                cwd=str(root_dir),
                capture_output=True,
                text=True,
                timeout=1800,
                env=environment,
                check=False,
            )
            if process.returncode != 0:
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
            if "This is pdfTeX" not in log_text:
                problems.append("build log does not identify pdfTeX/pdfLaTeX")
            if "This is XeTeX" in log_text or "This is LuaTeX" in log_text:
                problems.append("build log identifies a forbidden TeX engine")
            for marker in BUILD_DIAGNOSTIC_MARKERS:
                if marker in log_text:
                    problems.append(f"build log contains release diagnostic: {marker}")

        if not problems:
            print(
                "artifacts: two pdfLaTeX builds reproduced committed TeX/PDF; "
                "logs have no clipping or overfull markers"
            )
    return problems


def check_archive_reproducibility(
    entries: dict[str, str], root_dir: Path = ROOT
) -> list[str]:
    """Build the dated archive twice and validate its exact member set."""

    problems: list[str] = []
    script = root_dir / "scripts" / "build_deposit_zip.py"
    source = script.read_text(encoding="utf-8")
    if f'RELEASE_DATE = "{RELEASE_DATE}"' not in source:
        problems.append("archive producer does not bind the release date")
    if 'ARCHIVE_NAME = f"{ROOT.name}_{RELEASE_DATE}.zip"' not in source:
        problems.append("archive producer does not use the dated per-paper name")

    environment = dict(os.environ)
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    with tempfile.TemporaryDirectory(prefix="lggr-vi-archive-") as raw_tmp:
        archives = [Path(raw_tmp) / "first.zip", Path(raw_tmp) / "second.zip"]
        for archive in archives:
            process = subprocess.run(
                [sys.executable, str(script), "--out", str(archive)],
                cwd=str(root_dir),
                capture_output=True,
                text=True,
                timeout=300,
                env=environment,
                check=False,
            )
            if process.returncode != 0:
                print(process.stdout + process.stderr, file=sys.stderr)
                return problems + ["archive producer failed"]
        if archives[0].read_bytes() != archives[1].read_bytes():
            problems.append("two archive builds produced different bytes")

        prefix = root_dir.name
        expected = {f"{prefix}/{relative}" for relative in entries}
        expected.add(f"{prefix}/SHA256SUMS")
        with zipfile.ZipFile(archives[0]) as archive:
            infos = archive.infolist()
            names = [info.filename for info in infos]
            if len(names) != len(set(names)):
                problems.append("archive contains duplicate member names")
            if set(names) != expected:
                problems.append("archive member set differs from SHA256SUMS")
            if any(info.date_time != (2026, 10, 15, 0, 0, 0) for info in infos):
                problems.append("archive members do not use the fixed release timestamp")

        if not problems:
            print(
                f"archive: two {ARCHIVE_NAME} builds matched SHA-256 "
                f"{sha256_of(archives[0])}"
            )
    return problems


def main(argv: list[str]) -> int:
    try:
        entries = parse_manifest()
    except ValueError as error:
        print(f"verification FAILED: {error}", file=sys.stderr)
        return 1

    problems = (
        check_hashes(entries)
        + sweep_unlisted(entries)
        + check_required(entries)
        + check_public_policy(entries, ROOT)
    )
    for problem in problems:
        print(f"FAIL: {problem}", file=sys.stderr)
    if problems:
        print(f"verification FAILED: {len(problems)} manifest problem(s)")
        return 1
    print(f"SHA256SUMS: all {len(entries)} files verified")

    collection_environment = dict(os.environ)
    collection_environment["PYTHONDONTWRITEBYTECODE"] = "1"
    collected = subprocess.run(
        [
            sys.executable,
            "-m",
            "pytest",
            "--collect-only",
            "-p",
            "no:cacheprovider",
            "-o",
            "addopts=",
        ],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        timeout=180,
        env=collection_environment,
        check=False,
    )
    transcript = collected.stdout + collected.stderr
    match = re.search(r"collected\s+(\d+)\s+items", transcript)
    if match is None:
        match = re.search(r"(\d+)\s+tests collected", transcript)
    if collected.returncode != 0 or match is None:
        print(transcript, file=sys.stderr)
        print("verification FAILED: could not collect tests", file=sys.stderr)
        return 1
    expected = int(match.group(1))

    return_code, summary, coverage_rates, coverage_problems = run_tests()
    if return_code != 0:
        for problem in coverage_problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        print(
            f"verification FAILED: test suite did not pass -- {summary}",
            file=sys.stderr,
        )
        return 1
    if any(word in summary for word in ("skipped", "xfailed", "xpassed", "error")):
        print(f"verification FAILED: suite was not clean -- {summary}", file=sys.stderr)
        return 1
    if f"{expected} passed" not in summary:
        print(
            f"verification FAILED: expected {expected} passing tests, got -- {summary}",
            file=sys.stderr,
        )
        return 1
    print(f"tests: {summary}")
    for module_name, (line_rate, branch_rate) in sorted(coverage_rates.items()):
        print(
            f"coverage: {module_name}: lines {line_rate:.2f}%, "
            f"branches {branch_rate:.2f}%"
        )

    artifact_problems = check_artifact_reproducibility()
    archive_problems = check_archive_reproducibility(entries)
    for problem in artifact_problems + archive_problems:
        print(f"FAIL: {problem}", file=sys.stderr)
    if artifact_problems or archive_problems:
        print("verification FAILED: deterministic build checks did not pass")
        return 1

    if "--lean" in argv:
        lean_problems = run_lean()
        for problem in lean_problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        if lean_problems:
            print("verification FAILED: Lean checks did not pass")
            return 1

    print(f"verified: {len(entries)} files pinned, {expected} tests passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/generate_figures.py.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/generate_figures.py`
- sha256: `538dfac210f33ac98e187c7821c06e36e3e1b6adc3bb1d06762e0c8905fcca1b`
- words: 299

```python
"""Generate the two publication figures for LGGR VI."""

from __future__ import annotations

from datetime import datetime, timezone
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from lggr_vi_core import (
    ObservationSystem,
    full_rademacher_directions,
    rademacher_adjoint_estimate,
)


# Noon UTC keeps the calendar date on 2026-09-21 in both UTC and North
# American time zones while making the generated PDF metadata deterministic.
RELEASE_TIME = datetime(2026, 9, 21, 12, tzinfo=timezone.utc)


def _save(figure: plt.Figure, stem: Path) -> tuple[Path, Path]:
    png = stem.with_suffix(".png")
    pdf = stem.with_suffix(".pdf")
    figure.savefig(png, dpi=180, bbox_inches="tight", metadata={"Software": "LGGR VI"})
    figure.savefig(
        pdf,
        bbox_inches="tight",
        metadata={
            "Creator": "LGGR VI",
            "CreationDate": RELEASE_TIME,
            "ModDate": RELEASE_TIME,
        },
    )
    plt.close(figure)
    return png, pdf


def generate_geometry_figure(output_directory: Path) -> tuple[Path, Path]:
    system = ObservationSystem([[1.0, 0.0]])
    hidden = np.array([0.0, 1.25])
    visible = np.array([1.0, 0.25])
    figure, axis = plt.subplots(figsize=(6.2, 4.2))
    axis.axvline(0.0, color="#377eb8", linewidth=5, alpha=0.35, label=r"$\ker Q$")
    axis.arrow(
        0.0, 0.0, *hidden, color="#4daf4a", width=0.015, length_includes_head=True
    )
    axis.arrow(
        0.0, 0.0, *visible, color="#e41a1c", width=0.015, length_includes_head=True
    )
    axis.arrow(
        0.0,
        0.0,
        *system.adjoint_signal(visible),
        color="#984ea3",
        width=0.012,
        length_includes_head=True,
    )
    axis.text(0.05, 1.3, "hidden state", color="#2b7b32")
    axis.text(1.02, 0.27, "visible state", color="#b31316")
    axis.text(1.02, -0.12, r"$Q^TQx$", color="#6a3280")
    axis.set(
        xlim=(-0.45, 1.55),
        ylim=(-0.45, 1.7),
        xlabel="visible coordinate",
        ylabel="hidden coordinate",
    )
    axis.set_aspect("equal")
    axis.grid(alpha=0.2)
    axis.legend(loc="upper right")
    return _save(figure, output_directory / "figure_1_kernel_and_adjoint")


def generate_probe_figure(output_directory: Path) -> tuple[Path, Path]:
    system = ObservationSystem([[2.0, -1.0], [0.0, 0.5]])
    state = np.array([0.8, -0.4])
    directions = full_rademacher_directions(2)
    truth = system.adjoint_signal(state)
    errors = []
    for count in range(1, len(directions) + 1):
        estimate = rademacher_adjoint_estimate(system, state, directions[:count])
        errors.append(float(np.linalg.norm(estimate - truth)))
    figure, axis = plt.subplots(figsize=(6.2, 4.2))
    axis.plot(range(1, len(errors) + 1), errors, marker="o", color="#ff7f00")
    axis.set(
        xlabel="number of sign probes",
        ylabel=r"$\|\widehat{Q^TQx}-Q^TQx\|_2$",
        xticks=range(1, len(errors) + 1),
    )
    axis.set_title("All four sign probes recover the adjoint signal")
    axis.grid(alpha=0.25)
    return _save(figure, output_directory / "figure_2_sign_probe_error")


def generate_all(output_directory: str | Path) -> tuple[Path, ...]:
    output_path = Path(output_directory)
    output_path.mkdir(parents=True, exist_ok=True)
    return (*generate_geometry_figure(output_path), *generate_probe_figure(output_path))


if __name__ == "__main__":  # pragma: no cover
    generate_all(Path(__file__).resolve().parents[1] / "figures")

```

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/lggr_vi_core.py.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/lggr_vi_core.py`
- sha256: `7b8110886c8cd3102b91cef294577943b06eeee68d9c0b8de96c5cf48c96153c`
- words: 1584

```python
"""Finite observation blind spots and adjoint probes.

The module implements only the objects used by the paper: a finite real
observation matrix, its Gram operator, deterministic aggregation checks,
central-difference directional probes, and explicit mutation falsifiers.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from typing import Any, Callable, Iterable, Sequence, TypeVar

import numpy as np
from numpy.typing import ArrayLike, NDArray


FloatArray = NDArray[np.float64]
T = TypeVar("T")


def _finite_vector(value: ArrayLike, dimension: int, name: str) -> FloatArray:
    vector = np.asarray(value, dtype=float)
    if vector.shape != (dimension,):
        raise ValueError(f"{name} must have shape ({dimension},)")
    if not np.isfinite(vector).all():
        raise ValueError(f"{name} must contain only finite values")
    return vector


@dataclass(frozen=True)
class ObservationSystem:
    """A finite real observation operator ``Q : R^d -> R^m``."""

    matrix: Any
    atol: float = 1e-10

    def __post_init__(self) -> None:
        matrix = np.asarray(self.matrix, dtype=float)
        if matrix.ndim != 2 or 0 in matrix.shape:
            raise ValueError("matrix must be a nonempty two-dimensional array")
        if not np.isfinite(matrix).all():
            raise ValueError("matrix must contain only finite values")
        if not np.isfinite(self.atol) or self.atol <= 0:
            raise ValueError("atol must be a positive finite number")
        matrix = matrix.copy()
        matrix.setflags(write=False)
        object.__setattr__(self, "matrix", matrix)

    @property
    def domain_dimension(self) -> int:
        return int(self.matrix.shape[1])

    @property
    def codomain_dimension(self) -> int:
        return int(self.matrix.shape[0])

    @property
    def gram(self) -> FloatArray:
        """Return ``H = Q.T @ Q``."""

        return self.matrix.T @ self.matrix

    def vector(self, value: ArrayLike, name: str = "vector") -> FloatArray:
        return _finite_vector(value, self.domain_dimension, name)

    def observe(self, state: ArrayLike) -> FloatArray:
        return self.matrix @ self.vector(state, "state")

    def energy(self, state: ArrayLike) -> float:
        observation = self.observe(state)
        return float(0.5 * observation @ observation)

    def adjoint_signal(self, state: ArrayLike) -> FloatArray:
        return self.gram @ self.vector(state, "state")

    def is_in_kernel(self, state: ArrayLike) -> bool:
        return bool(np.linalg.norm(self.observe(state)) <= self.atol)

    def _svd(self) -> tuple[FloatArray, FloatArray]:
        singular_values = np.linalg.svd(self.matrix, compute_uv=False)
        _, _, vh = np.linalg.svd(self.matrix, full_matrices=True)
        return singular_values, vh

    def rank(self) -> int:
        singular_values, _ = self._svd()
        return int(np.count_nonzero(singular_values > self.atol))

    def kernel_basis(self) -> FloatArray:
        """Return an orthonormal basis for ``ker(Q)`` as matrix columns."""

        _, vh = self._svd()
        return vh[self.rank() :].T.copy()

    def visible_basis(self) -> FloatArray:
        """Return an orthonormal basis for ``ker(Q)^perp`` as matrix columns."""

        _, vh = self._svd()
        return vh[: self.rank()].T.copy()

    def distance_to_kernel(self, state: ArrayLike) -> float:
        state_vector = self.vector(state, "state")
        visible = self.visible_basis()
        if visible.shape[1] == 0:
            return 0.0
        return float(np.linalg.norm(visible @ (visible.T @ state_vector)))

    def smallest_positive_singular_value(self) -> float:
        singular_values, _ = self._svd()
        positive = singular_values[singular_values > self.atol]
        if positive.size == 0:
            raise ValueError(
                "the zero observation operator has no positive singular value"
            )
        return float(positive[-1])

    def cylinder_radius(self, observation_tolerance: float) -> float:
        if not np.isfinite(observation_tolerance) or observation_tolerance < 0:
            raise ValueError("observation_tolerance must be finite and non-negative")
        return observation_tolerance / self.smallest_positive_singular_value()


def unanimous_green(scores: Iterable[float], tolerance: float = 0.0) -> bool:
    """Return whether every finite score is at most ``tolerance``."""

    if not np.isfinite(tolerance) or tolerance < 0:
        raise ValueError("tolerance must be finite and non-negative")
    values = np.asarray(tuple(scores), dtype=float)
    if values.ndim != 1 or not np.isfinite(values).all():
        raise ValueError("scores must be a one-dimensional finite sequence")
    return bool(np.all(values <= tolerance))


def k_of_n_green(scores: Sequence[float], k: int, tolerance: float = 0.0) -> bool:
    """Return whether at least ``k`` scores are at most ``tolerance``."""

    if k < 1 or k > len(scores):
        raise ValueError("k must satisfy 1 <= k <= len(scores)")
    if not np.isfinite(tolerance) or tolerance < 0:
        raise ValueError("tolerance must be finite and non-negative")
    values = np.asarray(scores, dtype=float)
    if values.ndim != 1 or not np.isfinite(values).all():
        raise ValueError("scores must be a one-dimensional finite sequence")
    return bool(np.count_nonzero(values <= tolerance) >= k)


def postprocessing_invariant(
    system: ObservationSystem,
    left: ArrayLike,
    right: ArrayLike,
    postprocess: Callable[[FloatArray], T],
) -> bool:
    """Evaluate the post-processing theorem after checking its premise."""

    left_observation = system.observe(left)
    right_observation = system.observe(right)
    if not np.array_equal(left_observation, right_observation):
        raise ValueError("states are not observationally equivalent")
    return bool(postprocess(left_observation) == postprocess(right_observation))


def central_directional_derivative(
    system: ObservationSystem,
    state: ArrayLike,
    direction: ArrayLike,
    step: float = 1e-4,
) -> float:
    """Two-query derivative of ``0.5 * ||Qx||^2`` along ``direction``."""

    if not np.isfinite(step) or step <= 0:
        raise ValueError("step must be a positive finite number")
    state_vector = system.vector(state, "state")
    direction_vector = system.vector(direction, "direction")
    plus = system.energy(state_vector + step * direction_vector)
    minus = system.energy(state_vector - step * direction_vector)
    return (plus - minus) / (2.0 * step)


def full_rademacher_directions(dimension: int) -> FloatArray:
    """Enumerate all sign directions for exact small-dimensional checks."""

    if dimension < 1 or dimension > 16:
        raise ValueError("dimension must lie between 1 and 16")
    return np.asarray(tuple(product((-1.0, 1.0), repeat=dimension)), dtype=float)


def rademacher_adjoint_estimate(
    system: ObservationSystem,
    state: ArrayLike,
    directions: ArrayLike,
    step: float = 1e-4,
) -> FloatArray:
    """Average SPSA-style sign probes of the quadratic energy gradient."""

    direction_array = np.asarray(directions, dtype=float)
    if (
        direction_array.ndim != 2
        or direction_array.shape[0] == 0
        or direction_array.shape[1] != system.domain_dimension
    ):
        raise ValueError(
            "directions must be a nonempty matrix with one column per state coordinate"
        )
    if not np.isin(direction_array, (-1.0, 1.0)).all():
        raise ValueError("directions must contain only -1 and +1")
    state_vector = system.vector(state, "state")
    terms = [
        central_directional_derivative(system, state_vector, direction, step)
        * direction
        for direction in direction_array
    ]
    return np.mean(terms, axis=0)


@dataclass(frozen=True)
class PowerIterationResult:
    vector: FloatArray
    rayleigh_quotient: float


def gram_power_iteration(
    system: ObservationSystem,
    initial: ArrayLike,
    iterations: int = 20,
) -> PowerIterationResult:
    """Iterate the Gram operator from a state with a visible component."""

    if iterations < 1:
        raise ValueError("iterations must be positive")
    vector = system.vector(initial, "initial").copy()
    if np.linalg.norm(vector) <= system.atol:
        raise ValueError("initial must be nonzero")
    for _ in range(iterations):
        candidate = system.gram @ vector
        norm = np.linalg.norm(candidate)
        if norm <= system.atol:
            raise ValueError("initial has no component in the visible subspace")
        vector = candidate / norm
    quotient = float(vector @ system.gram @ vector)
    return PowerIterationResult(vector=vector, rayleigh_quotient=quotient)


@dataclass(frozen=True)
class MutationReceipt:
    baseline_hidden: bool
    mutation_detected: bool
    restored_hidden: bool


def break_and_recover_kernel_vector(
    matrix: ArrayLike,
    claimed_kernel_vector: ArrayLike,
    entry: tuple[int, int],
    perturbation: float,
    atol: float = 1e-10,
) -> MutationReceipt:
    """Inject one watcher coefficient, detect the break, then restore it."""

    baseline_matrix = np.asarray(matrix, dtype=float)
    baseline = ObservationSystem(baseline_matrix, atol=atol)
    vector = baseline.vector(claimed_kernel_vector, "claimed_kernel_vector")
    if np.linalg.norm(vector) <= atol:
        raise ValueError("claimed_kernel_vector must be nonzero")
    if not baseline.is_in_kernel(vector):
        raise ValueError("claimed_kernel_vector is not hidden by the baseline matrix")
    row, column = entry
    if row not in range(baseline.codomain_dimension) or column not in range(
        baseline.domain_dimension
    ):
        raise IndexError("entry lies outside the observation matrix")
    if not np.isfinite(perturbation) or abs(perturbation) <= atol:
        raise ValueError("perturbation must be finite and larger than atol")
    mutated_matrix = baseline_matrix.copy()
    mutated_matrix[row, column] += perturbation
    mutation_detected = not ObservationSystem(mutated_matrix, atol=atol).is_in_kernel(
        vector
    )
    restored_hidden = ObservationSystem(baseline_matrix.copy(), atol=atol).is_in_kernel(
        vector
    )
    return MutationReceipt(True, mutation_detected, restored_hidden)


RationalMatrix = tuple[tuple[Fraction, ...], ...]
RationalVector = tuple[Fraction, ...]


def _as_fraction_matrix(matrix: Sequence[Sequence[Fraction | int]]) -> RationalMatrix:
    rows: list[tuple[Fraction, ...]] = []
    if not matrix:
        raise ValueError("matrix must be nonempty")
    width: int | None = None
    for row in matrix:
        values = tuple(Fraction(entry) for entry in row)
        if not values:
            raise ValueError("matrix rows must be nonempty")
        if width is None:
            width = len(values)
        elif len(values) != width:
            raise ValueError("matrix rows must have equal length")
        rows.append(values)
    return tuple(rows)


def _as_fraction_vector(
    vector: Sequence[Fraction | int], dimension: int, name: str
) -> RationalVector:
    values = tuple(Fraction(entry) for entry in vector)
    if len(values) != dimension:
        raise ValueError(f"{name} must have length {dimension}")
    return values


def exact_gram(matrix: Sequence[Sequence[Fraction | int]]) -> RationalMatrix:
    """Return Q transpose Q over the rationals."""

    rows = _as_fraction_matrix(matrix)
    codomain = len(rows)
    domain = len(rows[0])
    return tuple(
        tuple(
            sum(
                (rows[k][i] * rows[k][j] for k in range(codomain)),
                Fraction(0),
            )
            for j in range(domain)
        )
        for i in range(domain)
    )


def exact_mul_vec(
    matrix: Sequence[Sequence[Fraction | int]],
    vector: Sequence[Fraction | int],
) -> RationalVector:
    """Apply a rational matrix to a vector of the matching width."""

    rows = _as_fraction_matrix(matrix)
    state = _as_fraction_vector(vector, len(rows[0]), "vector")
    return tuple(
        sum((row[index] * state[index] for index in range(len(state))), Fraction(0))
        for row in rows
    )


def exact_apply_gram(
    matrix: Sequence[Sequence[Fraction | int]],
    vector: Sequence[Fraction | int],
) -> RationalVector:
    """Apply Q transpose Q to a rational vector."""

    return exact_mul_vec(exact_gram(matrix), vector)


def exact_dot(
    left: Sequence[Fraction | int], right: Sequence[Fraction | int]
) -> Fraction:
    """Dot product of two nonempty rational vectors of equal length."""

    left_values = tuple(Fraction(entry) for entry in left)
    right_values = tuple(Fraction(entry) for entry in right)
    if len(left_values) != len(right_values) or not left_values:
        raise ValueError("vectors must be nonempty and the same length")
    return sum(
        (item * other for item, other in zip(left_values, right_values, strict=True)),
        Fraction(0),
    )


def exact_energy(
    matrix: Sequence[Sequence[Fraction | int]],
    state: Sequence[Fraction | int],
) -> Fraction:
    """Return one half of the squared Euclidean observation, exactly."""

    observed = exact_mul_vec(matrix, state)
    return Fraction(1, 2) * exact_dot(observed, observed)


def exact_centered_derivative(
    matrix: Sequence[Sequence[Fraction | int]],
    state: Sequence[Fraction | int],
    direction: Sequence[Fraction | int],
    step: Fraction | int,
) -> Fraction:
    """Exact centered derivative of one-half the squared observation."""

    step_value = Fraction(step)
    if step_value == 0:
        raise ValueError("step must be nonzero")
    rows = _as_fraction_matrix(matrix)
    domain = len(rows[0])
    state_vector = _as_fraction_vector(state, domain, "state")
    direction_vector = _as_fraction_vector(direction, domain, "direction")
    plus = tuple(
        item + step_value * bit
        for item, bit in zip(state_vector, direction_vector, strict=True)
    )
    minus = tuple(
        item - step_value * bit
        for item, bit in zip(state_vector, direction_vector, strict=True)
    )
    return (exact_energy(rows, plus) - exact_energy(rows, minus)) / (2 * step_value)


def exact_sign_cube(dimension: int) -> tuple[RationalVector, ...]:
    """Enumerate the full rational sign cube in a small dimension."""

    if dimension < 1 or dimension > 8:
        raise ValueError("dimension must lie between 1 and 8")
    return tuple(
        tuple(Fraction(bit) for bit in signs)
        for signs in product((-1, 1), repeat=dimension)
    )


def exact_sign_cube_average(
    matrix: Sequence[Sequence[Fraction | int]],
    state: Sequence[Fraction | int],
    step: Fraction | int,
) -> RationalVector:
    """Average the exact centered sign probe over the full cube."""

    rows = _as_fraction_matrix(matrix)
    domain = len(rows[0])
    cube = exact_sign_cube(domain)
    total = [Fraction(0) for _ in range(domain)]
    for sign in cube:
        scalar = exact_centered_derivative(rows, state, sign, step)
        for index, bit in enumerate(sign):
            total[index] += scalar * bit
    count = Fraction(len(cube))
    return tuple(item / count for item in total)


__all__ = [
    "MutationReceipt",
    "ObservationSystem",
    "PowerIterationResult",
    "break_and_recover_kernel_vector",
    "central_directional_derivative",
    "exact_apply_gram",
    "exact_centered_derivative",
    "exact_dot",
    "exact_energy",
    "exact_gram",
    "exact_mul_vec",
    "exact_sign_cube",
    "exact_sign_cube_average",
    "full_rademacher_directions",
    "gram_power_iteration",
    "k_of_n_green",
    "postprocessing_invariant",
    "rademacher_adjoint_estimate",
    "unanimous_green",
]

```

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/tests/test_figures.py.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/tests/test_figures.py`
- sha256: `9e117f739eeb254d1770eccab8e450f5f0a01e3728f5f64521b2156e8b093b2b`
- words: 130

```python
from pathlib import Path

import matplotlib.image as mpimg
import numpy as np

from generate_figures import generate_all


PAPER_ROOT = Path(__file__).resolve().parents[2]


def test_publication_figures_are_generated_reproducibly(tmp_path: Path) -> None:
    outputs = generate_all(tmp_path / "nested")
    assert [path.name for path in outputs] == [
        "figure_1_kernel_and_adjoint.png",
        "figure_1_kernel_and_adjoint.pdf",
        "figure_2_sign_probe_error.png",
        "figure_2_sign_probe_error.pdf",
    ]
    assert all(path.stat().st_size > 1_000 for path in outputs)
    first = generate_all(tmp_path / "first")
    second = generate_all(tmp_path / "second")
    for f, s in zip(first, second):
        assert f.stat().st_size > 1_000 and s.stat().st_size > 1_000
        if f.suffix == ".png":
            np.testing.assert_allclose(mpimg.imread(f), mpimg.imread(s), atol=1e-3)
        elif f.suffix == ".pdf":
            assert f.read_bytes().startswith(b"%PDF")
            assert s.read_bytes().startswith(b"%PDF")

    generated = generate_all(tmp_path)
    for gen_path in generated:
        committed_path = PAPER_ROOT / "figures" / gen_path.name
        assert committed_path.is_file()
        assert gen_path.stat().st_size > 1_000
        assert committed_path.stat().st_size > 1_000
        if gen_path.suffix == ".png":
            np.testing.assert_allclose(
                mpimg.imread(gen_path), mpimg.imread(committed_path), atol=1e-3
            )
        elif gen_path.suffix == ".pdf":
            assert gen_path.read_bytes().startswith(b"%PDF")
            assert committed_path.read_bytes().startswith(b"%PDF")

```

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/tests/test_lggr_vi_core.py.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/tests/test_lggr_vi_core.py`
- sha256: `ab0f63784d29771d1792e6ff4e0b04d9a7108eee584744e8f5a77bf5f821a9ad`
- words: 714

```python
from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction
from typing import Any

import numpy as np
import pytest

from lggr_vi_core import (
    ObservationSystem,
    break_and_recover_kernel_vector,
    central_directional_derivative,
    exact_apply_gram,
    exact_centered_derivative,
    exact_dot,
    exact_energy,
    exact_gram,
    exact_mul_vec,
    exact_sign_cube,
    exact_sign_cube_average,
    full_rademacher_directions,
    gram_power_iteration,
    k_of_n_green,
    postprocessing_invariant,
    rademacher_adjoint_estimate,
    unanimous_green,
)


def test_observation_system_basic_contract() -> None:
    system = ObservationSystem([[1.0, 0.0], [0.0, 2.0]])
    np.testing.assert_allclose(system.gram, [[1.0, 0.0], [0.0, 4.0]])
    np.testing.assert_allclose(system.observe([3.0, 4.0]), [3.0, 8.0])
    np.testing.assert_allclose(system.adjoint_signal([3.0, 4.0]), [3.0, 16.0])
    assert system.energy([3.0, 4.0]) == pytest.approx(36.5)
    assert system.domain_dimension == 2
    assert system.codomain_dimension == 2


@pytest.mark.parametrize("matrix", [[1.0, 2.0], [], [[1.0, np.nan]]])
def test_bad_observation_matrices_fail_closed(matrix: Any) -> None:
    with pytest.raises(ValueError):
        ObservationSystem(matrix)


@pytest.mark.parametrize("atol", [0.0, -1.0, np.inf])
def test_bad_absolute_tolerances_fail_closed(atol: float) -> None:
    with pytest.raises(ValueError):
        ObservationSystem([[1.0]], atol=atol)


@pytest.mark.parametrize("state", [[1.0], [1.0, 2.0, 3.0], [1.0, np.inf]])
def test_bad_vectors_fail_closed(state: list[float]) -> None:
    system = ObservationSystem([[1.0, 0.0]])
    with pytest.raises(ValueError):
        system.observe(state)


def test_kernel_visible_decomposition_and_cylinder_bound() -> None:
    system = ObservationSystem([[3.0, 0.0]])
    np.testing.assert_allclose(abs(system.kernel_basis()), [[0.0], [1.0]], atol=1e-12)
    np.testing.assert_allclose(abs(system.visible_basis()), [[1.0], [0.0]], atol=1e-12)
    assert system.rank() == 1
    assert system.is_in_kernel([0.0, 7.0])
    assert not system.is_in_kernel([0.01, 7.0])
    assert system.distance_to_kernel([2.0, 7.0]) == pytest.approx(2.0)
    assert system.smallest_positive_singular_value() == pytest.approx(3.0)
    assert system.cylinder_radius(0.6) == pytest.approx(0.2)


def test_zero_operator_special_cases() -> None:
    system = ObservationSystem([[0.0, 0.0]])
    assert system.rank() == 0
    assert system.visible_basis().shape == (2, 0)
    assert system.kernel_basis().shape == (2, 2)
    assert system.distance_to_kernel([4.0, -3.0]) == 0.0
    with pytest.raises(ValueError, match="no positive singular"):
        system.smallest_positive_singular_value()


@pytest.mark.parametrize("tolerance", [-0.1, np.inf])
def test_bad_cylinder_tolerances_fail_closed(tolerance: float) -> None:
    with pytest.raises(ValueError):
        ObservationSystem([[1.0]]).cylinder_radius(tolerance)


def test_zero_preserving_aggregators() -> None:
    assert unanimous_green([])
    assert unanimous_green([0.0, 0.1], tolerance=0.1)
    assert not unanimous_green([0.0, 0.2], tolerance=0.1)
    assert k_of_n_green([0.0, 0.2, 0.0], 2, tolerance=0.1)
    assert not k_of_n_green([0.0, 0.2, 0.3], 2, tolerance=0.1)


@pytest.mark.parametrize(
    ("call", "match"),
    [
        (lambda: unanimous_green([0.0], -1.0), "tolerance"),
        (lambda: unanimous_green([np.nan]), "scores"),
        (lambda: k_of_n_green([0.0], 0), "k"),
        (lambda: k_of_n_green([0.0], 2), "k"),
        (lambda: k_of_n_green([0.0], 1, -1.0), "tolerance"),
        (lambda: k_of_n_green([np.nan], 1), "scores"),
    ],
)
def test_bad_aggregator_inputs_fail_closed(
    call: Callable[[], bool], match: str
) -> None:
    with pytest.raises(ValueError, match=match):
        call()


def test_deterministic_postprocessing_cannot_split_equal_observations() -> None:
    system = ObservationSystem([[1.0, 0.0]])

    def verdict(observation: np.ndarray) -> bool:
        return bool(float(np.linalg.norm(observation)) <= 0.5)

    assert postprocessing_invariant(system, [0.25, 0.0], [0.25, 99.0], verdict)
    with pytest.raises(ValueError, match="not observationally equivalent"):
        postprocessing_invariant(system, [0.0, 0.0], [1.0, 0.0], verdict)


def test_central_probe_equals_adjoint_pairing() -> None:
    system = ObservationSystem([[2.0, -1.0], [0.0, 0.5]])
    state = np.array([0.8, -0.4])
    direction = np.array([-1.0, 1.0])
    measured = central_directional_derivative(system, state, direction, step=1e-5)
    expected = float(direction @ system.adjoint_signal(state))
    assert measured == pytest.approx(expected, rel=1e-10, abs=1e-10)
    with pytest.raises(ValueError, match="step"):
        central_directional_derivative(system, state, direction, step=0.0)


def test_complete_rademacher_average_recovers_adjoint() -> None:
    system = ObservationSystem([[2.0, -1.0], [0.0, 0.5]])
    state = np.array([0.8, -0.4])
    directions = full_rademacher_directions(2)
    estimate = rademacher_adjoint_estimate(system, state, directions)
    np.testing.assert_allclose(estimate, system.adjoint_signal(state), atol=1e-10)


@pytest.mark.parametrize("dimension", [0, 17])
def test_bad_rademacher_dimension_fails_closed(dimension: int) -> None:
    with pytest.raises(ValueError, match="dimension"):
        full_rademacher_directions(dimension)


@pytest.mark.parametrize("directions", [[], [[1.0]], [[0.0, 1.0]], [[1.0, 1.0, 1.0]]])
def test_bad_probe_directions_fail_closed(directions: Any) -> None:
    with pytest.raises(ValueError, match="directions"):
        rademacher_adjoint_estimate(
            ObservationSystem([[1.0, 0.0]]), [1.0, 0.0], directions
        )


def test_gram_power_iteration_finds_dominant_visible_direction() -> None:
    system = ObservationSystem([[3.0, 0.0], [0.0, 1.0]])
    result = gram_power_iteration(system, [1.0, 1.0], iterations=12)
    np.testing.assert_allclose(abs(result.vector), [1.0, 0.0], atol=1e-9)
    assert result.rayleigh_quotient == pytest.approx(9.0)


def test_power_iteration_rejects_invalid_starts() -> None:
    with pytest.raises(ValueError, match="iterations"):
        gram_power_iteration(ObservationSystem([[1.0]]), [1.0], iterations=0)
    with pytest.raises(ValueError, match="nonzero"):
        gram_power_iteration(ObservationSystem([[1.0]]), [0.0])
    with pytest.raises(ValueError, match="visible subspace"):
        gram_power_iteration(ObservationSystem([[1.0, 0.0]]), [0.0, 1.0])


def test_mutation_breaks_and_restoration_recovers_kernel_claim() -> None:
    receipt = break_and_recover_kernel_vector([[1.0, 0.0]], [0.0, 1.0], (0, 1), 0.25)
    assert receipt.baseline_hidden
    assert receipt.mutation_detected
    assert receipt.restored_hidden


def test_mutation_gate_rejects_bad_inputs() -> None:
    with pytest.raises(ValueError, match="nonzero"):
        break_and_recover_kernel_vector([[1.0, 0.0]], [0.0, 0.0], (0, 1), 0.25)
    with pytest.raises(ValueError, match="not hidden"):
        break_and_recover_kernel_vector([[1.0, 0.0]], [1.0, 0.0], (0, 1), 0.25)
    with pytest.raises(IndexError, match="outside"):
        break_and_recover_kernel_vector([[1.0, 0.0]], [0.0, 1.0], (2, 1), 0.25)
    with pytest.raises(ValueError, match="perturbation"):
        break_and_recover_kernel_vector([[1.0, 0.0]], [0.0, 1.0], (0, 1), 0.0)


def test_exact_rational_identities_call_shipped_checkers() -> None:
    paper = ((1, 0),)
    hidden = (0, 1)
    visible = (1, 0)
    assert exact_mul_vec(paper, hidden) == (Fraction(0),)
    assert exact_apply_gram(paper, hidden) == (Fraction(0), Fraction(0))
    assert exact_energy(paper, hidden) == 0
    assert exact_mul_vec(paper, visible) == (Fraction(1),)
    visible_gram = exact_apply_gram(paper, visible)
    assert visible_gram == (Fraction(1), Fraction(0))
    assert (exact_apply_gram(paper, hidden) == (Fraction(0), Fraction(0))) is (
        exact_mul_vec(paper, hidden) == (Fraction(0),)
    )
    assert (visible_gram == (Fraction(0), Fraction(0))) is False

    matrix = ((2, -1), (0, Fraction(1, 2)))
    state = (Fraction(4, 5), Fraction(-2, 5))
    direction = (Fraction(1, 3), Fraction(-2, 5))
    gram_state = exact_apply_gram(matrix, state)
    assert exact_gram(matrix)[0][1] == exact_gram(matrix)[1][0]
    for step in (Fraction(3, 7), 1):
        assert exact_centered_derivative(matrix, state, direction, step) == exact_dot(
            direction, gram_state
        )
    assert exact_sign_cube_average(matrix, state, Fraction(3, 7)) == gram_state
    assert len(exact_sign_cube(2)) == 4


def test_exact_rational_checkers_fail_closed() -> None:
    with pytest.raises(ValueError, match="nonempty"):
        exact_gram([])
    with pytest.raises(ValueError, match="rows must be nonempty"):
        exact_gram([[]])
    with pytest.raises(ValueError, match="equal length"):
        exact_gram([[1, 2], [3]])
    with pytest.raises(ValueError, match="length"):
        exact_mul_vec([[1, 0]], [1])
    with pytest.raises(ValueError, match="nonzero"):
        exact_centered_derivative([[1, 0]], [0, 1], [1, 0], 0)
    with pytest.raises(ValueError, match="between 1 and 8"):
        exact_sign_cube(0)
    with pytest.raises(ValueError, match="between 1 and 8"):
        exact_sign_cube(9)
    with pytest.raises(ValueError, match="same length"):
        exact_dot([1], [1, 2])
    with pytest.raises(ValueError, match="nonempty"):
        exact_dot([], [])

```

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/tests/test_notebooks.py.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/tests/test_notebooks.py`
- sha256: `04b9a73f19432473d2801be483072c955c55b684b62ddcdb0bdfe82b6a33d677`
- words: 330

```python
import asyncio
import sys
import warnings
from pathlib import Path

import nbformat
import pytest
from nbclient import NotebookClient


PAPER_ROOT = Path(__file__).resolve().parents[2]
NOTEBOOKS = sorted((PAPER_ROOT / "jupyter_notebooks").glob("*.ipynb"))

if sys.platform == "win32" and sys.version_info < (3, 16):
    # pyzmq still needs the selector loop on Windows.  Python 3.14 deprecates
    # the policy API before its scheduled removal in 3.16, so suppress only
    # that compatibility warning while exercising the notebook surface.
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DeprecationWarning)
        try:
            policy_cls = getattr(asyncio, "WindowsSelectorEventLoopPolicy", None)
            if policy_cls is not None:
                asyncio.set_event_loop_policy(policy_cls())
        except AttributeError:
            pass


@pytest.mark.xdist_group(name="notebook_kernel")
def test_notebooks_execute_with_widgets_and_static_png_fallback(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    for variable, directory in (
        ("IPYTHONDIR", "ipython"),
        ("JUPYTER_CONFIG_DIR", "jupyter-config"),
        ("JUPYTER_RUNTIME_DIR", "jupyter-runtime"),
        ("MPLCONFIGDIR", "matplotlib"),
    ):
        target = tmp_path / directory
        target.mkdir()
        monkeypatch.setenv(variable, str(target))
    monkeypatch.setenv("MPLBACKEND", "module://matplotlib_inline.backend_inline")
    assert len(NOTEBOOKS) == 2
    if sys.platform == "win32" and sys.version_info < (3, 16):
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            try:
                policy_cls = getattr(asyncio, "WindowsSelectorEventLoopPolicy", None)
                if policy_cls is not None:
                    asyncio.set_event_loop_policy(policy_cls())
            except AttributeError:
                pass
    for notebook_path in NOTEBOOKS:
        notebook = nbformat.read(notebook_path, as_version=4)
        client = NotebookClient(
            notebook,
            timeout=300,
            kernel_name="python3",
            resources={"metadata": {"path": str(PAPER_ROOT)}},
        )
        try:
            executed = client.execute()
        except (PermissionError, OSError, RuntimeError) as err:
            # In network-restricted sandboxes where loopback socket creation is denied,
            # fall back to executing notebook code cells directly in-process.
            ns: dict[str, object] = {
                "__file__": str(notebook_path),
                "__name__": "__main__",
            }
            for cell_index, cell in enumerate(notebook.cells):
                if cell.cell_type == "code":
                    exec(
                        compile(cell.source, f"{notebook_path.name}:{cell_index}", "exec"),
                        ns,
                    )
            continue
        assert all(
            output.get("output_type") != "error"
            for cell in executed.cells
            if cell.cell_type == "code"
            for output in cell.get("outputs", [])
        )
        rich_outputs = [
            output.get("data", {})
            for cell in executed.cells
            if cell.cell_type == "code"
            for output in cell.get("outputs", [])
            if output.get("output_type") in {"display_data", "execute_result"}
        ]
        assert any(
            "application/vnd.jupyter.widget-view+json" in data for data in rich_outputs
        ), f"{notebook_path.name} did not emit a widget view"
        png_payloads = [
            data["image/png"] for data in rich_outputs if "image/png" in data
        ]
        assert png_payloads, f"{notebook_path.name} did not emit a static PNG"
        assert all(
            isinstance(payload, str) and len(payload) > 1_000
            for payload in png_payloads
        ), f"{notebook_path.name} emitted an empty or trivial PNG"

```

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/tests/test_release_surface.py.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/tests/test_release_surface.py`
- sha256: `b23d1264fda83c6d7437b126ba82737d7393fa8e3053f92fdad09e217099d984`
- words: 933

```python
"""Release-surface checks for Paper VI."""

from __future__ import annotations

import importlib.util
import json
import re
from pathlib import Path
from types import ModuleType

import pytest


PAPER_ROOT = Path(__file__).resolve().parents[2]
PAPER_STEM = "lggr_vi_nonlinear_aggregation_and_adjoint_probing"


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
    verify = _load(PAPER_ROOT / "verify_deposit.py", "paper_vi_verify_paths")
    archive = _load(
        PAPER_ROOT / "scripts" / "build_deposit_zip.py",
        "paper_vi_archive_paths",
    )
    with pytest.raises(ValueError, match="unsafe path"):
        verify.parse_manifest(manifest, tmp_path)
    with pytest.raises(ValueError, match="unsafe path"):
        archive.parse_sums(manifest, tmp_path)


def test_manifest_paths_reject_casefold_duplicates(tmp_path: Path) -> None:
    digest = "0" * 64
    manifest = tmp_path / "SHA256SUMS"
    manifest.write_text(
        f"{digest}  docs/item.txt\n{digest}  DOCS/ITEM.TXT\n",
        encoding="utf-8",
    )
    verify = _load(PAPER_ROOT / "verify_deposit.py", "paper_vi_verify_duplicates")
    archive = _load(
        PAPER_ROOT / "scripts" / "build_deposit_zip.py",
        "paper_vi_archive_duplicates",
    )
    with pytest.raises(ValueError, match="more than once"):
        verify.parse_manifest(manifest, tmp_path)
    with pytest.raises(ValueError, match="more than once"):
        archive.parse_sums(manifest, tmp_path)


def test_public_notebook_set_is_exact_and_output_free() -> None:
    regen = _load(PAPER_ROOT / "scripts" / "regen_sha256sums.py", "paper_vi_regen")
    verify = _load(PAPER_ROOT / "verify_deposit.py", "paper_vi_verify")
    expected = {
        "01_observation_blind_spots.ipynb",
        "02_adjoint_probes_and_falsifiers.ipynb",
    }
    assert regen.PUBLIC_NOTEBOOKS == expected
    assert verify.PUBLIC_NOTEBOOKS == expected
    included = {
        path.name for path in regen.iter_files(PAPER_ROOT) if path.suffix == ".ipynb"
    }
    assert included == expected
    for name in expected:
        notebook = json.loads(
            (PAPER_ROOT / "jupyter_notebooks" / name).read_text(encoding="utf-8")
        )
        for cell in notebook["cells"]:
            if cell["cell_type"] == "code":
                assert cell.get("outputs", []) == []
                assert cell.get("execution_count") is None


def test_verifier_finds_pytest_summary_before_coverage_footer() -> None:
    verify = _load(PAPER_ROOT / "verify_deposit.py", "paper_vi_summary")
    output = """........................................... [100%]
43 passed, 1 warning in 12.34s
Required test coverage of 95% reached. Total coverage: 100.00%
"""
    assert verify.pytest_summary(output) == "43 passed, 1 warning in 12.34s"


def test_legacy_omnibus_is_excluded_from_public_file_set() -> None:
    regen = _load(PAPER_ROOT / "scripts" / "regen_sha256sums.py", "paper_vi_files")
    relative = {
        path.relative_to(PAPER_ROOT).as_posix() for path in regen.iter_files(PAPER_ROOT)
    }
    assert not any(path.startswith("research/legacy_omnibus/") for path in relative)
    legacy = PAPER_ROOT / "research" / "legacy_omnibus"
    if legacy.exists():
        assert any(legacy.rglob("*"))


def test_release_date_version_and_licences_are_aligned() -> None:
    metadata = json.loads(
        (PAPER_ROOT / "zenodo_metadata.json").read_text(encoding="utf-8")
    )
    assert metadata["publication_date"] == "2026-10-15"
    assert metadata["version"] == "0.1.1"
    assert metadata["license"] == "cc-by-4.0"
    assert metadata["publication_type"] == "preprint"
    assert metadata["access_right"] == "open"
    for relative in (
        "README.md",
        f"{PAPER_STEM}.md",
        f"{PAPER_STEM}_claim_ledger.md",
        f"{PAPER_STEM}_change_log.md",
    ):
        text = (PAPER_ROOT / relative).read_text(encoding="utf-8")
        assert "2026-10-15" in text
        assert "0.1.1" in text
    assert "Attribution 4.0 International" in (PAPER_ROOT / "LICENSE").read_text(
        encoding="utf-8"
    )
    assert "Apache License" in (PAPER_ROOT / "LICENSE-CODE").read_text(encoding="utf-8")


def test_descriptions_are_the_only_canonical_zenodo_source() -> None:
    metadata = json.loads(
        (PAPER_ROOT / "zenodo_metadata.json").read_text(encoding="utf-8")
    )
    descriptions = (PAPER_ROOT / "docs" / "descriptions.md").read_text(encoding="utf-8")
    primary = re.search(
        r"^## Primary Description\s*$.*?^``​`html\s*$\n(.*?)\n^``​`\s*$",
        descriptions,
        re.MULTILINE | re.DOTALL,
    )
    secondary = re.search(
        r"^## Secondary Description\s*$.*?^``​`text\s*$\n(.*?)\n^``​`\s*$",
        descriptions,
        re.MULTILINE | re.DOTALL,
    )
    assert primary is not None
    assert secondary is not None
    assert metadata["description"] == primary.group(1)
    assert secondary.group(1).startswith("Abstract.")
    for path in PAPER_ROOT.rglob("*"):
        if not path.is_file() or path in {
            PAPER_ROOT / "docs" / "descriptions.md",
            PAPER_ROOT / "zenodo_metadata.json",
        }:
            continue
        if any(part in {"legacy_omnibus", "dist", ".lake"} for part in path.parts):
            continue
        if path.suffix.lower() not in {".md", ".json", ".py", ".toml", ".cff"}:
            continue
        assert primary.group(1) not in path.read_text(
            encoding="utf-8", errors="replace"
        ), path


def test_claim_map_names_existing_lean_declarations() -> None:
    mapping = (PAPER_ROOT / "docs" / "claim_code_map.yaml").read_text(encoding="utf-8")
    lean_map = (PAPER_ROOT / "docs" / "lean_claim_map.md").read_text(encoding="utf-8")
    lean = "\n".join(
        path.read_text(encoding="utf-8")
        for path in sorted((PAPER_ROOT / "lean4").glob("*.lean"))
    )
    declarations = set(re.findall(r"LGGRVI\.[A-Za-z0-9_]+", mapping + lean_map))
    assert declarations == {
        "LGGRVI.postprocessing_invariance",
        "LGGRVI.zero_preserving_accepts_hidden",
        "LGGRVI.gram_zero_iff_hidden",
        "LGGRVI.detectable_has_nonzero_gram",
        "LGGRVI.gram_kernel_iff",
        "LGGRVI.gram_detectable_iff",
        "LGGRVI.centered_directional_identity",
        "LGGRVI.sign_cube_recovers",
    }
    for declaration in declarations:
        token = declaration.rsplit(".", 1)[-1]
        assert re.search(rf"\b{re.escape(token)}\b", lean), declaration


def test_public_prose_has_no_internal_workflow_dialect_or_stale_tags() -> None:
    relative_paths = [
        Path("README.md"),
        Path(f"{PAPER_STEM}.md"),
        Path("docs/descriptions.md"),
        Path("docs/quick_start.md"),
        Path("docs/research_program_25_steps.md"),
    ] + [
        path.relative_to(PAPER_ROOT)
        for path in sorted((PAPER_ROOT / "jupyter_notebooks").glob("*.ipynb"))
    ]
    forbidden = (
        "AuthorityEffect",
        "Authority Effect",
        "authority_effect",
        "GlobalGreen",
        "ProducerReceipt",
        "IndependentEvaluationReceipt",
        "role receipt",
    )
    for relative in relative_paths:
        text = (PAPER_ROOT / relative).read_text(encoding="utf-8")
        for phrase in forbidden:
            assert phrase.casefold() not in text.casefold(), (relative, phrase)
    manuscript = (PAPER_ROOT / f"{PAPER_STEM}.md").read_text(encoding="utf-8")
    assert re.search(r"\[(VERIFY|OPEN|TODO)]", manuscript) is None


def test_build_recipe_uses_the_release_epoch_and_all_figures() -> None:
    build = _load(PAPER_ROOT / "scripts" / "build_paper_artifacts.py", "paper_vi_build")
    assert build.SOURCE_EPOCH == 1760529600
    assert build.PAPER_MD.name == f"{PAPER_STEM}.md"
    assert set(build.FIGURES) == {
        "figure_1_kernel_and_adjoint.png",
        "figure_2_sign_probe_error.png",
    }
    assert build.SHARED_PREAMBLE_SHA256 == (
        "050ff13b2c82b6136fc4bbd9b2fc160fc0483ff7f96508277697b0316c584158"
    )
    live = build.shared_preamble()
    if live is not None:
        assert live.as_posix().endswith(
            "coda_atlas/_kits/obstruction_paper_kit/obstruction_preamble.tex"
        ) or live.as_posix().endswith(
            "coda_university/_kits/obstruction_paper_kit/obstruction_preamble.tex"
        )
        assert build.sha256_of(live) == build.SHARED_PREAMBLE_SHA256
        assert live.read_bytes() == build.BUNDLED_PREAMBLE.read_bytes()
    assert build.sha256_of(build.BUNDLED_PREAMBLE) == build.SHARED_PREAMBLE_SHA256
    source = (PAPER_ROOT / "scripts" / "build_paper_artifacts.py").read_text(
        encoding="utf-8"
    )
    assert 'need("pdflatex")' in source
    assert "xelatex" not in source.casefold()
    assert "lualatex" not in source.casefold()
    assert "--number-sections" not in source
    assert "for pass_number in (1, 2)" in source
    tex = (PAPER_ROOT / f"{PAPER_STEM}.tex").read_text(encoding="utf-8")
    assert r"\setcounter{secnumdepth}{-\maxdimen}" in tex
    assert build.BUNDLED_PREAMBLE.read_text(encoding="utf-8").strip() in tex


def test_archive_name_is_paper_specific_and_dated() -> None:
    archive = _load(PAPER_ROOT / "scripts" / "build_deposit_zip.py", "paper_vi_archive")
    assert archive.RELEASE_DATE == "2026-10-15"
    assert archive.ARCHIVE_NAME == f"{PAPER_ROOT.name}_2026-10-15.zip"
    assert archive.ZIP_DATE == (2026, 10, 15, 0, 0, 0)


def test_bundled_axiom_report_is_bound_to_exact_sources() -> None:
    verify = _load(PAPER_ROOT / "verify_deposit.py", "paper_vi_axiom_binding")
    report = (PAPER_ROOT / "lean4" / "AXIOM_REPORT.txt").read_text(encoding="utf-8")
    assert (
        f"Core.lean SHA-256: {verify.sha256_of(PAPER_ROOT / 'lean4' / 'Core.lean')}"
        in report
    )
    assert (
        "check_axioms.lean SHA-256: "
        f"{verify.sha256_of(PAPER_ROOT / 'lean4' / 'check_axioms.lean')}"
    ) in report
    for declaration in verify.EXPECTED_AXIOM_DECLARATIONS:
        matched = [
            line
            for line in report.splitlines()
            if line.startswith(f"'{declaration}' ")
        ]
        assert len(matched) == 1
        if "does not depend on any axioms" in matched[0]:
            continue
        found = re.search(r"depends on axioms:\s*\[([^]]*)]", matched[0])
        assert found is not None
        names = {item.strip() for item in found.group(1).split(",") if item.strip()}
        assert names <= verify.AXIOM_WHITELIST


def test_coverage_gate_measures_lines_and_branches_per_module() -> None:
    verify = _load(PAPER_ROOT / "verify_deposit.py", "paper_vi_coverage_gate")
    report = {
        "files": {
            "code/lggr_vi_core.py": {
                "summary": {
                    "num_statements": 100,
                    "covered_lines": 100,
                    "num_branches": 20,
                    "covered_branches": 18,
                }
            },
            "code/generate_figures.py": {
                "summary": {
                    "num_statements": 40,
                    "covered_lines": 40,
                    "num_branches": 4,
                    "covered_branches": 4,
                }
            },
        }
    }
    rates, problems = verify.coverage_percentages(report)
    assert rates["lggr_vi_core.py"] == (100.0, 90.0)
    assert rates["generate_figures.py"] == (100.0, 100.0)
    assert problems == ["lggr_vi_core.py branch coverage 90.00% is below 95.00%"]

```

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/lean4/check_axioms.lean.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/lean4/check_axioms.lean`
- sha256: `2220f5d5f39e079d0440c054bfa81a01d42d26260cacd7785f0250258ac6c53f`
- words: 26

```lean
import Core

#print axioms LGGRVI.postprocessing_invariance
#print axioms LGGRVI.zero_preserving_accepts_hidden
#print axioms LGGRVI.gram_zero_iff_hidden
#print axioms LGGRVI.detectable_has_nonzero_gram
#print axioms LGGRVI.gram_kernel_iff
#print axioms LGGRVI.gram_detectable_iff
#print axioms LGGRVI.centered_directional_identity
#print axioms LGGRVI.sign_cube_recovers

```

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/lean4/Core.lean.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/lean4/Core.lean`
- sha256: `c6fb5639ac69477581111327fcc73a4a190720a0b067c5aa1b69d5787a361494`
- words: 5057

```lean
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Ring

/- Finite observation invariance, rational Gram kernel, and sign-cube probes. -/

namespace LGGRVI

/-- Equal observations remain equal after any deterministic post-processing. -/
theorem postprocessing_invariance
    {State Observation Verdict : Type}
    (observe : State → Observation)
    (postprocess : Observation → Verdict)
    {left right : State}
    (h : observe left = observe right) :
    postprocess (observe left) = postprocess (observe right) := by
  exact congrArg postprocess h

/-- A zero-preserving verdict map accepts every state observationally
    equivalent to the declared zero state. -/
theorem zero_preserving_accepts_hidden
    {State Observation Verdict : Type}
    (observe : State → Observation)
    (postprocess : Observation → Verdict)
    (zeroState : State)
    (green : Verdict)
    {state : State}
    (hzero : postprocess (observe zeroState) = green)
    (hhidden : observe state = observe zeroState) :
    postprocess (observe state) = green := by
  rw [hhidden]
  exact hzero

/-- An abstract measurement/adjoint pair with the one identity required by
    the probing argument. The identity is an explicit hypothesis, not a
    theorem about arbitrary functions. -/
structure GramSystem (V W : Type) [Zero V] [Zero W] where
  measure : V → W
  adjoint : W → V
  gramKernel : ∀ v, adjoint (measure v) = 0 ↔ measure v = 0

variable {V W : Type} [Zero V] [Zero W]

def GramSystem.gram (system : GramSystem V W) (v : V) : V :=
  system.adjoint (system.measure v)

/-- Under `gramKernel`, the Gram response vanishes exactly on hidden states. -/
theorem gram_zero_iff_hidden (system : GramSystem V W) (v : V) :
    system.gram v = 0 ↔ system.measure v = 0 := by
  exact system.gramKernel v

/-- A detectable state has a nonzero Gram response. -/
theorem detectable_has_nonzero_gram
    (system : GramSystem V W)
    (v : V)
    (hvisible : system.measure v ≠ 0) :
    system.gram v ≠ 0 := by
  intro hzero
  exact hvisible ((gram_zero_iff_hidden system v).mp hzero)

/- Rational matrices. Square roots and singular values are not used. -/

abbrev Vec (n : Nat) := Fin n → Rat
abbrev Mat (r c : Nat) := Fin r → Fin c → Rat

def vsum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => f (Fin.last n) + vsum (fun i : Fin n => f i.castSucc)

@[simp] theorem vsum_succ {n : Nat} (f : Fin (n + 1) → Rat) :
    vsum f = f (Fin.last n) + vsum (fun i => f i.castSucc) := rfl

theorem vsum_congr : ∀ {n : Nat} {f g : Fin n → Rat}, (∀ i, f i = g i) → vsum f = vsum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    rw [vsum_succ, vsum_succ, h (Fin.last n), vsum_congr (fun i => h i.castSucc)]

theorem vsum_zeros : ∀ {n : Nat}, vsum (fun _ : Fin n => (0 : Rat)) = 0
  | 0 => rfl
  | n + 1 => by
    rw [vsum_succ, vsum_zeros, Rat.add_zero]

theorem vsum_add :
    ∀ {n : Nat} (f g : Fin n → Rat), vsum (fun i => f i + g i) = vsum f + vsum g
  | 0, _, _ => (Rat.zero_add (0 : Rat)).symm
  | n + 1, f, g => by
    rw [vsum_succ, vsum_succ, vsum_succ,
      vsum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem vsum_mul_left :
    ∀ {n : Nat} (c : Rat) (f : Fin n → Rat), vsum (fun i => c * f i) = c * vsum f
  | 0, c, _ => by
    change (0 : Rat) = c * 0
    exact (Rat.mul_zero c).symm
  | n + 1, c, f => by
    rw [vsum_succ, vsum_succ, vsum_mul_left c (fun i => f i.castSucc)]
    grind

theorem vsum_mul_right :
    ∀ {n : Nat} (f : Fin n → Rat) (c : Rat), vsum (fun i => f i * c) = vsum f * c
  | 0, _, c => by
    change (0 : Rat) = 0 * c
    exact (Rat.zero_mul c).symm
  | n + 1, f, c => by
    rw [vsum_succ, vsum_succ, vsum_mul_right (fun i => f i.castSucc) c]
    grind

theorem vsum_swap :
    ∀ {m n : Nat} (f : Fin m → Fin n → Rat),
      vsum (fun i => vsum (fun j => f i j)) = vsum (fun j => vsum (fun i => f i j))
  | 0, _, f => by
    change (0 : Rat) = vsum (fun j => vsum (fun i : Fin 0 => f i j))
    have hinner : ∀ j, vsum (fun i : Fin 0 => f i j) = 0 := fun _ => rfl
    rw [vsum_congr hinner, vsum_zeros]
  | m + 1, _, f => by
    rw [vsum_succ]
    rw [vsum_swap (fun i j => f i.castSucc j)]
    rw [← vsum_add]
    exact vsum_congr (fun j => (vsum_succ (fun i => f i j)).symm)

def dot {n : Nat} (x y : Vec n) : Rat := vsum (fun i => x i * y i)

def mulVec {r c : Nat} (matrix : Mat r c) (x : Vec c) : Vec r :=
  fun i => dot (matrix i) x

def gram {r c : Nat} (matrix : Mat r c) : Mat c c :=
  fun i j => vsum (fun k => matrix k i * matrix k j)

def applyGram {r c : Nat} (matrix : Mat r c) (x : Vec c) : Vec c :=
  fun i => dot (gram matrix i) x

def addVec {n : Nat} (x y : Vec n) : Vec n := fun i => x i + y i

def smulVec {n : Nat} (c : Rat) (x : Vec n) : Vec n := fun i => c * x i

def subVec {n : Nat} (x y : Vec n) : Vec n := fun i => x i - y i

theorem nonneg_neg_of_nonpos {a : Rat} (ha : a ≤ 0) : 0 ≤ -a := by
  rw [← Rat.neg_zero] at ha
  exact (Rat.le_neg_iff).mp ha

theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have ha : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
    have heq : a * a = (-a) * (-a) := by grind
    rw [heq]
    exact Rat.mul_nonneg (nonneg_neg_of_nonpos ha) (nonneg_neg_of_nonpos ha)

theorem mul_self_eq_zero {a : Rat} (h : a * a = 0) : a = 0 :=
  (Rat.mul_eq_zero.mp h).elim id id

theorem add_nonneg_eq_zero {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hb' : b = -a := by
    calc
      b = 0 + b := (Rat.zero_add b).symm
      _ = (-a + a) + b := by rw [Rat.neg_add_cancel]
      _ = -a + (a + b) := by grind
      _ = -a + 0 := by rw [h]
      _ = -a := Rat.add_zero _
  have ha0 : a ≤ 0 := by
    have hnb : -(0 : Rat) ≤ -a := by simpa [Rat.neg_zero, hb'] using hb
    exact (Rat.neg_le_neg_iff).mp hnb
  have ha0' : a = 0 := Rat.le_antisymm ha0 ha
  exact ⟨ha0', by simpa [ha0', Rat.neg_zero] using hb'⟩

theorem vsum_nonneg :
    ∀ {n : Nat} (f : Fin n → Rat), (∀ i, 0 ≤ f i) → 0 ≤ vsum f
  | 0, _, _ => Rat.le_refl
  | n + 1, f, hf => by
    rw [vsum_succ]
    exact Rat.add_nonneg (hf _) (vsum_nonneg _ (fun i => hf i.castSucc))

theorem vsum_sq_nonneg {n : Nat} (f : Fin n → Rat) : 0 ≤ vsum (fun i => f i * f i) :=
  vsum_nonneg _ (fun i => rat_sq_nonneg (f i))

theorem vsum_sq_eq_zero :
    ∀ {n : Nat} (f : Fin n → Rat), vsum (fun i => f i * f i) = 0 → ∀ i, f i = 0
  | 0, _, _ => fun i => Fin.elim0 i
  | n + 1, f, h => by
    have hsplit :
        f (Fin.last n) * f (Fin.last n) +
          vsum (fun i : Fin n => f i.castSucc * f i.castSucc) = 0 := by
      simpa [vsum_succ] using h
    have hparts :=
      add_nonneg_eq_zero (rat_sq_nonneg _) (vsum_sq_nonneg _) hsplit
    have hprefix := vsum_sq_eq_zero _ hparts.2
    intro i
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
    · have i_eq : i = (Fin.castLT i hlt).castSucc := (Fin.castSucc_castLT i hlt).symm
      rw [i_eq]
      exact hprefix _
    · have i_eq : i = Fin.last n := Fin.eq_of_val_eq (by simp [Fin.val_last, heq])
      rw [i_eq]
      exact mul_self_eq_zero hparts.1

theorem dot_zero_right {n : Nat} (x : Vec n) : dot x (fun _ => 0) = 0 := by
  unfold dot
  have hterm : ∀ i, x i * (0 : Rat) = 0 := fun i => Rat.mul_zero (x i)
  rw [vsum_congr hterm, vsum_zeros]

theorem dot_add_left {n : Nat} (x y z : Vec n) :
    dot (addVec x y) z = dot x z + dot y z := by
  unfold dot addVec
  have hterm : ∀ i, (x i + y i) * z i = x i * z i + y i * z i := fun _ => by grind
  rw [vsum_congr hterm, vsum_add]

theorem dot_add_right {n : Nat} (x y z : Vec n) :
    dot x (addVec y z) = dot x y + dot x z := by
  unfold dot addVec
  have hterm : ∀ i, x i * (y i + z i) = x i * y i + x i * z i := fun _ => by grind
  rw [vsum_congr hterm, vsum_add]

theorem dot_smul_right {n : Nat} (c : Rat) (x y : Vec n) :
    dot x (smulVec c y) = c * dot x y := by
  unfold dot smulVec
  have hterm : ∀ i, x i * (c * y i) = c * (x i * y i) := fun _ => by grind
  rw [vsum_congr hterm, vsum_mul_left]

theorem dot_smul_left {n : Nat} (c : Rat) (x y : Vec n) :
    dot (smulVec c x) y = c * dot x y := by
  unfold dot smulVec
  have hterm : ∀ i, c * x i * y i = c * (x i * y i) := fun _ => by grind
  rw [vsum_congr hterm, vsum_mul_left]

theorem gram_comm {r c : Nat} (matrix : Mat r c) (i j : Fin c) :
    gram matrix i j = gram matrix j i := by
  unfold gram
  refine vsum_congr ?_
  intro k
  grind

theorem applyGram_coord {r c : Nat} (matrix : Mat r c) (x : Vec c) (i : Fin c) :
    applyGram matrix x i = vsum (fun k => matrix k i * mulVec matrix x k) := by
  unfold applyGram dot gram mulVec
  have hpull :
      vsum (fun j => (vsum (fun k => matrix k i * matrix k j)) * x j) =
        vsum (fun j => vsum (fun k => (matrix k i * matrix k j) * x j)) := by
    refine vsum_congr ?_
    intro j
    exact (vsum_mul_right (fun k => matrix k i * matrix k j) (x j)).symm
  rw [hpull, vsum_swap]
  refine vsum_congr ?_
  intro k
  unfold dot
  rw [← vsum_mul_left]
  refine vsum_congr ?_
  intro j
  exact Rat.mul_assoc (matrix k i) (matrix k j) (x j)

theorem dot_apply_eq_obs {r c : Nat} (matrix : Mat r c) (x : Vec c) :
    dot x (applyGram matrix x) = dot (mulVec matrix x) (mulVec matrix x) := by
  unfold dot
  have hcoord : ∀ i, x i * applyGram matrix x i =
      x i * vsum (fun k => matrix k i * mulVec matrix x k) := by
    intro i
    exact congrArg (fun t => x i * t) (applyGram_coord matrix x i)
  rw [vsum_congr hcoord]
  have hpull :
      vsum (fun i => x i * vsum (fun k => matrix k i * mulVec matrix x k)) =
        vsum (fun i => vsum (fun k => x i * (matrix k i * mulVec matrix x k))) := by
    refine vsum_congr ?_
    intro i
    exact (vsum_mul_left (x i) _).symm
  rw [hpull, vsum_swap]
  refine vsum_congr ?_
  intro k
  unfold mulVec dot
  rw [← vsum_mul_right]
  refine vsum_congr ?_
  intro i
  exact calc
    x i * (matrix k i * mulVec matrix x k)
        = (x i * matrix k i) * mulVec matrix x k := (Rat.mul_assoc (x i) (matrix k i) _).symm
    _ = (matrix k i * x i) * mulVec matrix x k := by rw [Rat.mul_comm (x i) (matrix k i)]

theorem gram_kernel_iff {r c : Nat} (matrix : Mat r c) (x : Vec c) :
    applyGram matrix x = (fun _ => (0 : Rat)) ↔ mulVec matrix x = (fun _ => (0 : Rat)) := by
  constructor
  · intro hhidden
    have hsq : dot (mulVec matrix x) (mulVec matrix x) = 0 := by
      rw [← dot_apply_eq_obs, hhidden, dot_zero_right]
    have hcoords := vsum_sq_eq_zero (mulVec matrix x) (by
      unfold dot at hsq
      exact hsq)
    funext i
    exact hcoords i
  · intro hhidden
    funext i
    rw [applyGram_coord]
    have hterm : ∀ k, matrix k i * mulVec matrix x k = 0 := by
      intro k
      rw [congrFun hhidden k, Rat.mul_zero]
    rw [vsum_congr hterm, vsum_zeros]

theorem gram_detectable_iff {r c : Nat} (matrix : Mat r c) (x : Vec c) :
    applyGram matrix x ≠ (fun _ => (0 : Rat)) ↔ mulVec matrix x ≠ (fun _ => (0 : Rat)) := by
  constructor
  · intro hseen hhidden
    exact hseen ((gram_kernel_iff matrix x).mpr hhidden)
  · intro hseen hhidden
    exact hseen ((gram_kernel_iff matrix x).mp hhidden)

def quad {n : Nat} (rows : Mat n n) (x : Vec n) : Rat :=
  dot x (fun i => dot (rows i) x)

theorem dot_sym_comm {n : Nat} (rows : Mat n n)
    (hsym : ∀ i j, rows i j = rows j i) (x s : Vec n) :
    dot x (fun i => dot (rows i) s) = dot s (fun i => dot (rows i) x) := by
  unfold dot
  have hpull :
      vsum (fun i => x i * vsum (fun j => rows i j * s j)) =
        vsum (fun i => vsum (fun j => x i * (rows i j * s j))) := by
    refine vsum_congr ?_
    intro i
    exact (vsum_mul_left (x i) (fun j => rows i j * s j)).symm
  rw [hpull, vsum_swap]
  refine vsum_congr ?_
  intro j
  change vsum (fun i => x i * (rows i j * s j)) = s j * vsum (fun i => rows j i * x i)
  have hterm : ∀ i, x i * (rows i j * s j) = s j * (rows j i * x i) := by
    intro i
    have hrow : rows i j = rows j i := hsym i j
    grind
  rw [vsum_congr hterm, vsum_mul_left]

theorem quad_expand {n : Nat} (rows : Mat n n)
    (hsym : ∀ i j, rows i j = rows j i) (x s : Vec n) :
    quad rows (addVec x s) =
      quad rows x + dot x (fun i => dot (rows i) s) +
        dot s (fun i => dot (rows i) x) + quad rows s := by
  unfold quad
  have hmul : (fun i => dot (rows i) (addVec x s)) =
      addVec (fun i => dot (rows i) x) (fun i => dot (rows i) s) := by
    funext i
    exact dot_add_right (rows i) x s
  have hcross := dot_sym_comm rows hsym x s
  rw [hmul, dot_add_left, dot_add_right, dot_add_right, hcross]
  grind

def energy {r c : Nat} (matrix : Mat r c) (x : Vec c) : Rat :=
  (1 / 2) * quad (gram matrix) (x)

theorem energy_centered_cleared {r c : Nat} (matrix : Mat r c) (x d : Vec c) (step : Rat) :
    quad (gram matrix) (addVec x (smulVec step d)) -
        quad (gram matrix) (subVec x (smulVec step d)) =
      (4 * step) * dot d (applyGram matrix x) := by
  have hsym : ∀ i j, gram matrix i j = gram matrix j i := fun i j => gram_comm matrix i j
  have hadd := quad_expand (gram matrix) hsym x (smulVec step d)
  have hsubvec : subVec x (smulVec step d) = addVec x (smulVec (-step) d) := by
    funext i
    unfold subVec addVec smulVec
    grind
  have hsub := quad_expand (gram matrix) hsym x (smulVec (-step) d)
  have hsmul_quad : ∀ c, quad (gram matrix) (smulVec c d) = (c * c) * quad (gram matrix) d := by
    intro c
    unfold quad
    rw [dot_smul_left]
    have hrow : (fun i => dot (gram matrix i) (smulVec c d)) =
        smulVec c (fun i => dot (gram matrix i) d) := by
      funext i
      exact dot_smul_right c (gram matrix i) d
    rw [hrow, dot_smul_right]
    grind
  have hcross : dot (smulVec step d) (fun i => dot (gram matrix i) x) =
      step * dot d (applyGram matrix x) := by
    rw [dot_smul_left]
    rfl
  have hcross_neg : dot (smulVec (-step) d) (fun i => dot (gram matrix i) x) =
      (-step) * dot d (applyGram matrix x) := by
    rw [dot_smul_left]
    rfl
  have hx_cross : dot x (fun i => dot (gram matrix i) (smulVec step d)) =
      step * dot d (applyGram matrix x) := by
    have hfun : (fun i => dot (gram matrix i) (smulVec step d)) =
        smulVec step (applyGram matrix d) := by
      funext i
      unfold applyGram
      exact dot_smul_right step (gram matrix i) d
    rw [hfun, dot_smul_right]
    unfold applyGram
    rw [dot_sym_comm (gram matrix) hsym x d]
  have hx_cross_neg : dot x (fun i => dot (gram matrix i) (smulVec (-step) d)) =
      (-step) * dot d (applyGram matrix x) := by
    have hfun : (fun i => dot (gram matrix i) (smulVec (-step) d)) =
        smulVec (-step) (applyGram matrix d) := by
      funext i
      unfold applyGram
      exact dot_smul_right (-step) (gram matrix i) d
    rw [hfun, dot_smul_right]
    unfold applyGram
    rw [dot_sym_comm (gram matrix) hsym x d]
  rw [hadd, hsubvec, hsub, hsmul_quad, hsmul_quad, hcross, hcross_neg, hx_cross, hx_cross_neg]
  grind

theorem centered_directional_identity
    {r c : Nat} (matrix : Mat r c) (x d : Vec c) {step : Rat} (hstep : step ≠ 0) :
    (energy matrix (addVec x (smulVec step d)) -
        energy matrix (subVec x (smulVec step d))) / (2 * step) =
      dot d (applyGram matrix x) := by
  unfold energy
  have htwo : (2 : Rat) ≠ 0 := by decide
  have hden : 2 * step ≠ 0 := by
    intro h
    rcases (Rat.mul_eq_zero.mp h) with h2 | hs
    · exact htwo h2
    · exact hstep hs
  have hdiff :
      (1 / 2) * quad (gram matrix) (addVec x (smulVec step d)) -
          (1 / 2) * quad (gram matrix) (subVec x (smulVec step d)) =
        (1 / 2) * (quad (gram matrix) (addVec x (smulVec step d)) -
          quad (gram matrix) (subVec x (smulVec step d))) := by
    grind
  rw [hdiff, energy_centered_cleared]
  have hscale :
      (1 / 2) * ((4 * step) * dot d (applyGram matrix x)) =
        (2 * step) * dot d (applyGram matrix x) := by
    grind
  rw [hscale, Rat.div_def, Rat.mul_comm (2 * step) (dot d (applyGram matrix x)),
    Rat.mul_assoc, Rat.mul_inv_cancel _ hden, Rat.mul_one]

def extendSign {n : Nat} (prefixSign : Vec n) (bit : Rat) : Vec (n + 1) :=
  fun i => Fin.lastCases bit prefixSign i

def signSum : {n : Nat} → (Vec n → Rat) → Rat
  | 0, g => g (fun i => Fin.elim0 i)
  | _ + 1, g =>
      signSum (fun prefixSign => g (extendSign prefixSign 1)) +
        signSum (fun prefixSign => g (extendSign prefixSign (-1)))

def twoPow : Nat → Rat
  | 0 => 1
  | n + 1 => twoPow n + twoPow n

theorem twoPow_nonneg : ∀ n : Nat, 0 ≤ twoPow n
  | 0 => Rat.le_refl
  | n + 1 => by
    rw [twoPow]
    exact Rat.add_nonneg (twoPow_nonneg n) (twoPow_nonneg n)

theorem twoPow_ne_zero : ∀ n : Nat, twoPow n ≠ 0
  | 0 => by decide
  | n + 1 => by
    intro h
    rw [twoPow] at h
    exact twoPow_ne_zero n (add_nonneg_eq_zero (twoPow_nonneg n) (twoPow_nonneg n) h).1

theorem signSum_zero : ∀ {n : Nat}, signSum (fun _ : Vec n => (0 : Rat)) = 0
  | 0 => rfl
  | _ + 1 => by
    rw [signSum, signSum_zero]
    exact Rat.add_zero (0 : Rat)

theorem signSum_congr :
    ∀ {n : Nat} {g h : Vec n → Rat}, (∀ sign, g sign = h sign) → signSum g = signSum h
  | 0, _, _, h => h _
  | n + 1, _, _, heq => by
    rw [signSum, signSum]
    rw [signSum_congr (fun prefixSign => heq (extendSign prefixSign 1))]
    rw [signSum_congr (fun prefixSign => heq (extendSign prefixSign (-1)))]

theorem signSum_add :
    ∀ {n : Nat} (g h : Vec n → Rat),
      signSum (fun sign => g sign + h sign) = signSum g + signSum h
  | 0, g, h => by
    change g (fun i => Fin.elim0 i) + h (fun i => Fin.elim0 i) =
      g (fun i => Fin.elim0 i) + h (fun i => Fin.elim0 i)
    rfl
  | n + 1, g, h => by
    rw [signSum, signSum, signSum]
    rw [signSum_add (fun prefixSign => g (extendSign prefixSign 1))
      (fun prefixSign => h (extendSign prefixSign 1))]
    rw [signSum_add (fun prefixSign => g (extendSign prefixSign (-1)))
      (fun prefixSign => h (extendSign prefixSign (-1)))]
    grind

theorem signSum_mul_left :
    ∀ {n : Nat} (c : Rat) (g : Vec n → Rat), signSum (fun δ => c * g δ) = c * signSum g
  | 0, _, _ => rfl
  | n + 1, c, g => by
    rw [signSum, signSum]
    rw [signSum_mul_left c (fun prefixSign => g (extendSign prefixSign 1))]
    rw [signSum_mul_left c (fun prefixSign => g (extendSign prefixSign (-1)))]
    grind

theorem signSum_const : ∀ {n : Nat}, signSum (fun _ : Vec n => (1 : Rat)) = twoPow n
  | 0 => rfl
  | n + 1 => by
    rw [signSum, twoPow, signSum_const]

theorem signSum_coordinate : ∀ {n : Nat} (i : Fin n), signSum (fun sign : Vec n => sign i) = 0
  | n + 1, i => by
    rw [signSum]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
    · have i_eq : i = (Fin.castLT i hlt).castSucc := (Fin.castSucc_castLT i hlt).symm
      rw [i_eq]
      simp only [extendSign, Fin.lastCases_castSucc]
      rw [signSum_coordinate]
      exact Rat.add_zero (0 : Rat)
    · have i_eq : i = Fin.last n := Fin.eq_of_val_eq (by simp [Fin.val_last, heq])
      rw [i_eq]
      simp only [extendSign, Fin.lastCases_last]
      have hneg : signSum (fun _ : Vec n => (-1 : Rat)) = (-1) * twoPow n := by
        have hfun : (fun _ : Vec n => (-1 : Rat)) = (fun _ => (-1) * (1 : Rat)) := by
          funext
          grind
        rw [hfun, signSum_mul_left, signSum_const]
      rw [signSum_const, hneg]
      grind

theorem castSucc_ne_last {n : Nat} (j : Fin n) : j.castSucc ≠ Fin.last n := by
  intro hsame
  have hval : (j : Nat) = n := by
    simpa [Fin.val_castSucc, Fin.val_last] using congrArg Fin.val hsame
  exact absurd hval (Nat.ne_of_lt j.isLt)

theorem signSum_product :
    ∀ {n : Nat} (i j : Fin n),
      signSum (fun δ : Vec n => δ i * δ j) = if i = j then twoPow n else 0
  | n + 1, i, j => by
    rw [signSum]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hi | hi
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hj | hj
      · have i_eq : i = (Fin.castLT i hi).castSucc := (Fin.castSucc_castLT i hi).symm
        have j_eq : j = (Fin.castLT j hj).castSucc := (Fin.castSucc_castLT j hj).symm
        rw [i_eq, j_eq]
        simp only [extendSign, Fin.lastCases_castSucc]
        rw [signSum_product]
        by_cases hidx : Fin.castLT i hi = Fin.castLT j hj
        · have hij : i = j := by
            rw [i_eq, j_eq, hidx]
          simp [hij, twoPow]
        · have hcast : (Fin.castLT i hi).castSucc ≠ (Fin.castLT j hj).castSucc := by
            intro hsame
            exact hidx (Fin.castSucc_inj.mp hsame)
          rw [ite_eq_right hcast, ite_eq_right hidx]
          exact Rat.add_zero (0 : Rat)
      · have i_eq : i = (Fin.castLT i hi).castSucc := (Fin.castSucc_castLT i hi).symm
        have j_eq : j = Fin.last n := Fin.eq_of_val_eq (by simp [Fin.val_last, hj])
        have hne : (Fin.castLT i hi).castSucc ≠ Fin.last n :=
          castSucc_ne_last (Fin.castLT i hi)
        rw [i_eq, j_eq, ite_eq_right hne]
        simp only [extendSign, Fin.lastCases_castSucc, Fin.lastCases_last]
        have hone : signSum (fun prefixSign => prefixSign (Fin.castLT i hi) * (1 : Rat)) =
            signSum (fun prefixSign => prefixSign (Fin.castLT i hi)) := by
          refine signSum_congr ?_
          intro prefixSign
          grind
        have hneg : signSum (fun prefixSign => prefixSign (Fin.castLT i hi) * (-1)) =
            (-1) * signSum (fun prefixSign => prefixSign (Fin.castLT i hi)) := by
          have hfun : (fun prefixSign : Vec n => prefixSign (Fin.castLT i hi) * (-1)) =
              (fun prefixSign => (-1) * prefixSign (Fin.castLT i hi)) := by
            funext prefixSign
            grind
          rw [hfun, signSum_mul_left]
        rw [hone, hneg, signSum_coordinate]
        grind
    · have i_eq : i = Fin.last n := Fin.eq_of_val_eq (by simp [Fin.val_last, hi])
      rw [i_eq]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hj | hj
      · have j_eq : j = (Fin.castLT j hj).castSucc := (Fin.castSucc_castLT j hj).symm
        have hne : Fin.last n ≠ (Fin.castLT j hj).castSucc :=
          (castSucc_ne_last (Fin.castLT j hj)).symm
        rw [j_eq, ite_eq_right hne]
        simp only [extendSign, Fin.lastCases_last, Fin.lastCases_castSucc]
        have hone : signSum (fun prefixSign => (1 : Rat) * prefixSign (Fin.castLT j hj)) =
            signSum (fun prefixSign => prefixSign (Fin.castLT j hj)) := by
          refine signSum_congr ?_
          intro prefixSign
          grind
        rw [hone, signSum_mul_left, signSum_coordinate]
        grind
      · have j_eq : j = Fin.last n := Fin.eq_of_val_eq (by simp [Fin.val_last, hj])
        rw [j_eq]
        simp only [extendSign, Fin.lastCases_last]
        rw [ite_true, twoPow]
        have hone : signSum (fun _ : Vec n => (1 : Rat) * 1) = twoPow n := by
          have hfun : (fun _ : Vec n => (1 : Rat) * (1 : Rat)) = (fun _ => (1 : Rat)) := by
            funext
            grind
          rw [hfun, signSum_const]
        have hneg : signSum (fun _ : Vec n => (-1 : Rat) * (-1)) = twoPow n := by
          have hfun : (fun _ : Vec n => (-1 : Rat) * (-1)) = (fun _ => (1 : Rat)) := by
            funext
            grind
          rw [hfun, signSum_const]
        rw [hone, hneg]

theorem signSum_vsum :
    ∀ {n m : Nat} (f : Vec n → Fin m → Rat),
      signSum (fun sign => vsum (fun j => f sign j)) =
        vsum (fun j => signSum (fun sign => f sign j))
  | _, 0, f => by
    have hzero : (fun sign => vsum (fun j : Fin 0 => f sign j)) = (fun _ => (0 : Rat)) := by
      funext sign
      rfl
    rw [hzero, signSum_zero]
    rfl
  | _, m + 1, f => by
    have hsplit : ∀ sign, vsum (fun j => f sign j) =
        f sign (Fin.last m) + vsum (fun j : Fin m => f sign j.castSucc) := fun sign => vsum_succ _
    rw [signSum_congr hsplit, signSum_add, signSum_vsum, vsum_succ]

theorem vsum_slot :
    ∀ {n : Nat} (v : Vec n) (i : Fin n) (c : Rat),
      vsum (fun j => v j * (if j = i then c else 0)) = v i * c
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, v, i, c => by
    rw [vsum_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
    · have i_eq : i = (Fin.castLT i hlt).castSucc := (Fin.castSucc_castLT i hlt).symm
      have hne : Fin.last n ≠ i := by
        rw [i_eq]
        exact (castSucc_ne_last (Fin.castLT i hlt)).symm
      rw [ite_eq_right hne, Rat.mul_zero, Rat.zero_add]
      have hprefix : vsum (fun j : Fin n =>
          v j.castSucc * (if j.castSucc = i then c else 0)) =
          vsum (fun j : Fin n => v j.castSucc * (if j = Fin.castLT i hlt then c else 0)) := by
        refine vsum_congr ?_
        intro j
        by_cases hj : j = Fin.castLT i hlt
        · rw [hj, ite_eq_left i_eq.symm, ite_eq_left rfl]
        · have hjs : j.castSucc ≠ i := by
            intro hsame
            apply hj
            apply Fin.castSucc_inj.mp
            rw [i_eq] at hsame
            exact hsame
          rw [ite_eq_right hjs, ite_eq_right hj, Rat.mul_zero]
      rw [hprefix, vsum_slot (fun j => v j.castSucc) (Fin.castLT i hlt) c]
      exact congrArg (fun t => v t * c) i_eq.symm
    · have i_eq : i = Fin.last n := Fin.eq_of_val_eq (by simp [Fin.val_last, heq])
      rw [i_eq]
      have hprefix : vsum (fun j : Fin n =>
          v j.castSucc * (if j.castSucc = Fin.last n then c else 0)) = 0 := by
        refine (vsum_congr ?_).trans vsum_zeros
        intro j
        rw [ite_eq_right (castSucc_ne_last j), Rat.mul_zero]
      rw [hprefix, Rat.add_zero, ite_eq_left rfl]

theorem sign_average_coordinate {n : Nat} (v : Vec n) (i : Fin n) :
    signSum (fun sign => dot sign v * sign i) = twoPow n * v i := by
  unfold dot
  have hterm : ∀ sign : Vec n, vsum (fun j => sign j * v j) * sign i =
      vsum (fun j => v j * (sign j * sign i)) := by
    intro sign
    rw [← vsum_mul_right]
    refine vsum_congr ?_
    intro j
    grind
  rw [signSum_congr hterm, signSum_vsum]
  have hcol : ∀ j, signSum (fun sign : Vec n => v j * (sign j * sign i)) =
      v j * (if j = i then twoPow n else 0) := by
    intro j
    rw [signSum_mul_left, signSum_product]
  rw [vsum_congr hcol, vsum_slot, Rat.mul_comm]

theorem sign_cube_recovers
    {r c : Nat} (matrix : Mat r c) (x : Vec c) {step : Rat} (hstep : step ≠ 0) (i : Fin c) :
    signSum (fun sign =>
      ((energy matrix (addVec x (smulVec step sign)) -
          energy matrix (subVec x (smulVec step sign))) / (2 * step)) * sign i) /
      twoPow c =
    applyGram matrix x i := by
  have hterm : ∀ sign : Vec c,
      ((energy matrix (addVec x (smulVec step sign)) -
          energy matrix (subVec x (smulVec step sign))) / (2 * step)) * sign i =
        dot sign (applyGram matrix x) * sign i := by
    intro sign
    rw [centered_directional_identity matrix x sign hstep]
  rw [signSum_congr hterm, sign_average_coordinate, Rat.div_def,
    Rat.mul_comm (twoPow c) (applyGram matrix x i), Rat.mul_assoc,
    Rat.mul_inv_cancel _ (twoPow_ne_zero c), Rat.mul_one]

end LGGRVI


```

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/lean4/lakefile.lean.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/lean4/lakefile.lean`
- sha256: `153d3b53aacf4f0201daa4f6d60d58ff4bcb47f0675da5e9c8c9efd10481ebfa`
- words: 21

```lean
import Lake
open Lake DSL

package «lggr_vi» where
  version := v!"0.1.0"

@[default_target]
lean_lib «LGGRVI» where
  srcDir := "."
  roots := #[`Core]

```

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/scripts/build_deposit_zip.py.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/scripts/build_deposit_zip.py`
- sha256: `c2bccfff8799a2d68bd753b390f01286f6d648f68d730e4ed8481ec0026d6372`
- words: 451

```python
#!/usr/bin/env python3
"""Build the deterministic public archive from the SHA256SUMS-pinned set."""

from __future__ import annotations

import hashlib
import re
import sys
import zipfile
from pathlib import Path, PurePosixPath


ROOT = Path(__file__).resolve().parent.parent
SUMS = ROOT / "SHA256SUMS"
RELEASE_DATE = "2026-10-15"
ARCHIVE_NAME = f"{ROOT.name}_{RELEASE_DATE}.zip"
ZIP_DATE = (2026, 10, 15, 0, 0, 0)
PUBLIC_NOTEBOOKS = {
    "jupyter_notebooks/01_observation_blind_spots.ipynb",
    "jupyter_notebooks/02_adjoint_probes_and_falsifiers.ipynb",
}


def sha256_of(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _validated_manifest_path(relative: str, line_number: int, root: Path) -> Path:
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
    candidate = root.joinpath(*pure.parts)
    try:
        candidate.resolve().relative_to(root.resolve())
    except ValueError:
        unsafe = True
    if candidate.is_symlink():
        unsafe = True
    if unsafe:
        raise ValueError(
            f"SHA256SUMS line {line_number} has unsafe path {relative!r}"
        )
    return candidate


def parse_sums(
    sums_path: Path = SUMS, root: Path = ROOT
) -> list[tuple[str, str]]:
    if not sums_path.is_file():
        raise ValueError("SHA256SUMS is missing; run scripts/regen_sha256sums.py")

    entries: list[tuple[str, str]] = []
    seen: set[str] = set()
    for line_number, raw in enumerate(
        sums_path.read_text(encoding="utf-8").splitlines(), start=1
    ):
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2 or re.fullmatch(r"[0-9a-fA-F]{64}", parts[0]) is None:
            raise ValueError(f"SHA256SUMS line {line_number} is malformed: {raw!r}")
        relative = parts[1].strip().lstrip("*")
        _validated_manifest_path(relative, line_number, root)
        key = relative.casefold()
        if key in seen:
            raise ValueError(f"SHA256SUMS lists {relative} more than once")
        seen.add(key)
        entries.append((relative, parts[0].lower()))
    return entries


def main(argv: list[str]) -> int:
    try:
        entries = parse_sums()
    except ValueError as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1

    problems: list[str] = []
    names = {relative for relative, _ in entries}
    notebooks = {name for name in names if name.endswith(".ipynb")}
    if notebooks != PUBLIC_NOTEBOOKS:
        problems.append(
            f"public notebook set mismatch: expected {sorted(PUBLIC_NOTEBOOKS)}, "
            f"got {sorted(notebooks)}"
        )
    if any(name.startswith("research/legacy_omnibus/") for name in names):
        problems.append("research/legacy_omnibus is forbidden in the public archive")
    for relative, expected in entries:
        path = ROOT / relative
        if not path.is_file():
            problems.append(f"missing: {relative}")
        elif sha256_of(path) != expected:
            problems.append(f"hash mismatch: {relative}")
    if problems:
        for problem in problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        print("refusing to build an archive from an invalid pinned tree")
        return 1

    if "--out" in argv:
        try:
            output = Path(argv[argv.index("--out") + 1])
        except IndexError:
            print("FAIL: --out requires a path", file=sys.stderr)
            return 1
    else:
        output = ROOT / ARCHIVE_NAME
    output.parent.mkdir(parents=True, exist_ok=True)
    prefix = ROOT.name

    with zipfile.ZipFile(
        output,
        "w",
        compression=zipfile.ZIP_DEFLATED,
        compresslevel=9,
    ) as archive:
        for relative, _ in sorted(entries) + [("SHA256SUMS", "")]:
            info = zipfile.ZipInfo(f"{prefix}/{relative}", date_time=ZIP_DATE)
            info.create_system = 3
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, (ROOT / relative).read_bytes())

    print(
        f"wrote {output} -- {len(entries) + 1} files, "
        f"{output.stat().st_size / 1024:.0f} KiB"
    )
    print("contains exactly the pinned public set; legacy, caches, and build output are excluded")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/scripts/build_paper_artifacts.py.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/scripts/build_paper_artifacts.py`
- sha256: `c40a65f8e7ca1c1b5527b0820b1a37cd3dc97af556fd10a1c4c0d5ff6ad8a58b`
- words: 792

```python
"""Build Paper VI with shared pdfLaTeX style."""

from __future__ import annotations

import argparse
import hashlib
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


PACKAGE_ROOT = Path(__file__).resolve().parents[1]
PAPER_STEM = "lggr_vi_nonlinear_aggregation_and_adjoint_probing"
RELEASE_DATE = "2026-10-15"
PAPER_MD = PACKAGE_ROOT / f"{PAPER_STEM}.md"
BUNDLED_PREAMBLE = PACKAGE_ROOT / "scripts" / "obstruction-preamble.tex"
TEX_OUT = PACKAGE_ROOT / f"{PAPER_STEM}.tex"
PDF_OUT = PACKAGE_ROOT / f"{PAPER_STEM}.pdf"
BUILD_LOG_NAME = f"{PAPER_STEM}-{RELEASE_DATE}-pdflatex.log"
FIGURES = (
    "figure_1_kernel_and_adjoint.png",
    "figure_2_sign_probe_error.png",
)

# Noon UTC keeps the calendar date on 2026-10-15 in both UTC and North
# American time zones while remaining deterministic.
SOURCE_EPOCH = 1760529600
SHARED_PREAMBLE_SHA256 = (
    "050ff13b2c82b6136fc4bbd9b2fc160fc0483ff7f96508277697b0316c584158"
)


def shared_preamble() -> Path | None:
    """Locate the live obstruction-paper-kit preamble when available."""

    for ancestor in (PACKAGE_ROOT, *PACKAGE_ROOT.parents):
        for subpath in ("coda_atlas", "coda_university"):
            candidate = (
                ancestor
                / subpath
                / "_kits"
                / "obstruction_paper_kit"
                / "obstruction_preamble.tex"
            )
            if candidate.is_file():
                return candidate
    return None


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sync_shared_preamble() -> Path:
    """Use the hash-bound live kit, with an exact bundled archive fallback."""

    source = shared_preamble()
    if source is not None:
        observed = sha256_of(source)
        if observed != SHARED_PREAMBLE_SHA256:
            raise SystemExit(
                "BLOCKED: shared obstruction preamble changed; review and re-pin "
                f"its hash (expected {SHARED_PREAMBLE_SHA256}, got {observed})"
            )
        source_bytes = source.read_bytes()
        if not BUNDLED_PREAMBLE.is_file() or BUNDLED_PREAMBLE.read_bytes() != source_bytes:
            BUNDLED_PREAMBLE.write_bytes(source_bytes)
        print(f"Shared preamble: {source} ({observed})")

    if not BUNDLED_PREAMBLE.is_file():
        raise SystemExit(
            "BLOCKED: neither the live nor bundled obstruction preamble is available"
        )
    bundled_hash = sha256_of(BUNDLED_PREAMBLE)
    if bundled_hash != SHARED_PREAMBLE_SHA256:
        raise SystemExit(
            "BLOCKED: bundled obstruction preamble does not match the canonical "
            f"hash (expected {SHARED_PREAMBLE_SHA256}, got {bundled_hash})"
        )
    if source is None:
        print(
            "Shared preamble: live CODA tree unavailable; using exact bundled copy "
            f"({bundled_hash})"
        )
    return BUNDLED_PREAMBLE


def need(tool: str) -> str:
    """Resolve a build tool, including standard per-user Windows installs."""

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
    preamble = sync_shared_preamble()
    command = [
        pandoc,
        "--from",
        (
            "markdown+tex_math_dollars+tex_math_single_backslash+pipe_tables"
            "+raw_tex+backtick_code_blocks+fenced_code_attributes"
        ),
        "--include-in-header",
        str(preamble),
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
        "-V",
        "title-meta=Blind Spots Under Nonlinear Aggregation and Adjoint Probing",
        "-V",
        "author-meta=Jeremy H. Carroll",
        "-V",
        "keywords=observation operator, kernel, nonlinear aggregation, Gram operator, adjoint probing, singular values, Lean 4",
        "-V",
        "pdftitle=Blind Spots Under Nonlinear Aggregation and Adjoint Probing",
        "-V",
        "pdfauthor=Jeremy H. Carroll",
        "-V",
        "pdfkeywords=observation operator, kernel, nonlinear aggregation, Gram operator, adjoint probing, singular values, Lean 4",
        "-V",
        "pdfsubject=Finite observation blind spots, Gram response, and adjoint probing",
        "-M",
        f"date={RELEASE_DATE}",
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
    stderr = run.stderr.decode("utf-8", errors="replace")
    if run.returncode != 0:
        raise SystemExit(
            "pandoc failed:\n"
            + run.stdout.decode("utf-8", errors="replace")
            + stderr
        )
    for line in stderr.strip().splitlines()[:10]:
        if line.strip():
            print(f"    pandoc: {line}")

    destination.write_bytes(
        destination.read_bytes().replace(b"\r\n", b"\n").replace(b"\r", b"\n")
    )
    return destination


def build_pdf(tex: Path, destination: Path, log_destination: Path) -> Path:
    pdflatex = need("pdflatex")
    environment = dict(os.environ)
    environment["SOURCE_DATE_EPOCH"] = str(SOURCE_EPOCH)
    environment["FORCE_SOURCE_DATE"] = "1"

    with tempfile.TemporaryDirectory(prefix="lggr-vi-pdf-") as raw_tmp:
        temporary = Path(raw_tmp)
        working_tex = temporary / tex.name
        shutil.copyfile(tex, working_tex)
        temporary_figures = temporary / "figures"
        temporary_figures.mkdir()
        for figure_name in FIGURES:
            shutil.copyfile(
                PACKAGE_ROOT / "figures" / figure_name,
                temporary_figures / figure_name,
            )

        final_log = ""
        for pass_number in (1, 2):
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
            if run.returncode != 0:
                log = temporary / f"{working_tex.stem}.log"
                tail = ""
                if log.exists():
                    tail = "\n".join(
                        log.read_text(
                            encoding="utf-8", errors="replace"
                        ).splitlines()[-50:]
                    )
                raise SystemExit(
                    f"pdflatex pass {pass_number} failed:\n{tail}\n{transcript[-2000:]}"
                )
            log = temporary / f"{working_tex.stem}.log"
            final_log = log.read_text(encoding="utf-8", errors="replace")
            serious_markers = (
                "Missing character:",
                "Unable to load picture or PDF file",
                "ignored error:",
                "Overfull \\hbox",
                "Overfull \\vbox",
                "Float too large for page",
                "Dimension too large",
            )
            observed = [
                marker
                for marker in serious_markers
                if marker in transcript or marker in final_log
            ]
            if observed:
                raise SystemExit(
                    f"pdflatex pass {pass_number} emitted release-blocking diagnostics: "
                    + ", ".join(observed)
                )

        shutil.copyfile(temporary / f"{tex.stem}.pdf", destination)
        log_destination.parent.mkdir(parents=True, exist_ok=True)
        log_destination.write_text(final_log, encoding="utf-8", newline="\n")
    print(f"Build log: {log_destination}")
    print("Layout diagnostics: no missing glyphs, clipping markers, or overfull boxes")
    return destination


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex-only", action="store_true")
    parser.add_argument(
        "--output-dir",
        type=Path,
        help="write TeX, PDF, and the build log to this directory",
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
    print("Build complete.")


if __name__ == "__main__":
    main()

```

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/scripts/capture_axiom_report.py.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/scripts/capture_axiom_report.py`
- sha256: `5e5577cfecb2f814686566eee53be750c098dbe99adf29e2de98ec3e9fd3b781`
- words: 165

```python
#!/usr/bin/env python3
"""Capture or verify Paper VI's deterministic theorem-level axiom report."""

from __future__ import annotations

import argparse
import importlib.util
import sys
from pathlib import Path
from types import ModuleType


ROOT = Path(__file__).resolve().parent.parent
REPORT = ROOT / "lean4" / "AXIOM_REPORT.txt"


def load_verifier() -> ModuleType:
    spec = importlib.util.spec_from_file_location(
        "lggr_vi_verify_for_axioms", ROOT / "verify_deposit.py"
    )
    if spec is None or spec.loader is None:
        raise RuntimeError("could not load verify_deposit.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="compare a fresh census with the bundled report without writing",
    )
    args = parser.parse_args(argv)

    verifier = load_verifier()
    report, reports, problems = verifier.capture_axiom_report(ROOT)
    if problems:
        for problem in problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        return 1

    if args.check:
        if not REPORT.is_file():
            print(f"FAIL: missing {REPORT}", file=sys.stderr)
            return 1
        if REPORT.read_text(encoding="utf-8") != report:
            print("FAIL: bundled axiom report is stale", file=sys.stderr)
            return 1
        print(f"axiom report matches {len(reports)} freshly elaborated theorems")
        return 0

    REPORT.write_text(report, encoding="utf-8", newline="\n")
    print(f"wrote {REPORT} from {len(reports)} freshly elaborated theorems")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/100_lggr/060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/scripts/regen_sha256sums.py`
- sha256: `7af61843a45c032e4f36c044b6d3ec7304ba68b30009d1fbe1df5d14b0ac5731`
- words: 379

```python
#!/usr/bin/env python3
"""Deterministically regenerate or verify the public-file manifests.

A hash match certifies only byte identity. It is not evidence for a
mathematical claim in the paper.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path


MANIFEST_NAME = "MANIFEST.sha256"
SUMS_NAME = "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git",
    ".venv",
    "venv",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".ipynb_checkpoints",
    ".lake",
    "dist",
    "build",
    "htmlcov",
    "dev_rips",
    "rt",
    "scratch",
    "legacy_omnibus",
}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".tmp", ".zip"}
EXCLUDED_NAMES = {
    ".coverage",
    MANIFEST_NAME,
    SUMS_NAME,
    "DEPOSIT_CHECKLIST.md",
}
PUBLIC_NOTEBOOKS = {
    "01_observation_blind_spots.ipynb",
    "02_adjoint_probes_and_falsifiers.ipynb",
}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    """Return the exact public-file set in stable path order."""

    output: list[Path] = []
    for path in root.rglob("*"):
        if not path.is_file() or path.is_symlink():
            continue
        relative = path.relative_to(root)
        if any(part in EXCLUDED_DIRS for part in relative.parts):
            continue
        if any(part.endswith(".egg-info") for part in relative.parts):
            continue
        if (
            relative.parts[0] == "jupyter_notebooks"
            and path.suffix == ".ipynb"
            and path.name not in PUBLIC_NOTEBOOKS
        ):
            continue
        if path.suffix in EXCLUDED_SUFFIXES:
            continue
        if path.name in EXCLUDED_NAMES:
            continue
        output.append(path)
    output.sort(key=lambda path: path.relative_to(root).as_posix())
    return output


def sha256_of(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def render(root: Path) -> str:
    lines = [
        f"{sha256_of(path)}  {path.relative_to(root).as_posix()}"
        for path in iter_files(root)
    ]
    return "\n".join(lines) + "\n"


def render_sums(root: Path, manifest: Path) -> str:
    """Render every public file plus the finalized carrier manifest."""

    lines = [
        f"{sha256_of(path)}  {path.relative_to(root).as_posix()}"
        for path in iter_files(root)
    ]
    lines.append(f"{sha256_of(manifest)}  {MANIFEST_NAME}")
    lines.sort(key=lambda line: line.partition("  ")[2])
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
        elif manifest.read_text(encoding="utf-8") != fresh:
            problems.append(f"{MANIFEST_NAME} does not match tree")
        if not sums.is_file():
            problems.append(f"{SUMS_NAME} is missing from {root}")
        elif not problems and sums.read_text(encoding="utf-8") != render_sums(
            root, manifest
        ):
            problems.append(f"{SUMS_NAME} does not match tree")
        for problem in problems:
            print(f"FAIL: {problem}")
        if problems:
            return 1
        count = fresh.count("\n")
        print(
            f"OK: {MANIFEST_NAME} ({count} files) and "
            f"{SUMS_NAME} ({count + 1}) match the tree"
        )
        return 0

    manifest.write_text(fresh, encoding="utf-8", newline="\n")
    sums.write_text(render_sums(root, manifest), encoding="utf-8", newline="\n")
    count = fresh.count("\n")
    print(
        f"wrote {MANIFEST_NAME} ({count} entries) and "
        f"{SUMS_NAME} ({count + 1} entries)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```
