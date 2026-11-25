# code bundle for atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay

Part 1. Unique sources: 16.

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/verify_deposit.py.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/verify_deposit.py`
- sha256: `052f3fa6d435bbb95f64aa299563463a6d75b3d89ee6ba5e18546917b27a0017`
- words: 2685

```python
#!/usr/bin/env python3
"""Verify the complete public deposit for Local Green, Global Red III.

The default checks both checksum manifests, the exact public-file selection,
the paper build, and branch-aware Python coverage. Add --lean to build the
short public Lean target and audit its axiom reports.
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
MANIFEST = ROOT / "SHA256SUMS"
PUBLIC_NOTEBOOKS = {
    "00_start_here.ipynb",
    "01_two_passes_one_failure.ipynb",
    "02_why_zero_can_mislead.ipynb",
    "03_when_paths_compose.ipynb",
    "04_when_grouping_loses_information.ipynb",
    "05_one_record_six_roles.ipynb",
    "06_reviewer_verification.ipynb",
}
PUBLIC_NOTEBOOK_PATHS = frozenset(
    {f"jupyter_notebooks/{name}" for name in PUBLIC_NOTEBOOKS}
)
PUBLIC_LEAN_FILES = {
    "AXIOM_REPORT.txt",
    "Core.lean",
    "check_axioms.lean",
    "lakefile.lean",
    "lake-manifest.json",
    "lean-toolchain",
}
PUBLIC_LEAN_PATHS = frozenset(
    {f"lean4/{name}" for name in PUBLIC_LEAN_FILES}
)
IGNORED_DIR_NAMES = {
    ".git",
    ".venv",
    "venv",
    ".uv-cache",
    ".uv-python",
    "__pycache__",
    ".pytest_cache",
    ".lake",
    "b",
    "scratch",
    ".ipynb_checkpoints",
    ".mypy_cache",
    ".ruff_cache",
    "dev_rips",
    "rt",
    "dist",
    "build",
    "htmlcov",
    "_support",
    "research",
}
DATED_ARCHIVE_NAME = "lggr_iii_epk_gtla_overlay_2026-10-15.zip"
IGNORED_FILE_NAMES = {
    "SHA256SUMS",
    ".coverage",
    "DEPOSIT_CHECKLIST.md",
    "0_lggr_iii_epk_gtla_overlay.pdf",
    "1_lggr_iii_epk_gtla_overlay.zip",
    DATED_ARCHIVE_NAME,
}
REQUIRED_FILES = {
    "LICENSE",
    "LICENSE-CODE",
    "MANIFEST.sha256",
    "README.md",
    "code/epk_gtla_overlay_core.py",
    "code/generate_figures.py",
    "code/run_notebook.py",
    "code/tests/test_epk_gtla_overlay_core.py",
    "code/tests/test_figure_generator.py",
    "code/tests/test_invasive_injections.py",
    "code/tests/test_notebooks.py",
    "code/tests/test_release_contracts.py",
    "docs/claim_code_map.yaml",
    "docs/claim_ir.yaml",
    "docs/descriptions.md",
    "docs/keywords.md",
    "docs/lean_claim_map.md",
    "docs/mutation_audit.md",
    "docs/nonclaims.md",
    "docs/quick_start.md",
    "docs/references.md",
    "jupyter_notebooks/00_start_here.ipynb",
    "jupyter_notebooks/01_two_passes_one_failure.ipynb",
    "jupyter_notebooks/02_why_zero_can_mislead.ipynb",
    "jupyter_notebooks/03_when_paths_compose.ipynb",
    "jupyter_notebooks/04_when_grouping_loses_information.ipynb",
    "jupyter_notebooks/05_one_record_six_roles.ipynb",
    "jupyter_notebooks/06_reviewer_verification.ipynb",
    "lean4/Core.lean",
    "lean4/AXIOM_REPORT.txt",
    "lean4/check_axioms.lean",
    "lean4/lake-manifest.json",
    "lean4/lakefile.lean",
    "lean4/lean-toolchain",
    "lggr_iii_epk_gtla_overlay.md",
    "lggr_iii_epk_gtla_overlay.tex",
    "lggr_iii_epk_gtla_overlay.pdf",
    "lggr_iii_epk_gtla_overlay_change_log.md",
    "lggr_iii_epk_gtla_overlay_claim_ledger.md",
    "public_export/figure_1_one_record_six_roles.pdf",
    "public_export/figure_1_one_record_six_roles.png",
    "public_export/figure_2_finite_defects_and_cancellation.pdf",
    "public_export/figure_2_finite_defects_and_cancellation.png",
    "pyproject.toml",
    "scripts/build_deposit_zip.py",
    "scripts/build_lean_axiom_report.py",
    "scripts/build_paper_artifacts.py",
    "scripts/obstruction-preamble.tex",
    "scripts/regen_sha256sums.py",
    "uv.lock",
    "verify_deposit.py",
    "zenodo_metadata.json",
}
AXIOM_WHITELIST = frozenset({"propext", "Quot.sound", "Classical.choice"})
EXPECTED_AXIOM_REPORTS = 12
MINIMUM_TESTS = 60
CANONICAL_PREAMBLE_SHA256 = (
    "e2a8ac43c7abd8b971916d51e68f126798352d1bc0f2f05e3b2764c8176fb6dd"
)
AXIOM_REPORT_LINE = re.compile(
    r"^'LGGR3\.[^']+' (?:does not depend on any axioms|depends on axioms: .+)$"
)
PRODUCTION_MODULES = (
    "code/epk_gtla_overlay_core.py",
    "code/generate_figures.py",
    "code/run_notebook.py",
)
IDENTITY = {
    "Title": "Local Green, Global Red III",
    "Subtitle": "A finite evaluator overlay across six system roles",
    "Author": "Jeremy H. Carroll",
    "Date": "2026-10-15",
    "Version": "1.5.2",
    "License": "CC-BY-4.0",
}
HANDLE_FILES = (
    "lggr_iii_epk_gtla_overlay_claim_ledger.md",
    "docs/lean_claim_map.md",
    "docs/claim_code_map.yaml",
)


def sha256_of(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _validated_manifest_path(relative: str, number: int, root: Path) -> Path:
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
    current = root
    for part in pure.parts:
        current = current / part
        if current.is_symlink():
            unsafe = True
            break
    candidate = root.joinpath(*pure.parts)
    try:
        candidate.resolve().relative_to(root.resolve())
    except ValueError:
        unsafe = True
    if unsafe:
        raise ValueError(
            f"manifest line {number} has unsafe path {relative!r}"
        )
    return candidate


def parse_manifest(
    path: Path = MANIFEST, root: Path = ROOT
) -> dict[str, str]:
    if not path.is_file():
        raise ValueError(f"manifest is missing: {path.name}")
    entries: dict[str, str] = {}
    for number, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not raw.strip():
            continue
        parts = raw.split(None, 1)
        if len(parts) != 2 or re.fullmatch(r"[0-9a-fA-F]{64}", parts[0]) is None:
            raise ValueError(f"malformed manifest line {number} in {path.name}: {raw!r}")
        relative = parts[1].strip().lstrip("*")
        _validated_manifest_path(relative, number, root)
        if relative.casefold() in {item.casefold() for item in entries}:
            raise ValueError(f"duplicate manifest path in {path.name}: {relative!r}")
        entries[relative] = parts[0].lower()
    return entries


def validate_public_path(relative: str) -> tuple[bool, str]:
    pure = PurePosixPath(relative)
    for part in pure.parts[:-1]:
        if part in IGNORED_DIR_NAMES or part.endswith(".egg-info"):
            return False, f"path contains excluded directory component {part!r}"
    if pure.parts and pure.parts[-1] in IGNORED_DIR_NAMES:
        return False, f"path names an excluded directory {pure.parts[-1]!r}"
    if (
        pure.name in IGNORED_FILE_NAMES
        or pure.name.startswith(".coverage")
        or pure.suffix in {".pyc", ".pyo", ".tmp"}
    ):
        return False, f"path names an excluded file {pure.name!r}"
    if pure.suffix == ".ipynb" or (pure.parts and pure.parts[0] == "jupyter_notebooks"):
        if relative not in PUBLIC_NOTEBOOK_PATHS:
            return False, f"unpermitted notebook path {relative!r}"
    if pure.parts and pure.parts[0] == "lean4":
        if relative not in PUBLIC_LEAN_PATHS:
            return False, f"unpermitted Lean path {relative!r}"
    return True, ""


def ignored(path: Path, root: Path) -> bool:
    relative = path.relative_to(root).as_posix()
    is_valid, _ = validate_public_path(relative)
    return not is_valid


def check_manifest_consistency(
    sums_entries: dict[str, str], manifest_entries: dict[str, str]
) -> list[str]:
    problems: list[str] = []
    if "MANIFEST.sha256" not in sums_entries:
        problems.append("SHA256SUMS is missing entry for MANIFEST.sha256")
    sums_without_manifest = {
        path: digest
        for path, digest in sums_entries.items()
        if path != "MANIFEST.sha256"
    }
    if sums_without_manifest != manifest_entries:
        missing_in_manifest = sorted(set(sums_without_manifest) - set(manifest_entries))
        extra_in_manifest = sorted(set(manifest_entries) - set(sums_without_manifest))
        mismatched_hashes = sorted(
            path
            for path in set(sums_without_manifest) & set(manifest_entries)
            if sums_without_manifest[path] != manifest_entries[path]
        )
        if missing_in_manifest:
            problems.append(
                f"MANIFEST.sha256 is missing entries present in SHA256SUMS: {missing_in_manifest}"
            )
        if extra_in_manifest:
            problems.append(
                f"MANIFEST.sha256 contains entries absent from SHA256SUMS: {extra_in_manifest}"
            )
        if mismatched_hashes:
            problems.append(
                f"MANIFEST.sha256 hash mismatch with SHA256SUMS on: {mismatched_hashes}"
            )
    return problems


def check_manifest(entries: dict[str, str], root: Path = ROOT) -> list[str]:
    problems: list[str] = []
    for relative, expected in sorted(entries.items()):
        path = root / relative
        if not path.is_file():
            problems.append(f"missing listed file: {relative}")
        elif path.is_symlink():
            problems.append(f"symbolic link is not allowed: {relative}")
        elif sha256_of(path) != expected:
            problems.append(f"hash mismatch: {relative}")
    for path in sorted(root.rglob("*")):
        if path.is_file() and not ignored(path, root):
            relative = path.relative_to(root).as_posix()
            if relative not in entries:
                problems.append(f"unlisted public file: {relative}")
    for relative in sorted(REQUIRED_FILES):
        if relative not in entries:
            problems.append(f"required file is not pinned: {relative}")
    return problems


def check_selection(entries: dict[str, str]) -> list[str]:
    notebooks = {
        path
        for path in entries
        if path.startswith("jupyter_notebooks/") or path.endswith(".ipynb")
    }
    lean_files = {
        path
        for path in entries
        if path.startswith("lean4/")
    }
    problems = []
    if notebooks != PUBLIC_NOTEBOOK_PATHS:
        problems.append(
            f"public notebook set is {sorted(notebooks)!r}, expected {sorted(PUBLIC_NOTEBOOK_PATHS)!r}"
        )
    if lean_files != PUBLIC_LEAN_PATHS:
        problems.append(
            f"public Lean set is {sorted(lean_files)!r}, expected {sorted(PUBLIC_LEAN_PATHS)!r}"
        )
    for path in sorted(entries):
        is_valid, reason = validate_public_path(path)
        if not is_valid:
            problems.append(f"manifest contains prohibited entry {path!r}: {reason}")
    return problems


def _flat(text: str) -> str:
    return " ".join(text.split())


def _metadata_text(value: object) -> str:
    if isinstance(value, dict):
        return " ".join(_metadata_text(item) for item in value.values())
    if isinstance(value, list):
        return " ".join(_metadata_text(item) for item in value)
    return str(value)


def check_identity() -> list[str]:
    """Verify every identity field in Markdown, TeX, PDF text, and metadata."""

    problems: list[str] = []
    metadata = json.loads((ROOT / "zenodo_metadata.json").read_text(encoding="utf-8"))
    markdown = (ROOT / "lggr_iii_epk_gtla_overlay.md").read_text(encoding="utf-8")
    tex = (ROOT / "lggr_iii_epk_gtla_overlay.tex").read_text(encoding="utf-8")
    metadata_flat = _flat(_metadata_text(metadata))
    try:
        from pypdf import PdfReader

        reader = PdfReader(ROOT / "lggr_iii_epk_gtla_overlay.pdf")
        pdf_text = _flat("\n".join(page.extract_text() or "" for page in reader.pages))
        pdf_metadata = _flat(_metadata_text(dict(reader.metadata or {})))
    except (ImportError, OSError, ValueError) as error:
        return [f"PDF identity could not be read: {error}"]

    for field, value in IDENTITY.items():
        markdown_needle = f"**{field}:** {value}"
        if field in {"Title", "Subtitle"}:
            markdown_needle = value
        if markdown_needle not in markdown:
            problems.append(f"Markdown identity is missing {field}: {value}")
        if value not in tex:
            problems.append(f"TeX identity is missing {field}: {value}")
        if _flat(value) not in pdf_text:
            problems.append(f"PDF text identity is missing {field}: {value}")

    expected_title = f"{IDENTITY['Title']}: {IDENTITY['Subtitle']}"
    if metadata.get("title") != expected_title:
        problems.append("Zenodo title does not match the manuscript title and subtitle")
    if metadata.get("publication_date") != IDENTITY["Date"]:
        problems.append("Zenodo publication date does not match the identity block")
    if metadata.get("version") != IDENTITY["Version"]:
        problems.append("Zenodo version does not match the identity block")
    descriptions = (ROOT / "docs" / "descriptions.md").read_text(encoding="utf-8")
    primary = re.search(
        r"^## Primary description\s*\n\n``​`html\n(.*?)\n``​`$",
        descriptions,
        flags=re.MULTILINE | re.DOTALL,
    )
    secondary = re.search(
        r"^## Secondary description\s*\n\n``​`text\n(.*?)\n``​`$",
        descriptions,
        flags=re.MULTILINE | re.DOTALL,
    )
    if primary is None or secondary is None:
        problems.append("docs/descriptions.md lacks literal Primary/Secondary fences")
    elif metadata.get("description") != primary.group(1):
        problems.append("Zenodo description does not exactly match the Primary block")
    creators = metadata.get("creators", [])
    if not creators or creators[0].get("name") != "Carroll, Jeremy H.":
        problems.append("Zenodo creator does not match the identity block")

    for field, value in IDENTITY.items():
        if field in {"Title", "Subtitle", "Author"}:
            continue
        if f"{field}: {value}" not in pdf_metadata:
            problems.append(f"PDF metadata is missing {field}: {value}")
    if IDENTITY["Title"] not in pdf_metadata or IDENTITY["Author"] not in pdf_metadata:
        problems.append("PDF title/author metadata does not match the identity block")
    return problems


def lean_handles() -> tuple[str, ...]:
    handles: set[str] = set()
    for relative in HANDLE_FILES:
        text = (ROOT / relative).read_text(encoding="utf-8")
        handles.update(re.findall(r"\bLGGR3\.[A-Za-z_][A-Za-z0-9_]*\b", text))
    return tuple(sorted(handles))


def check_lean_handles_text() -> list[str]:
    core = (ROOT / "lean4" / "Core.lean").read_text(encoding="utf-8")
    declarations = set(
        re.findall(
            r"^(?:def|theorem|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_]*)",
            core,
            flags=re.MULTILINE,
        )
    )
    return [
        f"public Lean handle is absent from Core.lean: {handle}"
        for handle in lean_handles()
        if handle.split(".", 1)[1] not in declarations
    ]


def check_claim_ir() -> list[str]:
    text = (ROOT / "docs" / "claim_ir.yaml").read_text(encoding="utf-8")
    ids = re.findall(
        r"^\s+- claim_id: (LGGR3-C\d{2})\s*$", text, flags=re.MULTILINE
    )
    expected = [f"LGGR3-C{number:02d}" for number in range(1, 16)]
    problems = []
    if ids != expected:
        problems.append(f"claim_ir ids are {ids!r}, expected {expected!r}")
    if "claim_count: 15" not in text:
        problems.append("claim_ir does not declare exactly 15 claims")
    classes = re.findall(
        r"^\s+mechanization_class: ([A-Z_]+)\s*$", text, flags=re.MULTILINE
    )
    expected_classes = (
        ["LEAN_FULL"] * 9
        + ["LEAN_PARTIAL"]
        + ["LEAN_FULL"] * 2
        + ["SCOPE_FENCE", "PYTHON_INSTANCE", "LITERATURE"]
    )
    if classes != expected_classes:
        problems.append(f"claim_ir mechanization classes are {classes!r}")
    return problems


def check_release_contract() -> list[str]:
    problems: list[str] = []
    preamble = ROOT / "scripts" / "obstruction-preamble.tex"
    if not preamble.is_file() or sha256_of(preamble) != CANONICAL_PREAMBLE_SHA256:
        problems.append("bundled preamble does not match the live canonical bytes")
    build_text = (ROOT / "scripts" / "build_paper_artifacts.py").read_text(
        encoding="utf-8"
    )
    lowered = build_text.lower()
    if (
        "max_pdflatex_passes" not in lowered
        or "rerun to get cross-references right" not in lowered
        or "converged" not in lowered
    ):
        problems.append(
            "paper build does not enforce auxiliary convergence and cross-reference checks"
        )
    for forbidden in ("xelatex", "lualatex", "--number-sections"):
        if forbidden in lowered:
            problems.append(f"paper build contains forbidden token: {forbidden}")
    if "audit_log(" not in build_text:
        problems.append("paper build lacks the layout-log guard")
    archive_text = (ROOT / "scripts" / "build_deposit_zip.py").read_text(
        encoding="utf-8"
    )
    if DATED_ARCHIVE_NAME not in archive_text:
        problems.append("archive builder does not enforce the dated release name")
    refs = (ROOT / "docs" / "references.md").read_text(encoding="utf-8")
    for forbidden in ("coda_atlas", "F004", "CODA GTLA", "omega_engine"):
        if forbidden.lower() in refs.lower():
            problems.append(f"public references contain internal dialect: {forbidden}")
    metadata = json.loads((ROOT / "zenodo_metadata.json").read_text(encoding="utf-8"))
    if any(str(keyword).strip().lower() == "coda" for keyword in metadata["keywords"]):
        problems.append("Zenodo keywords contain the internal CODA label")
    return problems


def check_axiom_inventory() -> list[str]:
    core = (ROOT / "lean4" / "Core.lean").read_text(encoding="utf-8")
    census = (ROOT / "lean4" / "check_axioms.lean").read_text(encoding="utf-8")
    theorems = set(re.findall(r"^theorem\s+([A-Za-z_][A-Za-z0-9_]*)", core, re.M))
    printed = set(re.findall(r"^#print axioms LGGR3\.([A-Za-z_][A-Za-z0-9_]*)", census, re.M))
    return [] if printed == theorems else [
        f"axiom census mismatch: missing={sorted(theorems - printed)!r}; "
        f"extra={sorted(printed - theorems)!r}"
    ]


def check_mutation_pairs() -> list[str]:
    text = (ROOT / "code" / "tests" / "test_invasive_injections.py").read_text(
        encoding="utf-8"
    )
    numbers = re.findall(r"^def test_mutation_(\d{2})_", text, flags=re.MULTILINE)
    expected = [f"{number:02d}" for number in range(1, 13)]
    return [] if numbers == expected else [f"paired mutation ids are {numbers!r}"]


def run_checked(
    command: list[str], cwd: Path, extra_env: dict[str, str] | None = None
) -> tuple[int, str]:
    environment = {
        **os.environ,
        "PYTHONDONTWRITEBYTECODE": "1",
        "MPLBACKEND": "Agg",
    }
    if extra_env:
        environment.update(extra_env)
    process = subprocess.run(
        command,
        cwd=cwd,
        capture_output=True,
        text=True,
        check=False,
        env=environment,
    )
    return process.returncode, (process.stdout or "") + (process.stderr or "")


def run_tests() -> tuple[int, str, int, dict[str, tuple[float, float]]]:
    with tempfile.TemporaryDirectory(prefix="lggr3-pytest-") as temp:
        coverage_json = Path(temp) / "coverage.json"
        command = [
            sys.executable,
            "-m",
            "pytest",
            "-n",
            "4",
            "code/tests",
            "--basetemp",
            str(Path(temp) / "pytest"),
            "-p",
            "no:cacheprovider",
            "-p",
            "no:debugging",
            "-p",
            "no:asyncio",
            "--strict-config",
            "--strict-markers",
            "-W",
            "error",
            "-W",
            "ignore::coverage.exceptions.CoverageWarning",
            "-W",
            "ignore::DeprecationWarning",
            "--cov=epk_gtla_overlay_core",
            "--cov=generate_figures",
            "--cov=run_notebook",
            "--cov-branch",
            "--cov-report=term-missing",
            f"--cov-report=json:{coverage_json}",
            "--cov-fail-under=95",
            "-q",
        ]
        code, output = run_checked(
            command,
            ROOT,
            {
                "COVERAGE_FILE": str(Path(temp) / ".coverage"),
                "OPENBLAS_NUM_THREADS": "1",
                "OMP_NUM_THREADS": "1",
                "MKL_NUM_THREADS": "1",
            },
        )
        coverage_data = (
            json.loads(coverage_json.read_text(encoding="utf-8"))
            if coverage_json.is_file()
            else {"files": {}}
        )
    match = re.search(r"(\d+) passed(?:, [^\n]+)? in ", output)
    count = int(match.group(1)) if match else 0
    dirty_summary = re.search(r"\b(skipped|xfailed|xpassed|error|failed|warning)s?\b", output, re.I)
    module_coverage: dict[str, tuple[float, float]] = {}
    files = coverage_data.get("files", {})
    for required in PRODUCTION_MODULES:
        match_name = next(
            (
                name
                for name in files
                if name.replace("\\", "/").endswith(required)
            ),
            None,
        )
        if match_name is None:
            module_coverage[required] = (0.0, 0.0)
            continue
        summary = files[match_name]["summary"]
        statements = int(summary.get("num_statements", 0))
        covered_lines = int(summary.get("covered_lines", 0))
        line_percent = (
            100.0 if statements == 0 else 100.0 * covered_lines / statements
        )
        branches = int(summary.get("num_branches", 0))
        covered = int(summary.get("covered_branches", 0))
        branch_percent = 100.0 if branches == 0 else 100.0 * covered / branches
        module_coverage[required] = (line_percent, branch_percent)
    coverage_failed = not coverage_meets_threshold(module_coverage)
    if code != 0 or count < MINIMUM_TESTS or dirty_summary or coverage_failed:
        return 1, output, count, module_coverage
    return 0, output, count, module_coverage


def coverage_meets_threshold(
    module_coverage: dict[str, tuple[float, float]], minimum: float = 95.0
) -> bool:
    """Require statement and branch coverage independently for every module."""

    return bool(module_coverage) and all(
        line >= minimum and branch >= minimum
        for line, branch in module_coverage.values()
    )


def run_artifact_check() -> tuple[int, str]:
    return run_checked(
        [sys.executable, "scripts/build_paper_artifacts.py", "--check"],
        ROOT,
    )


def run_archive_check() -> tuple[int, str, str]:
    with tempfile.TemporaryDirectory(prefix="lggr3-archive-") as temp:
        first = Path(temp) / "first.zip"
        second = Path(temp) / "second.zip"
        outputs = []
        for destination in (first, second):
            code, output = run_checked(
                [
                    sys.executable,
                    "scripts/build_deposit_zip.py",
                    "--out",
                    str(destination),
                ],
                ROOT,
            )
            outputs.append(output)
            if code:
                return code, "".join(outputs), ""
        first_hash = sha256_of(first)
        second_hash = sha256_of(second)
        if first_hash != second_hash:
            return 1, "".join(outputs) + "\nerror: archive builds were not deterministic", ""

        # Extract and verify all archive members against MANIFEST.sha256
        extract_dir = Path(temp) / "extracted"
        extract_dir.mkdir()
        with zipfile.ZipFile(first, "r") as zf:
            zf.extractall(extract_dir)
        manifest_entries = parse_manifest(ROOT / "MANIFEST.sha256", ROOT)
        for rel_path, expected_hash in manifest_entries.items():
            extracted_file = extract_dir / ROOT.name / rel_path
            if not extracted_file.is_file():
                return 1, f"error: extracted archive missing member {rel_path}", ""
            actual_hash = sha256_of(extracted_file)
            if actual_hash != expected_hash:
                return 1, f"error: extracted member {rel_path} hash mismatch: {actual_hash} != {expected_hash}", ""

        # Verify upload-named artifacts are bound to canonical artifacts
        canonical_pdf = ROOT / "lggr_iii_epk_gtla_overlay.pdf"
        upload_pdf = ROOT / "0_lggr_iii_epk_gtla_overlay.pdf"
        if upload_pdf.is_file():
            if sha256_of(upload_pdf) != sha256_of(canonical_pdf):
                return 1, "error: 0_lggr_iii_epk_gtla_overlay.pdf differs from canonical PDF", ""

        dated_zip = ROOT / DATED_ARCHIVE_NAME
        sibling_dated_zip = ROOT.parent / DATED_ARCHIVE_NAME
        target_dated_zip = dated_zip if dated_zip.is_file() else (sibling_dated_zip if sibling_dated_zip.is_file() else None)
        if target_dated_zip is not None:
            if sha256_of(target_dated_zip) != first_hash:
                return 1, f"error: {target_dated_zip.name} does not match fresh archive build", ""

        upload_zip = ROOT / "1_lggr_iii_epk_gtla_overlay.zip"
        if upload_zip.is_file():
            if sha256_of(upload_zip) != first_hash:
                return 1, "error: 1_lggr_iii_epk_gtla_overlay.zip does not match fresh archive build", ""

        for obsolete_name in ("lggr_iii_epk_gtla_overlay_2026-09-18.zip",):
            if (ROOT / obsolete_name).is_file() or (ROOT.parent / obsolete_name).is_file():
                return 1, f"error: obsolete archive {obsolete_name} must be removed", ""


        return 0, "".join(outputs), first_hash



def run_lean() -> tuple[list[str], str]:
    problems: list[str] = []
    output = ""
    source = ROOT / "lean4"
    with tempfile.TemporaryDirectory(prefix="lggr3-lean-") as temp:
        lean = Path(temp) / "lean4"
        lean.mkdir()
        for name in sorted(PUBLIC_LEAN_FILES):
            shutil.copy2(source / name, lean / name)
        code, build_output = run_checked(["lake", "build"], lean)
        output += build_output
        if code != 0:
            return ["lake build failed"], output
        code, census_output = run_checked(
            ["lake", "env", "lean", "check_axioms.lean"], lean
        )
        output += census_output
        if code != 0:
            return ["axiom census failed"], output
        resolver = lean / "resolve_public_handles.lean"
        resolver.write_text(
            "import Core\n"
            + "\n".join(f"#check {handle}" for handle in lean_handles())
            + "\n",
            encoding="utf-8",
            newline="\n",
        )
        code, resolver_output = run_checked(
            ["lake", "env", "lean", resolver.name], lean
        )
        output += resolver_output
        if code != 0:
            return ["public Lean handle resolution failed"], output

    reports = [line for line in output.splitlines() if AXIOM_REPORT_LINE.fullmatch(line)]
    if len(reports) != EXPECTED_AXIOM_REPORTS:
        problems.append(
            f"expected {EXPECTED_AXIOM_REPORTS} axiom reports, found {len(reports)}"
        )
    for line in reports:
        if "does not depend on any axioms" in line:
            continue
        match = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        if match is None:
            problems.append(f"unparsed axiom report: {line}")
            continue
        for name in (part.strip() for part in match.group(1).split(",")):
            if name and name not in AXIOM_WHITELIST:
                problems.append(f"axiom outside whitelist: {name}")
    toolchain = (source / "lean-toolchain").read_text(encoding="utf-8").strip()
    expected_report = (
        "Local Green, Global Red III — theorem-level Lean axiom report\n"
        "Date: 2026-10-15\n"
        f"Toolchain: {toolchain}\n"
        "Default build target: LGGR3 (Core.lean)\n"
        "Census command: lake env lean check_axioms.lean\n"
        f"Theorem reports: {EXPECTED_AXIOM_REPORTS}\n\n"
        + "\n".join(reports)
        + "\n"
    )
    report_path = source / "AXIOM_REPORT.txt"
    if not report_path.is_file() or report_path.read_text(encoding="utf-8") != expected_report:
        problems.append("lean4/AXIOM_REPORT.txt does not match the current census")
    core = (source / "Core.lean").read_text(encoding="utf-8")
    for token in ("sorry", "admit"):
        if re.search(rf"\b{token}\b", core):
            problems.append(f"Lean source contains {token}")
    return problems, output


def main(argv: list[str]) -> int:
    try:
        entries = parse_manifest(MANIFEST, ROOT)
        manifest_entries = parse_manifest(ROOT / "MANIFEST.sha256", ROOT)
    except (OSError, ValueError, UnicodeError, json.JSONDecodeError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1

    problems = (
        check_manifest(entries)
        + check_manifest_consistency(entries, manifest_entries)
        + check_selection(entries)
        + check_identity()
        + check_lean_handles_text()
        + check_claim_ir()
        + check_release_contract()
        + check_axiom_inventory()
        + check_mutation_pairs()
    )
    if problems:
        for problem in problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        return 1
    print(f"files: {len(entries)} hashes and exact public selection verified")

    print(f"claims: exactly 15 claim-IR rows; {len(lean_handles())} public Lean handles resolved textually")

    code, output, count, module_coverage = run_tests()
    if code:
        print(output, file=sys.stderr)
        for module, (lines, branches) in module_coverage.items():
            print(
                f"coverage {module}: lines {lines:.2f}%, branches {branches:.2f}%",
                file=sys.stderr,
            )
        print(f"FAIL: Python gate did not finish cleanly ({count} passes parsed)", file=sys.stderr)
        return 1
    print(f"python: {count} tests passed")
    for module, (lines, branches) in module_coverage.items():
        print(f"coverage: {module}: lines {lines:.2f}%, branches {branches:.2f}%")

    code, output = run_artifact_check()
    if code:
        print(output, file=sys.stderr)
        print("FAIL: Markdown, TeX, and PDF do not reproduce", file=sys.stderr)
        return 1
    print("artifacts: Markdown source reproduces the committed TeX and PDF")

    code, output, archive_hash = run_archive_check()
    if code:
        print(output, file=sys.stderr)
        print("FAIL: two public archive builds were not byte-identical", file=sys.stderr)
        return 1
    print(f"archive: two builds matched SHA-256 {archive_hash}")

    if "--lean" in argv:
        lean_problems, lean_output = run_lean()
        if lean_problems:
            print(lean_output, file=sys.stderr)
            for problem in lean_problems:
                print(f"FAIL: {problem}", file=sys.stderr)
            return 1
        print(
            f"lean: {EXPECTED_AXIOM_REPORTS} reports, all axiom-free or within "
            f"{sorted(AXIOM_WHITELIST)}"
        )

    print("verified: LGGR III public deposit")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/epk_gtla_overlay_core.py.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/epk_gtla_overlay_core.py`
- sha256: `57ce7e25a03238871eceeb0b62a4f696ac15263faa58b13ad8a93d80f6ba5aa5`
- words: 2089

```python
"""Finite reference implementation for *Local Green, Global Red III*.

The module implements the paper's actual finite objects: binary verdict
defects, the sample identity, an explicit boundary-bijection audit for path
composition, and evaluator descent through computed quotient classes.  It
does not turn declared Boolean gates into theorem evidence.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from decimal import Decimal
from enum import Enum
from fractions import Fraction
import math
from typing import Callable, Hashable, Iterable, Mapping, Sequence, TypeVar


class InvalidVerdictError(ValueError):
    """A purported evaluator verdict was not the integer 0 or 1."""


class InvariantViolationError(RuntimeError):
    """A derived finite identity disagreed with its defining arithmetic."""


class NumericalRefusalError(InvariantViolationError):
    """Numerical evaluation produced non-finite values (overflow, underflow, or NaN)."""


class PathDataError(ValueError):
    """Finite path data were malformed or ambiguously identified."""


class CompositionHypothesisError(ValueError):
    """At least one computed path-composition hypothesis failed."""


class QuotientDescentError(ValueError):
    """An evaluator varied inside a computed equivalence class."""


class ObservationChangedError(ValueError):
    """A fixed-observation comparison was requested for different triples."""


class DetectorAdequacyError(ValueError):
    """A finite output sample cannot even witness a nonconstant evaluator."""


class DefectSign(str, Enum):
    """The three possible signs of a binary evaluator defect."""

    NEGATIVE = "negative"
    ZERO = "zero"
    POSITIVE = "positive"


def _require_binary(name: str, value: int) -> None:
    if type(value) is not int or value not in (0, 1):
        raise InvalidVerdictError(f"{name} must be the integer 0 or 1, got {value!r}")


def classify_defect(delta: int) -> DefectSign:
    """Classify an integer as negative, zero, or positive."""

    if delta < 0:
        return DefectSign.NEGATIVE
    if delta > 0:
        return DefectSign.POSITIVE
    return DefectSign.ZERO


@dataclass(frozen=True)
class EvaluatorVerdictTriple:
    """Local verdicts ``e1``, ``e2`` and composite verdict ``eg``."""

    e1: int
    e2: int
    eg: int

    def __post_init__(self) -> None:
        _require_binary("e1", self.e1)
        _require_binary("e2", self.e2)
        _require_binary("eg", self.eg)

    @property
    def local_product(self) -> int:
        return self.e1 * self.e2

    @property
    def evaluator_defect(self) -> int:
        return self.eg - self.local_product

    @property
    def defect_sign(self) -> DefectSign:
        return classify_defect(self.evaluator_defect)

    @property
    def is_local_green_global_red(self) -> bool:
        return (self.e1, self.e2, self.eg) == (1, 1, 0)


@dataclass(frozen=True)
class AggregateAudit:
    """Exact integer totals for one finite sample."""

    global_sum: int
    local_product_sum: int
    defect_sum: int
    pointwise_defects: tuple[int, ...]

    @property
    def n_negative(self) -> int:
        """Count of negative defects Delta_E = -1 (N_-)."""
        return sum(1 for defect in self.pointwise_defects if defect == -1)

    @property
    def n_positive(self) -> int:
        """Count of positive defects Delta_E = +1 (N_+)."""
        return sum(1 for defect in self.pointwise_defects if defect == 1)

    @property
    def disagreement_count(self) -> int:
        """Disagreement count M = N_+ + N_- = sum |Delta_i|.

        M = 0 certifies pointwise agreement on the observed sample.
        """
        return sum(abs(defect) for defect in self.pointwise_defects)

    @property
    def has_aggregate_cancellation(self) -> bool:
        return self.defect_sum == 0 and self.disagreement_count > 0


def audit_sample(samples: Iterable[EvaluatorVerdictTriple]) -> AggregateAudit:
    """Compute the finite identity ``sum(eg) - sum(e1*e2) = sum(defect)``."""

    sample = tuple(samples)
    global_sum = sum(item.eg for item in sample)
    local_sum = sum(item.local_product for item in sample)
    pointwise = tuple(item.evaluator_defect for item in sample)
    defect_sum = sum(pointwise)
    if global_sum - local_sum != defect_sum:
        raise InvariantViolationError(
            f"finite identity failed: {global_sum} - {local_sum} != {defect_sum}"
        )
    return AggregateAudit(global_sum, local_sum, defect_sum, pointwise)


PHONE_SAMPLE = (
    EvaluatorVerdictTriple(1, 1, 1),
    EvaluatorVerdictTriple(1, 1, 0),
    EvaluatorVerdictTriple(1, 1, 0),
    EvaluatorVerdictTriple(0, 1, 0),
    EvaluatorVerdictTriple(0, 0, 0),
)


def phone_test() -> AggregateAudit:
    """Replay the five archived triples with totals ``(1, 3, -2)``."""

    result = audit_sample(PHONE_SAMPLE)
    if (result.global_sum, result.local_product_sum, result.defect_sum) != (1, 3, -2):
        raise InvariantViolationError("the fixed five-trace totals changed")
    return result


def _require_name(label: str, value: str) -> None:
    if not isinstance(value, str) or not value.strip():
        raise PathDataError(f"{label} must be a nonempty string")


def _require_nonnegative_finite(label: str, value: object) -> None:
    if isinstance(value, bool) or not isinstance(value, (int, float, Fraction, Decimal)):
        raise PathDataError(f"{label} must be a finite nonnegative number")
    try:
        val_float = float(value)
    except OverflowError as err:
        raise PathDataError(f"{label} must be a finite nonnegative number") from err
    if not math.isfinite(val_float) or val_float < 0:
        raise PathDataError(f"{label} must be a finite nonnegative number")


def _to_exact_rational(
    value: int | float | Fraction | Decimal, label: str
) -> Fraction:
    """Convert an admitted cost or mass to an exact rational representation.

    Exact integers, Fractions, and Decimals are converted without loss.
    Floating-point values are converted via their decimal string representation
    to preserve exact values declared as decimal numbers (e.g. 0.4, 0.2, 0.08)
    as well as exact dyadic/scientific values without floating-point truncation.
    """
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value, 1)
    if isinstance(value, (float, Decimal)):
        return Fraction(str(value))
    raise PathDataError(f"{label} has unsupported type {type(value)!r}")


@dataclass(frozen=True)
class PathSegment:
    """One admitted path segment, including its evaluated weight data."""

    identifier: str
    source: str
    target: str
    cost: float | int | Fraction | Decimal
    verdict: int
    proposal_mass: float | int | Fraction | Decimal = 1.0

    def __post_init__(self) -> None:
        _require_name("segment identifier", self.identifier)
        _require_name("segment source", self.source)
        _require_name("segment target", self.target)
        _require_nonnegative_finite("segment cost", self.cost)
        _require_binary("segment verdict", self.verdict)
        _require_nonnegative_finite("segment proposal mass", self.proposal_mass)

    @property
    def exact_cost(self) -> Fraction:
        return _to_exact_rational(self.cost, "segment cost")

    @property
    def exact_proposal_mass(self) -> Fraction:
        return _to_exact_rational(self.proposal_mass, "segment proposal mass")


@dataclass(frozen=True)
class CompositePath:
    """An admitted composite identified with two declared segment ids."""

    identifier: str
    first_id: str
    second_id: str
    cost: float | int | Fraction | Decimal
    verdict: int
    proposal_mass: float | int | Fraction | Decimal = 1.0

    def __post_init__(self) -> None:
        _require_name("composite identifier", self.identifier)
        _require_name("first segment id", self.first_id)
        _require_name("second segment id", self.second_id)
        _require_nonnegative_finite("composite cost", self.cost)
        _require_binary("composite verdict", self.verdict)
        _require_nonnegative_finite("composite proposal mass", self.proposal_mass)

    @property
    def exact_cost(self) -> Fraction:
        return _to_exact_rational(self.cost, "composite cost")

    @property
    def exact_proposal_mass(self) -> Fraction:
        return _to_exact_rational(self.proposal_mass, "composite proposal mass")


T = TypeVar("T")


def _unique_index(records: Sequence[T], label: str) -> dict[str, T]:
    index: dict[str, T] = {}
    for record in records:
        identifier = getattr(record, "identifier")
        if identifier in index:
            raise PathDataError(f"duplicate {label} identifier: {identifier}")
        index[identifier] = record
    return index


# (boundary state, second-segment id, first-segment id), matching
# Gamma(c,b) x Gamma(b,a) in the paper.
CompatiblePair = tuple[str, str, str]


def compatible_segment_pairs(
    first_segments: Sequence[PathSegment],
    second_segments: Sequence[PathSegment],
) -> tuple[CompatiblePair, ...]:
    """Return the disjoint union of compatible pairs, tagged by boundary state."""

    _unique_index(first_segments, "first segment")
    _unique_index(second_segments, "second segment")
    return tuple(
        (first.target, second.identifier, first.identifier)
        for first in first_segments
        for second in second_segments
        if first.target == second.source
    )


@dataclass(frozen=True)
class BoundaryBijectionReport:
    """Comparison of admitted composites with all compatible segment pairs."""

    expected_pairs: tuple[CompatiblePair, ...]
    observed_pairs: tuple[CompatiblePair, ...]
    issues: tuple[str, ...]

    @property
    def is_bijection(self) -> bool:
        return not self.issues


def boundary_bijection_report(
    first_segments: Sequence[PathSegment],
    second_segments: Sequence[PathSegment],
    composites: Sequence[CompositePath],
) -> BoundaryBijectionReport:
    """Compute G1: composites biject with the disjoint union of compatible pairs."""

    first_by_id = _unique_index(first_segments, "first segment")
    second_by_id = _unique_index(second_segments, "second segment")
    _unique_index(composites, "composite")
    expected = compatible_segment_pairs(first_segments, second_segments)
    observed: list[CompatiblePair] = []
    issues: list[str] = []

    for composite in composites:
        first = first_by_id.get(composite.first_id)
        second = second_by_id.get(composite.second_id)
        if first is None or second is None:
            issues.append(f"G1: {composite.identifier} refers to an unknown segment")
            continue
        pair = (first.target, second.identifier, first.identifier)
        observed.append(pair)
        if first.target != second.source:
            issues.append(f"G1: {composite.identifier} joins incompatible segments")

    expected_counts = Counter(expected)
    observed_counts = Counter(observed)
    for pair, count in sorted((expected_counts - observed_counts).items()):
        issues.append(f"G1: compatible pair {pair!r} is missing {count} time(s)")
    for pair, count in sorted((observed_counts - expected_counts).items()):
        issues.append(f"G1: pair {pair!r} is extra or duplicated {count} time(s)")

    return BoundaryBijectionReport(expected, tuple(observed), tuple(issues))


@dataclass(frozen=True)
class KernelCompositionAudit:
    """Computed G1--G4 results and the two sides of the finite kernel identity."""

    g1_bijection: bool
    g2_cost_additive: bool
    g3_evaluator_factorized: bool
    g4_proposal_factorized: bool | None
    composed_value: float
    convolution_value: float
    issues: tuple[str, ...]

    @property
    def residual(self) -> float:
        return self.composed_value - self.convolution_value

    @property
    def is_finite(self) -> bool:
        return (
            math.isfinite(self.composed_value)
            and math.isfinite(self.convolution_value)
            and math.isfinite(self.residual)
        )

    @property
    def numerical_status(self) -> str:
        if self.is_finite:
            return "finite"
        if (
            math.isnan(self.residual)
            or math.isnan(self.composed_value)
            or math.isnan(self.convolution_value)
        ):
            return "nan_residual"
        return "overflow"

    @property
    def hypotheses_hold(self) -> bool:
        return (
            self.g1_bijection
            and self.g2_cost_additive
            and self.g3_evaluator_factorized
            and self.g4_proposal_factorized is not False
        )

    @property
    def identity_holds(self) -> bool:
        if not self.is_finite:
            return False
        return math.isclose(
            self.composed_value,
            self.convolution_value,
            rel_tol=1e-12,
            abs_tol=1e-12,
        )


def _kernel_weight(
    verdict: int, cost: float, proposal_mass: float, decay: float, weighted: bool
) -> float:
    mass = proposal_mass if weighted else 1.0
    return verdict * mass * math.exp(-decay * cost)


def audit_kernel_composition(
    first_segments: Sequence[PathSegment],
    second_segments: Sequence[PathSegment],
    composites: Sequence[CompositePath],
    *,
    decay: float,
    proposal_weighted: bool = False,
) -> KernelCompositionAudit:
    """Evaluate the finite kernel and derive each composition hypothesis from data."""

    _require_nonnegative_finite("decay", decay)
    first = tuple(first_segments)
    second = tuple(second_segments)
    joined = tuple(composites)
    report = boundary_bijection_report(first, second, joined)
    first_by_id = _unique_index(first, "first segment")
    second_by_id = _unique_index(second, "second segment")
    issues = list(report.issues)
    valid_references = True

    for composite in joined:
        left = first_by_id.get(composite.first_id)
        right = second_by_id.get(composite.second_id)
        if left is None or right is None:
            valid_references = False
            continue
        if composite.exact_cost != left.exact_cost + right.exact_cost:
            issues.append(f"G2: cost is not additive for {composite.identifier}")
        if composite.verdict != left.verdict * right.verdict:
            issues.append(f"G3: verdict does not factor for {composite.identifier}")
        if (
            proposal_weighted
            and composite.exact_proposal_mass
            != left.exact_proposal_mass * right.exact_proposal_mass
        ):
            issues.append(
                f"G4: proposal mass does not factor for {composite.identifier}"
            )

    composed_value = sum(
        _kernel_weight(
            item.verdict,
            float(item.cost),
            float(item.proposal_mass),
            float(decay),
            proposal_weighted,
        )
        for item in joined
    )
    convolution_value = sum(
        _kernel_weight(
            left.verdict,
            float(left.cost),
            float(left.proposal_mass),
            float(decay),
            proposal_weighted,
        )
        * _kernel_weight(
            right.verdict,
            float(right.cost),
            float(right.proposal_mass),
            float(decay),
            proposal_weighted,
        )
        for left in first
        for right in second
        if left.target == right.source
    )
    g2 = valid_references and not any(issue.startswith("G2:") for issue in issues)
    g3 = valid_references and not any(issue.startswith("G3:") for issue in issues)
    g4 = (
        valid_references and not any(issue.startswith("G4:") for issue in issues)
        if proposal_weighted
        else None
    )
    return KernelCompositionAudit(
        report.is_bijection,
        g2,
        g3,
        g4,
        composed_value,
        convolution_value,
        tuple(issues),
    )


def assert_kernel_composition(
    *args: object, **kwargs: object
) -> KernelCompositionAudit:
    """Return a clean audit or explain which data-derived hypothesis failed."""

    audit = audit_kernel_composition(*args, **kwargs)  # type: ignore[arg-type]
    if not audit.hypotheses_hold:
        raise CompositionHypothesisError("; ".join(audit.issues))
    if not audit.is_finite:
        raise NumericalRefusalError(
            f"numerical representation failed ({audit.numerical_status}): "
            f"composed={audit.composed_value!r}, convolution={audit.convolution_value!r}, "
            f"residual={audit.residual!r}"
        )
    if not audit.identity_holds:
        raise InvariantViolationError(
            f"kernel identity failed with residual {audit.residual!r}"
        )
    return audit


def integer_boundary_products(
    groups: Sequence[tuple[Sequence[int], Sequence[int]]],
) -> list[int]:
    """Flatten each boundary into left-weight times right-weight."""

    products: list[int] = []
    for left, right in groups:
        for scale in left:
            products.extend(scale * weight for weight in right)
    return products


def integer_group_convolution(
    groups: Sequence[tuple[Sequence[int], Sequence[int]]],
) -> int:
    """Sum over boundaries of left-sum times right-sum."""

    return sum(sum(left) * sum(right) for left, right in groups)


def integer_kernel_residual_is_zero(
    groups: Sequence[tuple[Sequence[int], Sequence[int]]],
    composite: Sequence[int],
) -> bool:
    """Return whether flattened integer boundary products have residual zero."""

    expected = integer_boundary_products(groups)
    if list(composite) != expected:
        raise ValueError("composite weights are not the flattened boundary products")
    return sum(composite) - integer_group_convolution(groups) == 0


U = TypeVar("U")


@dataclass(frozen=True)
class QuotientClassViolation:
    """One computed class on which the evaluator is not constant."""

    class_id: Hashable
    member_indices: tuple[int, ...]
    verdicts: tuple[int, ...]


def _evaluated_classes(
    elements: Iterable[U],
    class_of: Callable[[U], Hashable],
    evaluate: Callable[[U], int],
) -> dict[Hashable, list[tuple[int, int]]]:
    classes: dict[Hashable, list[tuple[int, int]]] = {}
    for index, element in enumerate(elements):
        class_id = class_of(element)
        try:
            hash(class_id)
        except TypeError as error:
            raise TypeError("quotient class identifiers must be hashable") from error
        verdict = evaluate(element)
        _require_binary(f"evaluator output at index {index}", verdict)
        classes.setdefault(class_id, []).append((index, verdict))
    return classes


def quotient_class_violations(
    elements: Iterable[U],
    class_of: Callable[[U], Hashable],
    evaluate: Callable[[U], int],
) -> tuple[QuotientClassViolation, ...]:
    """Compute all equivalence classes and report exactly the mixed ones."""

    violations = []
    for class_id, members in _evaluated_classes(elements, class_of, evaluate).items():
        verdicts = tuple(verdict for _, verdict in members)
        if len(set(verdicts)) > 1:
            violations.append(
                QuotientClassViolation(
                    class_id,
                    tuple(index for index, _ in members),
                    verdicts,
                )
            )
    return tuple(violations)


def descend_evaluator(
    elements: Iterable[U],
    class_of: Callable[[U], Hashable],
    evaluate: Callable[[U], int],
) -> Mapping[Hashable, int]:
    """Construct the unique quotient evaluator exactly when every class is invariant.

    An evaluator E descends through the quotient projection q: X -> X/~ to a
    well-defined function \\bar{E}: X/~ -> {0, 1} with E = \\bar{E} \\circ q if and
    only if E is constant on each equivalence class. Surjectivity of q makes
    \\bar{E} unique when it exists.
    """

    classes = _evaluated_classes(elements, class_of, evaluate)
    mixed = [
        class_id
        for class_id, members in classes.items()
        if len({verdict for _, verdict in members}) > 1
    ]
    if mixed:
        raise QuotientDescentError(f"evaluator varies in quotient classes {mixed!r}")
    return {class_id: members[0][1] for class_id, members in classes.items()}


ROLE_NAMES = (
    "finite obstruction",
    "foundations",
    "representation",
    "observer",
    "continuum shadow",
    "action and alignment",
)


@dataclass(frozen=True)
class RoleOverlay:
    """The common verdict record plus role-specific descriptive context."""

    role: str
    verdict: EvaluatorVerdictTriple
    context: tuple[tuple[str, str], ...]

    def __post_init__(self) -> None:
        if self.role not in ROLE_NAMES:
            raise ValueError(f"unknown role: {self.role!r}")
        if not self.context or any(not key or not value for key, value in self.context):
            raise ValueError("role context must contain nonempty key/value pairs")


def observer_score(weight: int, residual: int) -> int:
    """The declared observation-envelope score ``S_w(R) = wR``."""

    return weight * residual


def fixed_observation_preserves_defect(
    before: EvaluatorVerdictTriple, after: EvaluatorVerdictTriple
) -> bool:
    """Check Proposition 5 on actual pre/post triples, not a supplied truth flag."""

    if before != after:
        raise ObservationChangedError("the pre/post verdict triples are not fixed")
    return before.evaluator_defect == after.evaluator_defect


def require_non_collapsing(outputs: Iterable[int]) -> bool:
    """Reject empty, singleton, or constant finite output samples.

    Passing this check is deliberately not a task-specific adequacy proof.
    """

    sample = tuple(outputs)
    for index, value in enumerate(sample):
        _require_binary(f"evaluator output at index {index}", value)
    if len(sample) < 2 or len(set(sample)) < 2:
        raise DetectorAdequacyError(
            "the observed outputs do not witness a nonconstant evaluator"
        )
    return True

```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/generate_figures.py.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/generate_figures.py`
- sha256: `fddffdc6e001c4c29e9a16f8d52cbcba9a3faf469436614edb00cf297071a350`
- words: 550

```python
"""Generate the two deterministic publication figures for LGGR III."""

from __future__ import annotations

from datetime import datetime, timezone
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

from epk_gtla_overlay_core import (
    EvaluatorVerdictTriple,
    audit_sample,
)

FIXED_INSTANT = datetime(2026, 10, 10, 12, 0, 0, tzinfo=timezone.utc)
PDF_METADATA = {
    "Title": "Local Green, Global Red III publication figure",
    "Author": "Jeremy H. Carroll",
    "Subject": "Finite evaluator defects; version 1.5.1; 2026-10-10",
    "Keywords": "finite evaluator defect, composition, quotient descent",
    "Creator": "LGGR III deterministic figure producer",
    "Producer": "LGGR III deterministic figure producer",
    "CreationDate": FIXED_INSTANT,
    "ModDate": FIXED_INSTANT,
}
PNG_METADATA = {
    "Author": "Jeremy H. Carroll",
    "Creation Time": "2026-10-10T12:00:00Z",
    "Description": "Local Green, Global Red III; version 1.5.1",
    "Software": "LGGR III deterministic figure producer",
}


def ensure_export_dir() -> Path:
    export = Path(__file__).resolve().parent.parent / "public_export"
    export.mkdir(parents=True, exist_ok=True)
    return export


def _save(fig: plt.Figure, export_dir: str | Path, stem: str) -> tuple[Path, Path]:
    destination = Path(export_dir)
    destination.mkdir(parents=True, exist_ok=True)
    png = destination / f"{stem}.png"
    pdf = destination / f"{stem}.pdf"
    fig.savefig(png, dpi=240, bbox_inches="tight", metadata=PNG_METADATA)
    fig.savefig(pdf, bbox_inches="tight", metadata=PDF_METADATA)
    plt.close(fig)
    print(f"Generated {png} and {pdf}")
    return png, pdf


def generate_figure_1(export_dir: str | Path) -> tuple[Path, Path]:
    """Show one defect record reused across six roles."""

    roles = (
        "finite\nobstruction",
        "foundations",
        "representation",
        "observer",
        "continuum\nshadow",
        "action and\nalignment",
    )
    colors = ("#286090", "#3a7ca5", "#4f91b8", "#65a3c8", "#7bb5d5", "#91c5df")

    fig, ax = plt.subplots(figsize=(10, 4.2))
    ax.set_xlim(-0.3, 6.3)
    ax.set_ylim(-0.25, 2.3)
    ax.axis("off")
    ax.set_title(
        "One finite comparison across six system roles", fontsize=17, weight="bold"
    )

    for index, (role, color) in enumerate(zip(roles, colors, strict=True)):
        box = FancyBboxPatch(
            (index, 0.8),
            0.8,
            0.72,
            boxstyle="round,pad=0.04",
            facecolor=color,
            edgecolor="#18364a",
            linewidth=1.2,
        )
        ax.add_patch(box)
        ax.text(
            index + 0.4,
            1.16,
            role,
            ha="center",
            va="center",
            color="white",
            fontsize=8.8
            if role in {"representation", "action and\nalignment"}
            else 10.5,
            weight="bold",
        )
        ax.annotate(
            "",
            xy=(index + 0.4, 0.73),
            xytext=(index + 0.4, 0.32),
            arrowprops={"arrowstyle": "->", "color": "#444444", "lw": 1.1},
        )

    ax.text(
        2.9,
        0.12,
        r"same record:  $(e_1,e_2,e_g,\Delta_E)$      with      $\Delta_E=e_g-e_1e_2$",
        ha="center",
        va="center",
        fontsize=14,
        bbox={
            "boxstyle": "round,pad=0.45",
            "facecolor": "#f4f7fa",
            "edgecolor": "#286090",
        },
    )
    ax.text(
        2.9,
        1.95,
        "The role changes the context; the defect formula does not.",
        ha="center",
        fontsize=12,
        color="#333333",
    )
    return _save(fig, export_dir, "figure_1_one_record_six_roles")


def generate_figure_2(export_dir: str | Path) -> tuple[Path, Path]:
    """Show the five-trace identity and a cancellation counterexample."""

    samples = (
        EvaluatorVerdictTriple(1, 1, 1),
        EvaluatorVerdictTriple(1, 1, 0),
        EvaluatorVerdictTriple(1, 1, 0),
        EvaluatorVerdictTriple(0, 1, 0),
        EvaluatorVerdictTriple(0, 0, 0),
    )
    audit = audit_sample(samples)
    x = list(range(1, 6))
    global_values = [sample.eg for sample in samples]
    local_values = [sample.local_product for sample in samples]
    defects = [sample.evaluator_defect for sample in samples]

    fig, axes = plt.subplots(1, 2, figsize=(10, 4.4))
    fig.suptitle(
        "Finite defects: pointwise values and their sum", fontsize=17, weight="bold"
    )

    width = 0.23
    left = axes[0]
    left.bar(
        [value - width for value in x],
        global_values,
        width,
        label=r"$e_g$",
        color="#4c956c",
    )
    left.bar(x, local_values, width, label=r"$e_1e_2$", color="#2f6690")
    left.bar(
        [value + width for value in x],
        defects,
        width,
        label=r"$\Delta_E$",
        color="#c44536",
    )
    left.axhline(0, color="#333333", linewidth=0.8)
    left.set_xticks(x, [str(value) for value in x])
    left.set_xlabel("trace")
    left.set_ylabel("value")
    left.set_title("Five-trace example")
    left.legend(frameon=False, ncols=3, loc="lower center")
    left.text(
        3,
        1.18,
        f"G={audit.global_sum}, L={audit.local_product_sum}, D={audit.defect_sum};  G-L=D",
        ha="center",
        weight="bold",
    )
    left.set_ylim(-1.35, 1.35)

    right = axes[1]
    pair = (1, -1)
    right.bar(("trace A", "trace B"), pair, color=("#e07a1f", "#c44536"), width=0.55)
    right.axhline(0, color="#333333", linewidth=0.8)
    right.set_ylim(-1.35, 1.35)
    right.set_ylabel(r"$\Delta_E$")
    right.set_title("Cancellation counterexample")
    right.text(0.5, 1.12, r"$1+(-1)=0$", ha="center", fontsize=14, weight="bold")
    right.text(
        0.5,
        -1.10,
        "A zero total does not make either\npointwise defect zero.",
        ha="center",
        fontsize=9.5,
    )

    fig.tight_layout()
    return _save(fig, export_dir, "figure_2_finite_defects_and_cancellation")


def main() -> None:
    export_dir = ensure_export_dir()
    generate_figure_1(export_dir)
    generate_figure_2(export_dir)


if __name__ == "__main__":  # pragma: no cover - exercised as the public command
    main()

```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/run_notebook.py.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/run_notebook.py`
- sha256: `89efd63219ae5179c6d5b70667d8849bffc6b3a1da34e1431cd7f0d1cea12dcb`
- words: 354

```python
"""Execute the seven public Paper III notebooks headlessly."""

from __future__ import annotations

import argparse
import asyncio
import os
import sys
import tempfile
import warnings
from pathlib import Path

CODE_DIR = Path(__file__).resolve().parent
PAPER_ROOT = CODE_DIR.parent
NB_DIR = PAPER_ROOT / "jupyter_notebooks"
NOTEBOOKS = (
    "00_start_here.ipynb",
    "01_two_passes_one_failure.ipynb",
    "02_why_zero_can_mislead.ipynb",
    "03_when_paths_compose.ipynb",
    "04_when_grouping_loses_information.ipynb",
    "05_one_record_six_roles.ipynb",
    "06_reviewer_verification.ipynb",
)


def notebook_paths(directory: Path | None = None) -> tuple[Path, ...]:
    """Return the exact public sequence, refusing missing or extra notebooks."""

    directory = NB_DIR if directory is None else directory
    found = {path.name for path in directory.glob("*.ipynb")}
    expected = set(NOTEBOOKS)
    if found != expected:
        missing = sorted(expected - found)
        extra = sorted(found - expected)
        raise FileNotFoundError(
            f"public notebook set mismatch; missing={missing!r}; extra={extra!r}"
        )
    return tuple(directory / name for name in NOTEBOOKS)


def configure_event_loop() -> None:
    """Use the selector policy required by Jupyter kernels on Windows."""

    # Python 3.14 deprecates the policy API, but pyzmq still requires the
    # selector loop on Windows.  Suppress only that compatibility deprecation;
    # Python 3.16 removes policies, by which point pyzmq uses the default loop.
    if sys.platform == "win32" and sys.version_info < (3, 16):
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", DeprecationWarning)
            policy_cls = getattr(asyncio, "WindowsSelectorEventLoopPolicy", None)
            if policy_cls is not None:
                asyncio.set_event_loop_policy(policy_cls())


def _restore_environment(name: str, previous: str | None) -> None:
    if previous is None:
        os.environ.pop(name, None)
    else:
        os.environ[name] = previous


def execute_notebook(path: Path) -> None:
    """Execute one notebook without modifying the archived notebook bytes."""

    import nbformat
    from nbclient import NotebookClient

    configure_event_loop()
    prior = {
        name: os.environ.get(name)
        for name in ("LGGR3_HEADLESS", "MPLBACKEND", "IPYTHONDIR", "PYTHONPATH")
    }
    os.environ["LGGR3_HEADLESS"] = "1"
    os.environ["MPLBACKEND"] = "Agg"
    code_path = str(CODE_DIR)
    old_pythonpath = os.environ.get("PYTHONPATH")
    os.environ["PYTHONPATH"] = (
        f"{code_path}{os.pathsep}{old_pythonpath}" if old_pythonpath else code_path
    )
    with tempfile.TemporaryDirectory(prefix="lggr3-ipython-") as profile:
        os.environ["IPYTHONDIR"] = profile
        try:
            notebook = nbformat.read(path, as_version=4)
            NotebookClient(
                notebook,
                timeout=300,
                kernel_name="python3",
                resources={"metadata": {"path": str(path.parent)}},
            ).execute()
        finally:
            for name, previous in prior.items():
                _restore_environment(name, previous)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args(argv)
    try:
        paths = notebook_paths()
    except FileNotFoundError as error:
        print(f"ERROR: {error}", file=sys.stderr)
        return 2
    for path in paths:
        print(f"Executing {path.name}")
        execute_notebook(path)
        print(f"PASS {path.name}")
    print(f"All {len(paths)} public notebooks executed successfully")
    return 0


if __name__ == "__main__":  # pragma: no cover - exercised as the public command
    raise SystemExit(main())

```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/tests/test_epk_gtla_overlay_core.py.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/tests/test_epk_gtla_overlay_core.py`
- sha256: `4a2247582ac020cdef92db78a63d3353a13e6a5d28fe964d1ed7025c3855409f`
- words: 1881

```python
"""Unit tests for the thin Paper III reference implementation."""

from __future__ import annotations

import math
from unittest.mock import patch

import pytest

import epk_gtla_overlay_core as core
from epk_gtla_overlay_core import (
    AggregateAudit,
    CompositePath,
    CompositionHypothesisError,
    DefectSign,
    DetectorAdequacyError,
    EvaluatorVerdictTriple,
    InvalidVerdictError,
    InvariantViolationError,
    KernelCompositionAudit,
    NumericalRefusalError,
    ObservationChangedError,
    PathDataError,
    PathSegment,
    QuotientDescentError,
    ROLE_NAMES,
    RoleOverlay,
)


def clean_paths() -> tuple[
    tuple[PathSegment, ...], tuple[PathSegment, ...], tuple[CompositePath, ...]
]:
    first = (
        PathSegment("ab-pass", "a", "b", 1.0, 1, 0.4),
        PathSegment("ad-stop", "a", "d", 2.0, 0, 0.3),
    )
    second = (
        PathSegment("bc-pass", "b", "c", 2.0, 1, 0.5),
        PathSegment("bc-stop", "b", "c", 3.0, 0, 0.2),
        PathSegment("dc-pass", "d", "c", 1.0, 1, 0.6),
    )
    composites = (
        CompositePath("abc-pass", "ab-pass", "bc-pass", 3.0, 1, 0.2),
        CompositePath("abc-stop", "ab-pass", "bc-stop", 4.0, 0, 0.08),
        CompositePath("adc-stop", "ad-stop", "dc-pass", 3.0, 0, 0.18),
    )
    return first, second, composites


@pytest.mark.parametrize(
    ("values", "defect", "sign", "is_lggr"),
    [
        ((0, 0, 0), 0, DefectSign.ZERO, False),
        ((0, 0, 1), 1, DefectSign.POSITIVE, False),
        ((0, 1, 0), 0, DefectSign.ZERO, False),
        ((0, 1, 1), 1, DefectSign.POSITIVE, False),
        ((1, 0, 0), 0, DefectSign.ZERO, False),
        ((1, 0, 1), 1, DefectSign.POSITIVE, False),
        ((1, 1, 0), -1, DefectSign.NEGATIVE, True),
        ((1, 1, 1), 0, DefectSign.ZERO, False),
    ],
)
def test_all_binary_triples(values, defect, sign, is_lggr) -> None:
    triple = EvaluatorVerdictTriple(*values)
    assert triple.local_product == values[0] * values[1]
    assert triple.evaluator_defect == defect
    assert triple.defect_sign is sign
    assert triple.is_local_green_global_red is is_lggr


@pytest.mark.parametrize(
    "values",
    [(2, 0, 0), (0, -1, 0), (0, 0, 3), (True, 0, 0), (0, False, 0)],
)
def test_invalid_verdicts_are_rejected(values) -> None:
    with pytest.raises(InvalidVerdictError):
        EvaluatorVerdictTriple(*values)


@pytest.mark.parametrize(
    ("value", "expected"),
    [(-7, DefectSign.NEGATIVE), (0, DefectSign.ZERO), (9, DefectSign.POSITIVE)],
)
def test_classify_defect(value: int, expected: DefectSign) -> None:
    assert core.classify_defect(value) is expected


def test_finite_sample_identity_and_empty_sample() -> None:
    assert core.audit_sample(()) == AggregateAudit(0, 0, 0, ())
    result = core.audit_sample(
        (EvaluatorVerdictTriple(0, 1, 1), EvaluatorVerdictTriple(1, 1, 0))
    )
    assert (result.global_sum, result.local_product_sum, result.defect_sum) == (1, 1, 0)
    assert result.pointwise_defects == (1, -1)
    assert result.has_aggregate_cancellation


def test_phone_test_exact_totals() -> None:
    result = core.phone_test()
    assert (result.global_sum, result.local_product_sum, result.defect_sum) == (
        1,
        3,
        -2,
    )
    assert not result.has_aggregate_cancellation


def test_arithmetic_defence_is_executable() -> None:
    with patch("builtins.sum", side_effect=[1, 0, 0]):
        with pytest.raises(InvariantViolationError, match="finite identity failed"):
            core.audit_sample(())


def test_phone_fixture_defence_is_executable(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(core, "audit_sample", lambda _: AggregateAudit(9, 9, 9, ()))
    with pytest.raises(InvariantViolationError, match="five-trace totals"):
        core.phone_test()


@pytest.mark.parametrize(
    "factory",
    [
        lambda: PathSegment("", "a", "b", 0, 1),
        lambda: PathSegment("s", "", "b", 0, 1),
        lambda: PathSegment("s", "a", "", 0, 1),
        lambda: PathSegment("s", "a", "b", -1, 1),
        lambda: PathSegment("s", "a", "b", math.inf, 1),
        lambda: PathSegment("s", "a", "b", True, 1),
        lambda: PathSegment("s", "a", "b", 0, 2),
        lambda: PathSegment("s", "a", "b", 0, 1, -0.1),
        lambda: CompositePath("", "x", "y", 0, 1),
        lambda: CompositePath("c", "", "y", 0, 1),
        lambda: CompositePath("c", "x", "", 0, 1),
        lambda: CompositePath("c", "x", "y", float("nan"), 1),
        lambda: CompositePath("c", "x", "y", 0, False),
        lambda: CompositePath("c", "x", "y", 0, 1, float("inf")),
    ],
)
def test_malformed_path_records_are_rejected(factory) -> None:
    with pytest.raises((PathDataError, InvalidVerdictError)):
        factory()


def test_compatible_pairs_are_boundary_tagged() -> None:
    first, second, _ = clean_paths()
    assert core.compatible_segment_pairs(first, second) == (
        ("b", "bc-pass", "ab-pass"),
        ("b", "bc-stop", "ab-pass"),
        ("d", "dc-pass", "ad-stop"),
    )


@pytest.mark.parametrize("side", ["first", "second", "composite"])
def test_duplicate_identifiers_are_rejected(side: str) -> None:
    first, second, composites = clean_paths()
    if side == "first":
        first = first + (first[0],)
    elif side == "second":
        second = second + (second[0],)
    else:
        composites = composites + (composites[0],)
    with pytest.raises(PathDataError, match="duplicate"):
        core.boundary_bijection_report(first, second, composites)


def test_explicit_boundary_bijection_and_unweighted_kernel() -> None:
    first, second, composites = clean_paths()
    report = core.boundary_bijection_report(first, second, composites)
    assert report.is_bijection
    assert report.observed_pairs == report.expected_pairs
    audit = core.audit_kernel_composition(first, second, composites, decay=0.5)
    assert (
        audit.g1_bijection and audit.g2_cost_additive and audit.g3_evaluator_factorized
    )
    assert audit.g4_proposal_factorized is None
    assert audit.hypotheses_hold and audit.identity_holds
    assert math.isclose(audit.residual, 0.0, abs_tol=1e-12)


def test_integer_kernel_reindexes() -> None:
    groups = (
        ((2, 3), (4, -1)),
        ((-2,), (5, 0)),
    )
    composite = core.integer_boundary_products(groups)
    assert composite == [8, -2, 12, -3, -10, 0]
    assert core.integer_group_convolution(groups) == sum(composite)
    assert core.integer_kernel_residual_is_zero(groups, composite)
    assert core.integer_kernel_residual_is_zero((), [])
    with pytest.raises(ValueError, match="flattened boundary products"):
        core.integer_kernel_residual_is_zero(groups, [0])


def test_proposal_weighted_kernel_uses_computed_g4() -> None:
    first, second, composites = clean_paths()
    audit = core.assert_kernel_composition(
        first, second, composites, decay=0.75, proposal_weighted=True
    )
    assert audit.g4_proposal_factorized is True
    assert audit.identity_holds


@pytest.mark.parametrize("decay", [-0.1, math.inf, True, "1"])
def test_invalid_decay_is_rejected(decay) -> None:
    first, second, composites = clean_paths()
    with pytest.raises(PathDataError, match="decay"):
        core.audit_kernel_composition(first, second, composites, decay=decay)


def test_kernel_audit_properties_cover_failure_paths(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    failed = KernelCompositionAudit(False, True, True, None, 1.0, 2.0, ("G1: missing",))
    assert not failed.hypotheses_hold
    assert not failed.identity_holds
    assert failed.residual == -1.0
    monkeypatch.setattr(core, "audit_kernel_composition", lambda *a, **k: failed)
    with pytest.raises(CompositionHypothesisError, match="G1"):
        core.assert_kernel_composition((), (), (), decay=0)


def test_kernel_internal_identity_defence(monkeypatch: pytest.MonkeyPatch) -> None:
    impossible = KernelCompositionAudit(True, True, True, None, 1.0, 2.0, ())
    monkeypatch.setattr(core, "audit_kernel_composition", lambda *a, **k: impossible)
    with pytest.raises(InvariantViolationError, match="kernel identity failed"):
        core.assert_kernel_composition((), (), (), decay=0)


def test_actual_quotient_classes_construct_descended_evaluator() -> None:
    elements = (("a", 0), ("a", 2), ("b", 1))
    class_of = lambda item: item[0]
    evaluate = lambda item: item[1] % 2
    assert core.quotient_class_violations(elements, class_of, evaluate) == ()
    assert core.descend_evaluator(elements, class_of, evaluate) == {"a": 0, "b": 1}
    assert core.descend_evaluator((), class_of, evaluate) == {}


def test_actual_mixed_class_blocks_descent() -> None:
    elements = (("same", 0), ("same", 1))
    violations = core.quotient_class_violations(
        elements, lambda item: item[0], lambda item: item[1]
    )
    assert violations[0].class_id == "same"
    assert violations[0].member_indices == (0, 1)
    assert violations[0].verdicts == (0, 1)
    with pytest.raises(QuotientDescentError, match="same"):
        core.descend_evaluator(elements, lambda item: item[0], lambda item: item[1])


def test_quotient_checker_rejects_bad_outputs_and_class_ids() -> None:
    with pytest.raises(InvalidVerdictError):
        core.quotient_class_violations([0], lambda _: "a", lambda _: 2)
    with pytest.raises(TypeError, match="hashable"):
        core.quotient_class_violations([0], lambda _: [], lambda _: 0)  # type: ignore[return-value,arg-type]


def test_role_overlay_has_exact_six_roles_and_context() -> None:
    verdict = EvaluatorVerdictTriple(1, 1, 0)
    records = tuple(
        RoleOverlay(role, verdict, (("scope", "declared"),)) for role in ROLE_NAMES
    )
    assert len(records) == 6
    with pytest.raises(ValueError, match="unknown role"):
        RoleOverlay("seventh role", verdict, (("scope", "declared"),))
    with pytest.raises(ValueError, match="nonempty"):
        RoleOverlay(ROLE_NAMES[0], verdict, ())
    with pytest.raises(ValueError, match="nonempty"):
        RoleOverlay(ROLE_NAMES[0], verdict, (("", "value"),))


def test_observer_score_and_fixed_observation() -> None:
    before = EvaluatorVerdictTriple(1, 1, 0)
    assert core.observer_score(1, 1) == 1
    assert core.observer_score(2, 1) == 2
    assert core.fixed_observation_preserves_defect(before, before)
    with pytest.raises(ObservationChangedError):
        core.fixed_observation_preserves_defect(before, EvaluatorVerdictTriple(1, 1, 1))


@pytest.mark.parametrize("outputs", [(), (1,), (0, 0), (1, 1, 1)])
def test_collapsing_samples_are_rejected(outputs) -> None:
    with pytest.raises(DetectorAdequacyError):
        core.require_non_collapsing(outputs)


def test_noncollapsing_sample_and_invalid_output() -> None:
    assert core.require_non_collapsing((0, 1, 0))
    with pytest.raises(InvalidVerdictError):
        core.require_non_collapsing((0, 3))


def test_aggregate_audit_properties_and_disagreement_count() -> None:
    audit0 = core.audit_sample(())
    assert audit0.n_negative == 0
    assert audit0.n_positive == 0
    assert audit0.disagreement_count == 0
    assert not audit0.has_aggregate_cancellation

    audit = core.audit_sample(
        (
            EvaluatorVerdictTriple(0, 1, 1),
            EvaluatorVerdictTriple(1, 1, 0),
        )
    )
    assert audit.n_positive == 1
    assert audit.n_negative == 1
    assert audit.disagreement_count == 2
    assert audit.defect_sum == 0
    assert audit.has_aggregate_cancellation is True


# --- Regression tests for review findings (5 cases) ---


def test_regression_g2_integer_discrepancy() -> None:
    """Exact discrepancy of 1 at lambda=0 must be rejected by G2 additivity."""
    first = (PathSegment("p1", "a", "b", cost=2**54, verdict=1),)
    second = (PathSegment("p2", "b", "c", cost=0, verdict=1),)
    composite = (CompositePath("c1", "p1", "p2", cost=2**54 + 1, verdict=1),)
    audit = core.audit_kernel_composition(first, second, composite, decay=0)
    assert not audit.g2_cost_additive
    assert not audit.hypotheses_hold
    assert any("G2: cost is not additive" in issue for issue in audit.issues)
    with pytest.raises(CompositionHypothesisError, match="G2: cost is not additive"):
        core.assert_kernel_composition(first, second, composite, decay=0)


def test_regression_g2_small_discrepancy_lambda_one() -> None:
    """Small dyadic cost discrepancy eps=2^-41 must be rejected by G2 additivity at lambda=1."""
    first = (PathSegment("p1", "a", "b", cost=0, verdict=1),)
    second = (PathSegment("p2", "b", "c", cost=0, verdict=1),)
    eps = 2.0**-41
    composite = (CompositePath("c1", "p1", "p2", cost=eps, verdict=1),)
    audit = core.audit_kernel_composition(first, second, composite, decay=1)
    assert not audit.g2_cost_additive
    assert not audit.hypotheses_hold
    with pytest.raises(CompositionHypothesisError, match="G2: cost is not additive"):
        core.assert_kernel_composition(first, second, composite, decay=1)


def test_regression_g2_small_discrepancy_large_lambda() -> None:
    """Small dyadic cost discrepancy at lambda=2^41 must fail closed as hypothesis error."""
    first = (PathSegment("p1", "a", "b", cost=0, verdict=1),)
    second = (PathSegment("p2", "b", "c", cost=0, verdict=1),)
    eps = 2.0**-41
    composite = (CompositePath("c1", "p1", "p2", cost=eps, verdict=1),)
    audit = core.audit_kernel_composition(first, second, composite, decay=2.0**41)
    assert not audit.g2_cost_additive
    assert not audit.hypotheses_hold
    with pytest.raises(CompositionHypothesisError, match="G2: cost is not additive"):
        core.assert_kernel_composition(first, second, composite, decay=2.0**41)


def test_regression_g4_proposal_mass_factorization() -> None:
    """Non-factorized proposal masses must be rejected by G4 check."""
    first = (PathSegment("p1", "a", "b", cost=0, verdict=1, proposal_mass=2.0**-41),)
    second = (PathSegment("p2", "b", "c", cost=0, verdict=1, proposal_mass=1.0),)
    composite = (CompositePath("c1", "p1", "p2", cost=0, verdict=1, proposal_mass=0.0),)
    audit = core.audit_kernel_composition(
        first, second, composite, decay=0, proposal_weighted=True
    )
    assert not audit.g4_proposal_factorized
    assert not audit.hypotheses_hold
    with pytest.raises(
        CompositionHypothesisError, match="G4: proposal mass does not factor"
    ):
        core.assert_kernel_composition(
            first, second, composite, decay=0, proposal_weighted=True
        )


def test_regression_nonfinite_overflow_refusal() -> None:
    """Valid inputs producing intermediate float overflow must raise NumericalRefusalError."""
    first = (
        PathSegment("p1a", "a", "b", cost=0, verdict=1, proposal_mass=1e308),
        PathSegment("p1b", "a", "b", cost=0, verdict=1, proposal_mass=1e308),
    )
    second = (PathSegment("p2", "b", "c", cost=0, verdict=1, proposal_mass=1.0),)
    composites = (
        CompositePath("c1a", "p1a", "p2", cost=0, verdict=1, proposal_mass=1e308),
        CompositePath("c1b", "p1b", "p2", cost=0, verdict=1, proposal_mass=1e308),
    )
    audit = core.audit_kernel_composition(
        first, second, composites, decay=0, proposal_weighted=True
    )
    assert audit.hypotheses_hold is True
    assert math.isinf(audit.composed_value)
    assert math.isinf(audit.convolution_value)
    assert math.isnan(audit.residual)
    assert audit.is_finite is False
    assert audit.identity_holds is False
    assert audit.numerical_status in ("nan_residual", "overflow")
    with pytest.raises(
        NumericalRefusalError, match="numerical representation failed"
    ):
        core.assert_kernel_composition(
            first, second, composites, decay=0, proposal_weighted=True
        )


# --- Independent bounded controls (3 suites) ---


def test_control_all_4681_binary_samples_lengths_0_to_4() -> None:
    """Verify finite sample identities across all 4,681 binary samples of lengths 0-4."""
    import itertools

    binary_triples = [
        EvaluatorVerdictTriple(eg, e1, e2)
        for eg in (0, 1)
        for e1 in (0, 1)
        for e2 in (0, 1)
    ]
    sample_count = 0
    for length in range(5):
        for sample in itertools.product(binary_triples, repeat=length):
            sample_count += 1
            audit = core.audit_sample(sample)
            assert audit.global_sum - audit.local_product_sum == audit.defect_sum
            assert audit.disagreement_count == audit.n_positive + audit.n_negative
            assert audit.disagreement_count == sum(
                abs(d) for d in audit.pointwise_defects
            )
            assert audit.defect_sum == audit.n_positive - audit.n_negative
            assert audit.has_aggregate_cancellation == (
                audit.defect_sum == 0 and audit.disagreement_count > 0
            )
    assert sample_count == 4681


def test_control_200_deterministic_integer_kernel_cases() -> None:
    """Verify integer kernel reindexing and zero residual across 200 deterministic cases."""
    cases_checked = 0
    for n_groups in range(1, 11):
        for seed_offset in range(20):
            groups = []
            for g in range(n_groups):
                left_len = (g + seed_offset) % 4 + 1
                right_len = (g * 2 + seed_offset) % 4 + 1
                left = tuple((i * 3 - seed_offset) for i in range(left_len))
                right = tuple((j * 2 - g) for j in range(right_len))
                groups.append((left, right))
            groups_tuple = tuple(groups)
            composite = core.integer_boundary_products(groups_tuple)
            assert core.integer_kernel_residual_is_zero(groups_tuple, composite) is True
            cases_checked += 1
    assert cases_checked == 200


def _all_partitions(elements: list[int]) -> list[list[list[int]]]:
    if not elements:
        return [[]]
    first = elements[0]
    rest_partitions = _all_partitions(elements[1:])
    result = []
    for p in rest_partitions:
        result.append([[first]] + p)
        for i in range(len(p)):
            result.append(p[:i] + [p[i] + [first]] + p[i + 1:])
    return result


def test_control_1955_partition_evaluator_combinations() -> None:
    """Verify quotient descent obstruction across all 1,955 partition/evaluator pairs on sizes 0-5."""
    import itertools

    combos_checked = 0
    for n in range(6):
        carrier = list(range(n))
        partitions = _all_partitions(carrier)
        evaluators = list(itertools.product((0, 1), repeat=n)) if n > 0 else [()]
        for part in partitions:
            elem_to_class: dict[int, int] = {}
            for class_idx, block in enumerate(part):
                for elem in block:
                    elem_to_class[elem] = class_idx

            def class_of(x: int, e2c=elem_to_class) -> int:
                return e2c[x]

            for ev in evaluators:
                combos_checked += 1

                def evaluate(x: int, ev_tuple=ev) -> int:
                    return ev_tuple[x]

                violations = core.quotient_class_violations(carrier, class_of, evaluate)
                is_constant = all(
                    len({ev[x] for x in block}) <= 1 for block in part
                )
                if is_constant:
                    assert violations == ()
                    descended = core.descend_evaluator(carrier, class_of, evaluate)
                    for x in carrier:
                        assert descended[class_of(x)] == evaluate(x)
                else:
                    assert len(violations) > 0
                    with pytest.raises(core.QuotientDescentError):
                        core.descend_evaluator(carrier, class_of, evaluate)
    assert combos_checked == 1955


def test_exact_rational_and_numerical_status_coverage() -> None:
    from decimal import Decimal
    from fractions import Fraction

    # Fraction and Decimal paths in PathSegment
    seg_frac = PathSegment(
        "s1", "a", "b", cost=Fraction(1, 2), verdict=1, proposal_mass=Fraction(3, 4)
    )
    assert seg_frac.exact_cost == Fraction(1, 2)
    assert seg_frac.exact_proposal_mass == Fraction(3, 4)

    seg_dec = PathSegment(
        "s2", "b", "c", cost=Decimal("0.5"), verdict=1, proposal_mass=Decimal("0.75")
    )
    assert seg_dec.exact_cost == Fraction(1, 2)
    assert seg_dec.exact_proposal_mass == Fraction(3, 4)

    # OverflowError in _require_nonnegative_finite
    with pytest.raises(PathDataError, match="finite nonnegative"):
        PathSegment("s3", "a", "b", cost=Fraction(10**1000, 1), verdict=1)

    # Unsupported type in _to_exact_rational
    with pytest.raises(PathDataError, match="unsupported type"):
        core._to_exact_rational("not_a_number", "test")  # type: ignore[arg-type]

    # numerical_status: "finite", "overflow", "nan_residual"
    finite_audit = KernelCompositionAudit(True, True, True, None, 1.0, 1.0, ())
    assert finite_audit.numerical_status == "finite"

    overflow_audit = KernelCompositionAudit(True, True, True, None, math.inf, 1.0, ())
    assert overflow_audit.numerical_status == "overflow"

    nan_audit = KernelCompositionAudit(True, True, True, None, float("nan"), 1.0, ())
    assert nan_audit.numerical_status == "nan_residual"



```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/tests/test_figure_generator.py.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/tests/test_figure_generator.py`
- sha256: `b869481bfe4dddc799aded06a2767e407f9097a9dc5fe64e1f89cba06b735a5d`
- words: 201

```python
"""Execution and byte-determinism checks for the figure producer."""

from __future__ import annotations

import hashlib
from pathlib import Path

import matplotlib.pyplot as plt
from pypdf import PdfReader

import generate_figures


EXPECTED = {
    "figure_1_one_record_six_roles.png",
    "figure_1_one_record_six_roles.pdf",
    "figure_2_finite_defects_and_cancellation.png",
    "figure_2_finite_defects_and_cancellation.pdf",
}


def _hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _render(directory: Path) -> None:
    generate_figures.generate_figure_1(directory)
    generate_figures.generate_figure_2(directory)


def test_figure_generator_writes_all_formats_and_fixed_pdf_metadata(
    tmp_path: Path,
) -> None:
    _render(tmp_path)
    assert {path.name for path in tmp_path.iterdir()} == EXPECTED
    assert all((tmp_path / name).stat().st_size > 1_000 for name in EXPECTED)
    assert not plt.get_fignums()
    for name in EXPECTED:
        if name.endswith(".pdf"):
            metadata = PdfReader(tmp_path / name).metadata
            assert metadata is not None
            assert metadata.author == "Jeremy H. Carroll"
            assert metadata.creation_date is not None
            assert metadata.creation_date.isoformat() == "2026-10-10T12:00:00+00:00"
            assert metadata.modification_date is not None
            assert metadata.modification_date.isoformat() == "2026-10-10T12:00:00+00:00"


def test_pdf_generation_is_byte_deterministic_across_two_runs(tmp_path: Path) -> None:
    first = tmp_path / "first"
    second = tmp_path / "second"
    _render(first)
    _render(second)
    for name in sorted(EXPECTED):
        assert _hash(first / name) == _hash(second / name), name


def test_export_directory_is_package_local() -> None:
    export_dir = generate_figures.ensure_export_dir().resolve()
    assert export_dir.name == "public_export"
    assert export_dir.parent == Path(generate_figures.__file__).resolve().parent.parent


def test_figure_one_uses_exact_sixth_role_label() -> None:
    source = Path(generate_figures.__file__).read_text(encoding="utf-8")
    assert '"action and\\nalignment"' in source
    assert '        "action",' not in source


def test_main_uses_the_single_export_directory(tmp_path: Path, monkeypatch) -> None:
    monkeypatch.setattr(generate_figures, "ensure_export_dir", lambda: tmp_path)
    generate_figures.main()
    assert {path.name for path in tmp_path.iterdir()} == EXPECTED

```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/tests/test_invasive_injections.py.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/tests/test_invasive_injections.py`
- sha256: `110dd4d46cf79f243b0bc505d8625a429c1749bbe6eea645a66f081d3911bc89`
- words: 441

```python
"""Twelve paired break-detect-recover mutations for the public finite model."""

from __future__ import annotations

from dataclasses import replace

import pytest

import epk_gtla_overlay_core as core
from epk_gtla_overlay_core import CompositePath, EvaluatorVerdictTriple, PathSegment


def fixture() -> tuple[
    tuple[PathSegment, ...], tuple[PathSegment, ...], tuple[CompositePath, ...]
]:
    first = (PathSegment("ab", "a", "b", 1, 1, 0.4),)
    second = (PathSegment("bc", "b", "c", 2, 1, 0.5),)
    composites = (CompositePath("abc", "ab", "bc", 3, 1, 0.2),)
    return first, second, composites


def test_mutation_01_nonbinary_verdict_then_binary_recovery() -> None:
    with pytest.raises(core.InvalidVerdictError):
        EvaluatorVerdictTriple(1, 2, 0)
    assert EvaluatorVerdictTriple(1, 1, 0).evaluator_defect == -1


def test_mutation_02_missing_compatible_pair_then_restore() -> None:
    first, second, composites = fixture()
    assert not core.boundary_bijection_report(first, second, ()).is_bijection
    assert core.boundary_bijection_report(first, second, composites).is_bijection


def test_mutation_03_duplicate_pair_then_unique_recovery() -> None:
    first, second, composites = fixture()
    duplicate = replace(composites[0], identifier="abc-copy")
    broken = core.boundary_bijection_report(first, second, composites + (duplicate,))
    assert not broken.is_bijection
    assert any("duplicated" in issue for issue in broken.issues)
    assert core.boundary_bijection_report(first, second, composites).is_bijection


def test_mutation_04_unknown_segment_then_declared_recovery() -> None:
    first, second, composites = fixture()
    unknown = (replace(composites[0], first_id="not-declared"),)
    broken = core.audit_kernel_composition(first, second, unknown, decay=1)
    assert not broken.g1_bijection and not broken.g2_cost_additive
    assert core.audit_kernel_composition(
        first, second, composites, decay=1
    ).hypotheses_hold


def test_mutation_05_incompatible_boundary_then_compatible_recovery() -> None:
    first, second, composites = fixture()
    wrong_second = (replace(second[0], source="elsewhere"),)
    broken = core.boundary_bijection_report(first, wrong_second, composites)
    assert not broken.is_bijection
    assert any("incompatible" in issue for issue in broken.issues)
    assert core.boundary_bijection_report(first, second, composites).is_bijection


def test_mutation_06_nonadditive_cost_then_sum_recovery() -> None:
    first, second, composites = fixture()
    broken = core.audit_kernel_composition(
        first, second, (replace(composites[0], cost=4),), decay=1
    )
    assert not broken.g2_cost_additive
    assert core.audit_kernel_composition(
        first, second, composites, decay=1
    ).g2_cost_additive


def test_mutation_07_nonfactorized_verdict_then_product_recovery() -> None:
    first, second, composites = fixture()
    broken = core.audit_kernel_composition(
        first, second, (replace(composites[0], verdict=0),), decay=1
    )
    assert not broken.g3_evaluator_factorized
    assert core.audit_kernel_composition(
        first, second, composites, decay=1
    ).g3_evaluator_factorized


def test_mutation_08_nonfactorized_proposal_then_product_recovery() -> None:
    first, second, composites = fixture()
    broken = core.audit_kernel_composition(
        first,
        second,
        (replace(composites[0], proposal_mass=0.3),),
        decay=1,
        proposal_weighted=True,
    )
    assert broken.g4_proposal_factorized is False
    healed = core.audit_kernel_composition(
        first, second, composites, decay=1, proposal_weighted=True
    )
    assert healed.g4_proposal_factorized is True


def test_mutation_09_aggregate_cancellation_then_pointwise_recovery() -> None:
    masked = core.audit_sample(
        (EvaluatorVerdictTriple(0, 1, 1), EvaluatorVerdictTriple(1, 1, 0))
    )
    assert masked.defect_sum == 0 and masked.has_aggregate_cancellation
    healed = core.audit_sample((EvaluatorVerdictTriple(1, 1, 1),))
    assert healed.defect_sum == 0 and not healed.has_aggregate_cancellation


def test_mutation_10_mixed_quotient_class_then_split_recovery() -> None:
    """Test that mixed quotient class obstructs descent; splitting refines the quotient.

    Splitting an equivalence class by verdict changes the equivalence relation and
    refines the partition (altering the quotient projection q). This demonstrates
    descent on a refined quotient, not repair while preserving the original relation.
    """
    elements = (("one", 0), ("one", 1))
    with pytest.raises(core.QuotientDescentError):
        core.descend_evaluator(elements, lambda item: item[0], lambda item: item[1])
    healed = core.descend_evaluator(
        elements, lambda item: (item[0], item[1]), lambda item: item[1]
    )
    assert healed == {("one", 0): 0, ("one", 1): 1}



def test_mutation_11_constant_detector_then_variable_recovery() -> None:
    with pytest.raises(core.DetectorAdequacyError):
        core.require_non_collapsing((1, 1, 1))
    assert core.require_non_collapsing((1, 0, 1))


def test_mutation_12_changed_observation_then_fixed_recovery() -> None:
    before = EvaluatorVerdictTriple(1, 1, 0)
    with pytest.raises(core.ObservationChangedError):
        core.fixed_observation_preserves_defect(before, EvaluatorVerdictTriple(1, 1, 1))
    assert core.fixed_observation_preserves_defect(before, before)

```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/tests/test_notebooks.py.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/tests/test_notebooks.py`
- sha256: `a696636b408de923d2ef9baa6820cc68300695721c04b112abca957ff67b1a59`
- words: 592

```python
"""Contract and execution checks for the seven public notebooks and launcher."""

from __future__ import annotations

import asyncio
import base64
import json
import os
import sys
import tempfile
import warnings
from pathlib import Path
from types import SimpleNamespace

import nbformat
import pytest
from nbclient import NotebookClient

CODE_DIR = Path(__file__).resolve().parents[1]
if str(CODE_DIR) not in sys.path:
    sys.path.insert(0, str(CODE_DIR))

import run_notebook

PAPER_ROOT = Path(__file__).resolve().parents[2]
NB_DIR = PAPER_ROOT / "jupyter_notebooks"
PUBLIC = (
    "00_start_here.ipynb",
    "01_two_passes_one_failure.ipynb",
    "02_why_zero_can_mislead.ipynb",
    "03_when_paths_compose.ipynb",
    "04_when_grouping_loses_information.ipynb",
    "05_one_record_six_roles.ipynb",
    "06_reviewer_verification.ipynb",
)


def _source(path: Path) -> str:
    notebook = json.loads(path.read_text(encoding="utf-8"))
    return "\n".join(
        "".join(cell.get("source", ""))
        if isinstance(cell.get("source", ""), list)
        else str(cell.get("source", ""))
        for cell in notebook["cells"]
    )


def test_notebook_directory_contains_exact_public_sequence() -> None:
    assert tuple(path.name for path in sorted(NB_DIR.glob("*.ipynb"))) == PUBLIC
    assert tuple(path.name for path in run_notebook.notebook_paths()) == PUBLIC


@pytest.mark.parametrize("name", PUBLIC)
def test_each_notebook_is_valid_and_follows_hygiene(name: str) -> None:
    path = NB_DIR / name
    notebook = nbformat.read(path, as_version=4)
    nbformat.validate(notebook)
    source = _source(path)
    lowered = source.lower()

    if name != "00_start_here.ipynb":
        assert "exercise" in lowered

    assert "2026-10-15" in source and "1.5.2" in source

    # Standalone vs package-verification import boundaries
    if name in (
        "00_start_here.ipynb",
        "01_two_passes_one_failure.ipynb",
        "02_why_zero_can_mislead.ipynb",
    ):
        assert "epk_gtla_overlay_core" not in source

    for forbidden in (
        r"c:\\users",
        "c:/users/",
        "target/codex-worktrees",
        "coda_atlas/",
        "sys.path",
        "overlay_nb",
    ):
        assert forbidden not in lowered


@pytest.mark.parametrize("name", PUBLIC)
def test_each_notebook_executes_headlessly_and_restores_environment(
    name: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("LGGR3_HEADLESS", "prior-headless")
    monkeypatch.setenv("MPLBACKEND", "prior-backend")
    monkeypatch.setenv("IPYTHONDIR", "prior-ipython")
    run_notebook.execute_notebook(NB_DIR / name)
    assert os.environ["LGGR3_HEADLESS"] == "prior-headless"
    assert os.environ["MPLBACKEND"] == "prior-backend"
    assert os.environ["IPYTHONDIR"] == "prior-ipython"


def test_execute_notebook_restores_absent_environment(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    for name in ("LGGR3_HEADLESS", "MPLBACKEND", "IPYTHONDIR"):
        monkeypatch.delenv(name, raising=False)
    run_notebook.execute_notebook(NB_DIR / PUBLIC[0])
    for name in ("LGGR3_HEADLESS", "MPLBACKEND", "IPYTHONDIR"):
        assert name not in os.environ


def test_visual_notebooks_emit_embedded_png_output() -> None:
    """Validate that display_figure embeds real PNG bytes under the Agg backend."""
    test_target = NB_DIR / "01_two_passes_one_failure.ipynb"
    notebook = nbformat.read(test_target, as_version=4)
    run_notebook.configure_event_loop()

    prior_headless = os.environ.get("LGGR3_HEADLESS")
    prior_backend = os.environ.get("MPLBACKEND")
    os.environ["LGGR3_HEADLESS"] = "1"
    os.environ["MPLBACKEND"] = "Agg"

    try:
        with tempfile.TemporaryDirectory(prefix="lggr3-test-nb-") as profile:
            os.environ["IPYTHONDIR"] = profile
            client = NotebookClient(
                notebook,
                timeout=120,
                kernel_name="python3",
                resources={"metadata": {"path": str(NB_DIR)}},
            )
            client.execute()

        png_found = False
        for cell in notebook.cells:
            for out in cell.get("outputs", []):
                data = out.get("data", {})
                if "image/png" in data:
                    raw = base64.b64decode(data["image/png"])
                    assert raw.startswith(b"\x89PNG\r\n\x1a\n")
                    png_found = True
        assert png_found, "01_two_passes_one_failure did not emit embedded PNG data"
    finally:
        if prior_headless is None:
            os.environ.pop("LGGR3_HEADLESS", None)
        else:
            os.environ["LGGR3_HEADLESS"] = prior_headless
        if prior_backend is None:
            os.environ.pop("MPLBACKEND", None)
        else:
            os.environ["MPLBACKEND"] = prior_backend


def test_notebook_set_mismatch_reports_missing_and_extra(tmp_path: Path) -> None:
    (tmp_path / "00_start_here.ipynb").write_text("{}", encoding="utf-8")
    (tmp_path / "extra.ipynb").write_text("{}", encoding="utf-8")
    with pytest.raises(
        FileNotFoundError, match="missing=.*01_two_passes_one_failure.*extra=.*extra"
    ):
        run_notebook.notebook_paths(tmp_path)


def test_event_loop_configuration_has_platform_guard(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[object] = []
    sentinel = object()
    fake_asyncio = SimpleNamespace(
        set_event_loop_policy=calls.append,
        WindowsSelectorEventLoopPolicy=lambda: sentinel,
    )
    monkeypatch.setattr(run_notebook, "asyncio", fake_asyncio)
    monkeypatch.setattr(run_notebook.sys, "version_info", (3, 15))
    monkeypatch.setattr(run_notebook.sys, "platform", "not-windows")
    run_notebook.configure_event_loop()
    assert calls == []

    monkeypatch.setattr(run_notebook.sys, "platform", "win32")
    run_notebook.configure_event_loop()
    assert calls == [sentinel]

    monkeypatch.setattr(run_notebook.sys, "version_info", (3, 16))
    run_notebook.configure_event_loop()
    assert calls == [sentinel]


def test_main_executes_exact_sequence(monkeypatch: pytest.MonkeyPatch) -> None:
    paths = tuple(NB_DIR / name for name in PUBLIC)
    seen = []
    monkeypatch.setattr(run_notebook, "notebook_paths", lambda: paths)
    monkeypatch.setattr(
        run_notebook, "execute_notebook", lambda path: seen.append(path.name)
    )
    assert run_notebook.main([]) == 0
    assert seen == list(PUBLIC)


def test_main_reports_notebook_set_error(monkeypatch: pytest.MonkeyPatch) -> None:
    def fail():
        raise FileNotFoundError("broken sequence")

    monkeypatch.setattr(run_notebook, "notebook_paths", fail)
    assert run_notebook.main([]) == 2


def test_single_documented_launcher_is_python() -> None:
    surfaces = "\n".join(
        path.read_text(encoding="utf-8")
        for path in (PAPER_ROOT / "README.md", PAPER_ROOT / "docs" / "quick_start.md")
    )
    assert "python code/run_notebook.py" in surfaces
    assert "run_notebook.sh" not in surfaces
    assert "run_notebook.ps1" not in surfaces
    assert "run_notebook.bat" not in surfaces
    assert not tuple((PAPER_ROOT / "public_export").glob("run_notebook.*"))


def test_python_version_supported_by_notebook_metadata() -> None:
    for name in PUBLIC:
        notebook = json.loads((NB_DIR / name).read_text(encoding="utf-8"))
        assert notebook["metadata"]["kernelspec"]["name"] == "python3"
        assert (
            int(notebook["metadata"]["language_info"]["version"].split(".")[0])
            <= sys.version_info.major
        )


def test_configure_event_loop_non_win32(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(sys, "platform", "linux")
    run_notebook.configure_event_loop()


def test_configure_event_loop_when_policy_none(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(sys, "platform", "win32")
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", DeprecationWarning)
        monkeypatch.setattr(
            asyncio, "WindowsSelectorEventLoopPolicy", None, raising=False
        )
        run_notebook.configure_event_loop()


```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/tests/test_release_contracts.py.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/code/tests/test_release_contracts.py`
- sha256: `540c51d9ad5797e9effe534e117ce039098a6638bb86de35d5462cb8550384ae`
- words: 704

```python
"""Cross-surface release contracts for claims, identity, and provenance."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import re
import subprocess
import sys
from pathlib import Path

import epk_gtla_overlay_core as core
import pytest
import verify_deposit

PAPER_ROOT = Path(__file__).resolve().parents[2]


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load(path: Path, name: str):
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
    archive = _load(
        PAPER_ROOT / "scripts" / "build_deposit_zip.py",
        "lggr3_archive_paths",
    )
    with pytest.raises(ValueError, match="unsafe path"):
        verify_deposit.parse_manifest(manifest, tmp_path)
    with pytest.raises(ValueError, match="unsafe path"):
        archive.parse_manifest(manifest, tmp_path)


def test_manifest_paths_reject_casefold_duplicates(tmp_path: Path) -> None:
    digest = "0" * 64
    manifest = tmp_path / "SHA256SUMS"
    manifest.write_text(
        f"{digest}  docs/item.txt\n{digest}  DOCS/ITEM.TXT\n",
        encoding="utf-8",
    )
    archive = _load(
        PAPER_ROOT / "scripts" / "build_deposit_zip.py",
        "lggr3_archive_duplicates",
    )
    with pytest.raises(ValueError, match="duplicate"):
        verify_deposit.parse_manifest(manifest, tmp_path)
    with pytest.raises(ValueError, match="more than once"):
        archive.parse_manifest(manifest, tmp_path)


def test_claim_ir_has_exactly_fifteen_ordered_claims() -> None:
    assert verify_deposit.check_claim_ir() == []


def test_claim_ir_drives_all_live_review_stages() -> None:
    text = (PAPER_ROOT / "docs" / "claim_ir.yaml").read_text(encoding="utf-8")
    assert text.count("claim_id: LGGR3-C") == 15
    assert "mechanization_class: LEAN_FULL" in text
    assert "mechanization_class: LEAN_PARTIAL" in text
    assert "mechanization_class: SCOPE_FENCE" in text
    assert "mechanization_class: PYTHON_INSTANCE" in text
    assert "mechanization_class: LITERATURE" in text


def test_all_documented_lean_handles_exist_in_public_core() -> None:
    handles = verify_deposit.lean_handles()
    assert len(handles) == 12
    assert verify_deposit.check_lean_handles_text() == []


def test_all_mapped_python_symbols_resolve() -> None:
    text = (PAPER_ROOT / "docs" / "claim_code_map.yaml").read_text(encoding="utf-8")
    specifications = re.findall(r"^\s+python: (.+)$", text, flags=re.MULTILINE)
    for specification in specifications:
        for handle in (part.strip() for part in specification.split(";")):
            value = core
            for component in handle.split("."):
                value = getattr(value, component)
            assert value is not None


def test_identity_block_matches_markdown_tex_pdf_and_metadata() -> None:
    assert verify_deposit.check_identity() == []


def test_public_build_and_provenance_contracts() -> None:
    assert verify_deposit.check_release_contract() == []
    assert verify_deposit.check_axiom_inventory() == []


def test_branch_floor_is_independent_of_line_floor() -> None:
    assert verify_deposit.coverage_meets_threshold({"module.py": (100.0, 95.0)})
    assert not verify_deposit.coverage_meets_threshold({"module.py": (100.0, 94.99)})


def test_checklist_and_metadata_agree_on_exact_frozen_tag_scope() -> None:
    checklist_path = PAPER_ROOT / "DEPOSIT_CHECKLIST.md"
    metadata = json.loads(
        (PAPER_ROOT / "zenodo_metadata.json").read_text(encoding="utf-8")
    )
    checklist = (
        checklist_path.read_text(encoding="utf-8")
        if checklist_path.is_file()
        else "operator checklist intentionally excluded from compact archive"
    )
    combined = checklist + json.dumps(metadata, sort_keys=True)
    assert "sealed-derivation-v1" in combined
    assert "3100c4e" in combined
    assert metadata["related_identifiers"][0]["identifier"].endswith(
        "/tree/sealed-derivation-v1"
    )
    assert "mechanical" in metadata["notes"]
    assert "not evidence" in metadata["notes"]


def test_legacy_omnibus_bytes_match_relocation_manifest() -> None:
    legacy = PAPER_ROOT / "research" / "legacy_omnibus"
    manifest = legacy / "SHA256SUMS"
    if not manifest.is_file():
        assert not legacy.exists()
        assert "excluded from release evidence" in (PAPER_ROOT / "README.md").read_text(
            encoding="utf-8"
        )
        return
    entries = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, relative = line.split(None, 1)
        entries[relative.strip()] = digest
    assert len(entries) == 27
    for relative, expected in entries.items():
        assert _sha256(legacy / relative) == expected


def test_current_surface_does_not_import_legacy_omnibus() -> None:
    active = (
        (PAPER_ROOT / "code" / "epk_gtla_overlay_core.py").read_text(encoding="utf-8")
        + (PAPER_ROOT / "lean4" / "Core.lean").read_text(encoding="utf-8")
        + (PAPER_ROOT / "lean4" / "lakefile.lean").read_text(encoding="utf-8")
    )
    assert "CleanLocusGates" not in active
    assert "legacy_omnibus" not in active


def test_checksum_manifests_match_only_the_public_tree() -> None:
    process = subprocess.run(
        [sys.executable, "scripts/regen_sha256sums.py", "--check"],
        cwd=PAPER_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert process.returncode == 0, process.stdout + process.stderr
    entries = verify_deposit.parse_manifest()
    assert verify_deposit.check_manifest(entries) == []
    assert verify_deposit.check_selection(entries) == []


def test_exact_twelve_paired_mutations_are_registered() -> None:
    assert verify_deposit.check_mutation_pairs() == []


def test_manifest_paths_reject_intermediate_symlinks(tmp_path: Path) -> None:
    data_dir = tmp_path / "data"
    data_dir.mkdir()
    payload = data_dir / "payload.txt"
    payload.write_text("hello", encoding="utf-8")
    alias = tmp_path / "alias"
    try:
        alias.symlink_to(data_dir, target_is_directory=True)
    except OSError:
        pytest.skip("symlinks not permitted without privilege in this environment")

    digest = "0" * 64
    manifest = tmp_path / "SHA256SUMS"
    manifest.write_text(f"{digest}  alias/payload.txt\n", encoding="utf-8")
    archive = _load(
        PAPER_ROOT / "scripts" / "build_deposit_zip.py",
        "lggr3_archive_symlinks",
    )
    with pytest.raises(ValueError, match="unsafe path"):
        verify_deposit.parse_manifest(manifest, tmp_path)
    with pytest.raises(ValueError, match="unsafe path"):
        archive.parse_manifest(manifest, tmp_path)


def test_selection_gate_rejects_excluded_entries() -> None:
    base_entries = {path: "0" * 64 for path in verify_deposit.REQUIRED_FILES}
    for prohibited in (
        ".coverage",
        "DEPOSIT_CHECKLIST.md",
        "scratch/private.txt",
        "lean4/b/Core.lean",
        "jupyter_notebooks/duplicate/01_two_passes_one_failure.ipynb",
    ):
        entries = dict(base_entries)
        entries[prohibited] = "0" * 64
        problems = verify_deposit.check_selection(entries)
        assert problems, f"selection gate unexpectedly accepted {prohibited}"


def test_manifest_consistency_detects_mismatch() -> None:
    sums_entries = {"README.md": "a" * 64, "MANIFEST.sha256": "b" * 64}
    manifest_entries = {"README.md": "a" * 64}
    assert (
        verify_deposit.check_manifest_consistency(sums_entries, manifest_entries) == []
    )

    # Missing MANIFEST.sha256 in sums
    bad_sums = {"README.md": "a" * 64}
    assert verify_deposit.check_manifest_consistency(bad_sums, manifest_entries) != []

    # Content mismatch between sums and manifest
    mismatched_manifest = {"README.md": "c" * 64}
    assert (
        verify_deposit.check_manifest_consistency(sums_entries, mismatched_manifest)
        != []
    )

    # Extra file in manifest
    extra_manifest = {"README.md": "a" * 64, "scratch/foo.txt": "d" * 64}
    assert verify_deposit.check_manifest_consistency(sums_entries, extra_manifest) != []

```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/lean4/check_axioms.lean.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/lean4/check_axioms.lean`
- sha256: `d54b8887ce723be11a169a803668c38c15d23a3abd635db87231c95bb04558ad`
- words: 38

```lean
import Core

#print axioms LGGR3.defect_range
#print axioms LGGR3.local_green_global_red
#print axioms LGGR3.global_sub_local_eq_defect_sum
#print axioms LGGR3.binary_defect_cancellation
#print axioms LGGR3.phone_totals
#print axioms LGGR3.factorized_integer_kernel_has_zero_residual
#print axioms LGGR3.six_roles
#print axioms LGGR3.observer_weights_can_change_a_score
#print axioms LGGR3.fixed_observation_preserves_defect
#print axioms LGGR3.quotient_evaluator_obstruction
#print axioms LGGR3.quotient_evaluator_constant
#print axioms LGGR3.quotient_obstruction_has_a_witness

```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/lean4/Core.lean.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/lean4/Core.lean`
- sha256: `d6029a1e8406a085a4b5c0214b53ce1252888c9de853137f4140e11a747c60a1`
- words: 1041

```lean
/-!
Lean companion to Local Green, Global Red III.

This file covers the paper's finite integer statements. The real exponential
kernel theorem remains a prose theorem with explicit hypotheses.
-/

namespace LGGR3

def defect (e1 e2 eg : Int) : Int :=
  eg - e1 * e2

theorem defect_range
    (e1 e2 eg : Int)
    (h1 : e1 = 0 ∨ e1 = 1)
    (h2 : e2 = 0 ∨ e2 = 1)
    (hg : eg = 0 ∨ eg = 1) :
    defect e1 e2 eg = -1 ∨
    defect e1 e2 eg = 0 ∨
    defect e1 e2 eg = 1 := by
  rcases h1 with rfl | rfl <;>
  rcases h2 with rfl | rfl <;>
  rcases hg with rfl | rfl <;>
  decide

theorem local_green_global_red :
    defect 1 1 0 = -1 := by
  rfl

def globalSum (samples : List (Int × Int × Int)) : Int :=
  samples.map (fun (_, _, eg) => eg) |>.sum

def localSum (samples : List (Int × Int × Int)) : Int :=
  samples.map (fun (e1, e2, _) => e1 * e2) |>.sum

def defectSum (samples : List (Int × Int × Int)) : Int :=
  samples.map (fun (e1, e2, eg) => defect e1 e2 eg) |>.sum

theorem global_sub_local_eq_defect_sum
    (samples : List (Int × Int × Int)) :
    globalSum samples - localSum samples = defectSum samples := by
  induction samples with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨e1, e2, eg⟩
    simp only [globalSum, localSum, defectSum, List.map_cons, List.sum_cons]
    simp only [globalSum, localSum, defectSum] at ih
    unfold defect at ih ⊢
    omega

theorem binary_defect_cancellation :
    defect 0 1 1 = 1 ∧
    defect 1 1 0 = -1 ∧
    defect 0 1 1 + defect 1 1 0 = 0 ∧
    defect 0 1 1 ≠ 0 ∧
    defect 1 1 0 ≠ 0 := by
  decide

def phoneSamples : List (Int × Int × Int) :=
  [(1, 1, 1), (1, 1, 0), (1, 1, 0), (0, 1, 0), (0, 0, 0)]

theorem phone_totals :
    globalSum phoneSamples = 1 ∧
    localSum phoneSamples = 3 ∧
    defectSum phoneSamples = -2 := by
  decide

def kernelResidual (composed product : Int) : Int :=
  composed - product

def scaledWeights (scale : Int) (weights : List Int) : List Int :=
  weights.map fun weight => scale * weight

def pairwiseProducts (left right : List Int) : List Int :=
  left.flatMap fun scale => scaledWeights scale right

def boundaryProducts (groups : List (List Int × List Int)) : List Int :=
  groups.flatMap fun group => pairwiseProducts group.1 group.2

def groupConvolution (groups : List (List Int × List Int)) : Int :=
  (groups.map fun group => group.1.sum * group.2.sum).sum

private theorem scaled_weights_sum (scale : Int) (weights : List Int) :
    (scaledWeights scale weights).sum = scale * weights.sum := by
  induction weights with
  | nil =>
    simp [scaledWeights]
  | cons weight rest ih =>
    simp only [scaledWeights, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.mul_add]

private theorem pairwise_products_sum (left right : List Int) :
    (pairwiseProducts left right).sum = left.sum * right.sum := by
  induction left with
  | nil =>
    simp [pairwiseProducts]
  | cons scale rest ih =>
    simp only [pairwiseProducts, List.flatMap_cons, List.sum_append, List.sum_cons] at ih ⊢
    rw [scaled_weights_sum, ih, Int.add_mul]

private theorem boundary_products_sum (groups : List (List Int × List Int)) :
    (boundaryProducts groups).sum = groupConvolution groups := by
  induction groups with
  | nil =>
    simp [boundaryProducts, groupConvolution]
  | cons group rest ih =>
    simp only [boundaryProducts, groupConvolution, List.flatMap_cons, List.map_cons,
      List.sum_cons, List.sum_append] at ih ⊢
    rw [pairwise_products_sum, ih]

theorem factorized_integer_kernel_has_zero_residual
    (groups : List (List Int × List Int))
    (composite : List Int)
    (h : composite = boundaryProducts groups) :
    kernelResidual composite.sum (groupConvolution groups) = 0 := by
  unfold kernelResidual
  rw [h, boundary_products_sum]
  exact Int.sub_self (groupConvolution groups)

inductive Role where
  | finiteObstruction
  | foundations
  | representation
  | observer
  | continuumShadow
  | action
  deriving DecidableEq, Repr

def roles : List Role :=
  [.finiteObstruction, .foundations, .representation,
   .observer, .continuumShadow, .action]

theorem six_roles : roles.length = 6 := by
  rfl

def observerScore (weight residual : Int) : Int :=
  weight * residual

theorem observer_weights_can_change_a_score :
    observerScore 1 1 ≠ observerScore 2 1 := by
  decide

theorem fixed_observation_preserves_defect
    (e1 e2 eg e1' e2' eg' : Int)
    (h1 : e1' = e1) (h2 : e2' = e2) (hg : eg' = eg) :
    defect e1' e2' eg' = defect e1 e2 eg := by
  subst e1'
  subst e2'
  subst eg'
  rfl

structure Carrier where
  classId : Nat
  itemId : Nat
  deriving DecidableEq

def sameClass (x y : Carrier) : Prop :=
  x.classId = y.classId

def carrierSetoid : Setoid Carrier where
  r := sameClass
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun hxy hyz => hxy.trans hyz
  }

theorem quotient_evaluator_obstruction
    {X : Type u} (s : Setoid X)
    (evaluate : X → Bool)
    (x y : X)
    (hxy : s.r x y)
    (hx : evaluate x = true)
    (hy : evaluate y = false) :
    ¬ ∃ descended : Quotient s → Bool,
        ∀ z, descended (Quotient.mk s z) = evaluate z := by
  intro ⟨descended, hdesc⟩
  have hq : Quotient.mk s x = Quotient.mk s y :=
    Quotient.sound hxy
  have ex := hdesc x
  have ey := hdesc y
  rw [hx] at ex
  rw [hy] at ey
  rw [hq] at ex
  rw [ex] at ey
  contradiction

theorem quotient_evaluator_constant
    {X : Type u} (s : Setoid X)
    (evaluate : X → Bool)
    (descended : Quotient s → Bool)
    (hdesc : ∀ z, descended (Quotient.mk s z) = evaluate z)
    (x y : X)
    (hxy : s.r x y) :
    evaluate x = evaluate y := by
  have hq : Quotient.mk s x = Quotient.mk s y :=
    Quotient.sound hxy
  calc
    evaluate x = descended (Quotient.mk s x) := (hdesc x).symm
    _ = descended (Quotient.mk s y) := by rw [hq]
    _ = evaluate y := hdesc y

theorem quotient_obstruction_has_a_witness :
    ∃ evaluate : Carrier → Bool, ∃ x y : Carrier,
      sameClass x y ∧ evaluate x = true ∧ evaluate y = false := by
  let x : Carrier := ⟨1, 0⟩
  let y : Carrier := ⟨1, 1⟩
  let evaluate : Carrier → Bool := fun z => z.itemId == 0
  exact ⟨evaluate, x, y, rfl, rfl, rfl⟩

end LGGR3

```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/lean4/lakefile.lean.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/lean4/lakefile.lean`
- sha256: `75f16497feb0bf3337538e394a7bbf2de675a9d25d4e61262d10782f03156427`
- words: 24

```lean
import Lake
open Lake DSL

package «LGGR3» where
  version := v!"1.5.1"
  buildDir := "b"

@[default_target]
lean_lib «LGGR3» where
  srcDir := "."
  roots := #[`Core]

```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/scripts/build_deposit_zip.py.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/scripts/build_deposit_zip.py`
- sha256: `89c707c4b46de3e6952c3887e83cc2b63236fc8ae8dd5e59f123e03fea712fdb`
- words: 561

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

    python scripts/build_deposit_zip.py            # -> <package>_2026-10-10.zip
    python scripts/build_deposit_zip.py --out X    # explicit output path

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
# Fixed timestamp so the archive is byte-reproducible across builds.
ZIP_DATE = (2026, 10, 15, 12, 0, 0)
ARCHIVE_NAME = "lggr_iii_epk_gtla_overlay_2026-10-15.zip"



def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _validated_manifest_path(relative: str, lineno: int, root: Path) -> Path:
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
    current = root
    for part in pure.parts:
        current = current / part
        if current.is_symlink():
            unsafe = True
            break
    candidate = root.joinpath(*pure.parts)
    try:
        candidate.resolve().relative_to(root.resolve())
    except ValueError:
        unsafe = True
    if unsafe:
        raise ValueError(
            f"SHA256SUMS line {lineno} has unsafe path {relative!r}"
        )
    return candidate


def parse_manifest(
    manifest_path: Path = MANIFEST, root: Path = ROOT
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
        _validated_manifest_path(relative, lineno, root)
        key = relative.casefold()
        if key in seen:
            raise ValueError(f"SHA256SUMS lists {relative} more than once")
        seen.add(key)
        entries.append((relative, parts[0].lower()))
    return entries


def build_archive(out: Path, entries: list[tuple[str, str]]) -> None:
    """Write the fixed-order, fixed-metadata public archive."""

    out.parent.mkdir(parents=True, exist_ok=True)
    prefix = ROOT.name
    members = sorted(entries) + [("SHA256SUMS", "")]
    with zipfile.ZipFile(
        out, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
    ) as archive:
        for rel, _ in members:
            info = zipfile.ZipInfo(f"{prefix}/{rel}", date_time=ZIP_DATE)
            info.create_system = 3
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, (ROOT / rel).read_bytes())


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

    if "--out" in argv:
        index = argv.index("--out")
        if index + 1 >= len(argv):
            print("FAIL: --out requires a path", file=sys.stderr)
            return 2
        out = Path(argv[index + 1])
    else:
        out = ROOT / ARCHIVE_NAME
    build_archive(out, entries)

    size = out.stat().st_size
    print(f"wrote {out} -- {len(entries) + 1} files, {size / 1024:.0f} KB")
    print("contains exactly the pinned set; no build output, caches or scratch.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/scripts/build_lean_axiom_report.py.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/scripts/build_lean_axiom_report.py`
- sha256: `8305a4e843bf3ce7232ea1309c5afaa5fdb45d1fa451eb59f43b348252e5384d`
- words: 260

```python
#!/usr/bin/env python3
"""Rebuild the deterministic theorem-level Lean axiom report."""

from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN_ROOT = ROOT / "lean4"
REPORT = LEAN_ROOT / "AXIOM_REPORT.txt"
PROJECT_FILES = (
    "Core.lean",
    "check_axioms.lean",
    "lake-manifest.json",
    "lakefile.lean",
    "lean-toolchain",
)
EXPECTED_REPORTS = 12
REPORT_LINE = re.compile(
    r"^'LGGR3\.[^']+' (?:does not depend on any axioms|depends on axioms: .+)$"
)


def render(census_output: str) -> str:
    lines = [line for line in census_output.splitlines() if REPORT_LINE.fullmatch(line)]
    if len(lines) != EXPECTED_REPORTS:
        raise SystemExit(
            f"BLOCKED: expected {EXPECTED_REPORTS} theorem reports, found {len(lines)}"
        )
    toolchain = (LEAN_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    return (
        "Local Green, Global Red III — theorem-level Lean axiom report\n"
        "Date: 2026-10-15\n"
        f"Toolchain: {toolchain}\n"
        "Default build target: LGGR3 (Core.lean)\n"
        "Census command: lake env lean check_axioms.lean\n"
        f"Theorem reports: {EXPECTED_REPORTS}\n\n"
        + "\n".join(lines)
        + "\n"
    )


def current_report() -> str:
    with tempfile.TemporaryDirectory(prefix="lggr3-axioms-") as temp:
        project = Path(temp) / "lean4"
        project.mkdir()
        for name in PROJECT_FILES:
            shutil.copy2(LEAN_ROOT / name, project / name)
        build = subprocess.run(
            ["lake", "build"], cwd=project, capture_output=True, text=True, check=False
        )
        if build.returncode:
            raise SystemExit("lake build failed:\n" + build.stdout + build.stderr)
        census = subprocess.run(
            ["lake", "env", "lean", "check_axioms.lean"],
            cwd=project,
            capture_output=True,
            text=True,
            check=False,
        )
        if census.returncode:
            raise SystemExit("axiom census failed:\n" + census.stdout + census.stderr)
        return render(census.stdout + census.stderr)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    fresh = current_report()
    if args.check:
        if not REPORT.is_file() or REPORT.read_text(encoding="utf-8") != fresh:
            print("FAIL: lean4/AXIOM_REPORT.txt is stale or missing")
            return 1
        print(f"OK: {EXPECTED_REPORTS} current theorem-level axiom reports match")
        return 0
    REPORT.write_text(fresh, encoding="utf-8", newline="\n")
    print(f"wrote {REPORT.relative_to(ROOT).as_posix()}: {EXPECTED_REPORTS} reports")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/scripts/build_paper_artifacts.py.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/scripts/build_paper_artifacts.py`
- sha256: `bf34abb8aa64698d85c5b01daaadc7aa32d1c9ced6c0d1e1b01813dde8edd26c`
- words: 782

```python
"""Build matching TeX and PDF artifacts from the canonical Markdown."""

from __future__ import annotations

import argparse
import filecmp
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MARKDOWN = ROOT / "lggr_iii_epk_gtla_overlay.md"
PREAMBLE = ROOT / "scripts" / "obstruction-preamble.tex"
TEX = ROOT / "lggr_iii_epk_gtla_overlay.tex"
PDF = ROOT / "lggr_iii_epk_gtla_overlay.pdf"

TITLE = "Local Green, Global Red III"
SUBTITLE = "A finite evaluator overlay across six system roles"
AUTHOR = "Jeremy H. Carroll"
DATE = "2026-10-15"
SOURCE_EPOCH = "1791633600"
CANONICAL_PREAMBLE_SHA256 = (
    "e2a8ac43c7abd8b971916d51e68f126798352d1bc0f2f05e3b2764c8176fb6dd"
)
MAX_PDFLATEX_PASSES = 4
VERSION = "1.5.2"
LICENSE = "CC-BY-4.0"
PDF_SUBJECT = f"Version: {VERSION}; Date: {DATE}; License: {LICENSE}"

WINDOWS_FALLBACKS = {
    "pandoc": Path.home() / "AppData/Local/Pandoc/pandoc.exe",
    "pdflatex": (
        Path.home()
        / "AppData/Local/Programs/MiKTeX/miktex/bin/x64/pdflatex.exe"
    ),
}


def need(name: str) -> str:
    discovered = shutil.which(name)
    if discovered:
        return discovered
    fallback = WINDOWS_FALLBACKS.get(name)
    if fallback and fallback.is_file():
        return str(fallback)
    raise SystemExit(f"BLOCKED: {name} was not found")


def version(name: str) -> str:
    process = subprocess.run(
        [need(name), "--version"], capture_output=True, check=False, timeout=120
    )
    lines = process.stdout.decode("utf-8", errors="replace").splitlines()
    return lines[0].strip() if lines else f"{name} version unavailable"


def source_body() -> str:
    text = MARKDOWN.read_text(encoding="utf-8")
    marker = "## Abstract"
    if marker not in text:
        raise SystemExit("BLOCKED: manuscript has no abstract")
    return text[text.index(marker) :]


def build_tex(destination: Path) -> Path:
    metadata = (
        "---\n"
        f"title-meta: '{TITLE}'\n"
        f"author-meta: '{AUTHOR}'\n"
        f"date-meta: '{DATE}'\n"
        f"subject: '{PDF_SUBJECT}'\n"
        "keywords:\n"
        "- finite evaluator defect\n"
        "- boundary bijection\n"
        "- quotient descent\n"
        "documentclass: article\n"
        "fontsize: 11pt\n"
        "colorlinks: true\n"
        "---\n\n"
    )
    centered_header = (
        "\\begin{center}\n"
        f"{{\\LARGE\\bfseries {TITLE}\\par}}\n"
        "\\vskip 0.4em\n"
        f"{{\\large\\itshape {SUBTITLE}\\par}}\n"
        "\\vskip 0.8em\n"
        "{\\normalsize\n"
        f"\\textbf{{Author:}} {AUTHOR}\\par\n"
        "\\vskip 0.2em\n"
        f"\\textbf{{Date:}} {DATE}\\par\n"
        "\\vskip 0.2em\n"
        f"\\textbf{{Version:}} {VERSION}\\par\n"
        "\\vskip 0.2em\n"
        f"\\textbf{{License:}} {LICENSE}\\par\n"
        "}\n"
        "\\end{center}\n"
        "\\vskip 1.5em\n\n"
    )
    with tempfile.TemporaryDirectory(prefix="lggr3-pandoc-") as temp:
        source = Path(temp) / "paper.md"
        source.write_text(metadata + centered_header + source_body(), encoding="utf-8", newline="\n")
        process = subprocess.run(
            [
                need("pandoc"),
                str(source),
                "--from",
                "markdown+tex_math_dollars+pipe_tables+raw_tex"
                "+backtick_code_blocks+fenced_code_attributes",
                "--to",
                "latex",
                "--standalone",
                "--pdf-engine",
                "pdflatex",
                "--include-in-header",
                str(PREAMBLE),
                "--highlight-style",
                "kate",
                "--wrap",
                "preserve",
                "-V",
                "geometry:margin=1in",
                "-V",
                "linkcolor=RoyalBlue",
                "-o",
                str(destination),
            ],
            cwd=ROOT,
            capture_output=True,
            check=False,
            timeout=1800,
        )
    if process.returncode:
        raise SystemExit(
            "pandoc failed:\n"
            + process.stdout.decode("utf-8", errors="replace")
            + process.stderr.decode("utf-8", errors="replace")
        )
    generated = destination.read_bytes().replace(b"\r\n", b"\n").replace(b"\r", b"\n")
    document_class = re.compile(
        rb"(\\documentclass(?:\[[^]]*\])?\{article\}\n)", re.DOTALL
    )
    generated, count = document_class.subn(
        rb"\1\\pdftrailerid{}\n", generated, count=1
    )
    if count != 1:
        raise SystemExit("BLOCKED: could not pin the pdfLaTeX trailer identifier")
    source_hash = hashlib.sha256(MARKDOWN.read_bytes()).hexdigest()
    destination.write_bytes(
        f"% markdown-sha256: {source_hash}\n".encode("ascii") + generated
    )
    return destination


_MISSING = re.compile(r"^Missing character: There is no (.+?) in font (.+?)!?$", re.M)
_OVERFULL = re.compile(
    r"^Overfull \\hbox \(([0-9.]+)pt too wide\)(?: in paragraph at lines (\S+))?",
    re.M,
)
OVERFULL_LIMIT_PT = 0.5


def audit_log(log: str) -> None:
    missing = _MISSING.findall(log)
    overfull = [
        (float(width), lines or "?")
        for width, lines in _OVERFULL.findall(log)
        if float(width) > OVERFULL_LIMIT_PT
    ]
    if missing or overfull:
        details = []
        if missing:
            details.append(f"{len(missing)} missing character warning(s)")
        if overfull:
            worst = max(width for width, _ in overfull)
            details.append(
                f"{len(overfull)} overfull box(es), worst {worst:.2f} pt"
            )
        raise SystemExit("PDF layout audit failed: " + "; ".join(details))


def build_pdf(tex: Path, destination: Path) -> Path:
    environment = {
        **os.environ,
        "SOURCE_DATE_EPOCH": SOURCE_EPOCH,
        "FORCE_SOURCE_DATE": "1",
    }
    if digest(PREAMBLE) != CANONICAL_PREAMBLE_SHA256:
        raise SystemExit("BLOCKED: bundled preamble differs from the live canonical kit")
    with tempfile.TemporaryDirectory(prefix="lggr3-pdflatex-") as temp:
        directory = Path(temp)
        work = directory / tex.name
        aux_path = directory / f"{work.stem}.aux"
        shutil.copy2(tex, work)
        prev_aux: bytes | None = None
        converged = False
        final_log = ""
        for pass_number in range(1, MAX_PDFLATEX_PASSES + 1):
            process = subprocess.run(
                [
                    need("pdflatex"),
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    "-file-line-error",
                    work.name,
                ],
                cwd=directory,
                capture_output=True,
                check=False,
                timeout=1800,
                env=environment,
            )
            log_path = directory / f"{work.stem}.log"
            log = (
                log_path.read_text(encoding="utf-8", errors="replace")
                if log_path.is_file()
                else process.stdout.decode("utf-8", errors="replace")
            )
            if process.returncode:
                raise SystemExit(
                    f"pdfLaTeX pass {pass_number} failed:\n"
                    + "\n".join(log.splitlines()[-50:])
                )
            audit_log(log)
            final_log = log
            cur_aux = aux_path.read_bytes() if aux_path.is_file() else b""
            has_rerun_warning = "Rerun to get cross-references right" in log
            if pass_number >= 2 and cur_aux == prev_aux and not has_rerun_warning:
                converged = True
                break
            prev_aux = cur_aux

        if not converged:
            raise SystemExit(
                f"BLOCKED: pdfLaTeX did not converge within {MAX_PDFLATEX_PASSES} passes"
            )
        audit_log(final_log)
        shutil.copy2(directory / f"{work.stem}.pdf", destination)
    return destination


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(tex: Path, pdf: Path, tex_only: bool = False) -> None:
    build_tex(tex)
    if not tex_only:
        build_pdf(tex, pdf)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex-only", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)

    for required in (MARKDOWN, PREAMBLE):
        if not required.is_file():
            raise SystemExit(f"BLOCKED: missing {required}")

    print(f"source: {MARKDOWN.name} ({digest(MARKDOWN)[:16]})")
    if digest(PREAMBLE) != CANONICAL_PREAMBLE_SHA256:
        raise SystemExit("BLOCKED: bundled preamble differs from the live canonical kit")
    print(f"toolchain: {version('pandoc')} | {version('pdflatex')}")

    if args.check:
        with tempfile.TemporaryDirectory(prefix="lggr3-artifacts-") as temp:
            probe_tex = Path(temp) / TEX.name
            probe_pdf = Path(temp) / PDF.name
            build(probe_tex, probe_pdf)
            tex_same = TEX.is_file() and filecmp.cmp(probe_tex, TEX, shallow=False)
            pdf_same = PDF.is_file() and filecmp.cmp(probe_pdf, PDF, shallow=False)
            print(f"tex match: {tex_same}; pdf match: {pdf_same}")
            return 0 if tex_same and pdf_same else 1

    build(TEX, PDF, tex_only=args.tex_only)
    print(f"tex: {TEX.name} ({digest(TEX)[:16]})")
    if not args.tex_only:
        print(f"pdf: {PDF.name} ({digest(PDF)[:16]})")
    return 0


if __name__ == "__main__":
    sys.exit(main())

```

## `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/100_lggr/030_lggr_iii_epk_gtla_overlay/scripts/regen_sha256sums.py`
- sha256: `45ced20217623c6533ca1c6252f84eccb0ee24de4b71967f7a685ae68550340b`
- words: 332

```python
#!/usr/bin/env python3
"""Generate or verify the exact public-deposit checksum manifests."""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

MANIFEST_NAME = "MANIFEST.sha256"
SUMS_NAME = "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", ".uv-cache", ".uv-python", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake", "b", "scratch",
    "dist", "build", "htmlcov", "dev_rips", "rt", "_support", "research"
}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".tmp", ".zip"}
EXCLUDED_NAMES = {
    ".coverage",
    MANIFEST_NAME,
    SUMS_NAME,
    "DEPOSIT_CHECKLIST.md",
    "0_lggr_iii_epk_gtla_overlay.pdf",
}

PUBLIC_NOTEBOOKS = {
    "00_start_here.ipynb",
    "01_two_passes_one_failure.ipynb",
    "02_why_zero_can_mislead.ipynb",
    "03_when_paths_compose.ipynb",
    "04_when_grouping_loses_information.ipynb",
    "05_one_record_six_roles.ipynb",
    "06_reviewer_verification.ipynb",
}
PUBLIC_LEAN_FILES = {
    "AXIOM_REPORT.txt",
    "Core.lean",
    "check_axioms.lean",
    "lakefile.lean",
    "lake-manifest.json",
    "lean-toolchain",
}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    out: list[Path] = []
    for p in root.rglob("*"):
        if not p.is_file() or p.is_symlink():
            continue
        rel = p.relative_to(root)
        if any(
            part in EXCLUDED_DIRS or part.endswith(".egg-info")
            for part in rel.parts
        ):
            continue
        if p.suffix in EXCLUDED_SUFFIXES:
            continue
        if p.name in EXCLUDED_NAMES or p.name.startswith(".coverage"):
            continue
        if rel.parts[0] == "jupyter_notebooks" and p.suffix == ".ipynb":
            if p.name not in PUBLIC_NOTEBOOKS:
                continue
        if rel.parts[0] == "lean4" and p.name not in PUBLIC_LEAN_FILES:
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


def render_sums(root: Path, manifest_bytes: bytes) -> str:
    lines = [
        f"{sha256_of(path)}  {path.relative_to(root).as_posix()}"
        for path in iter_files(root)
    ]
    lines.append(f"{hashlib.sha256(manifest_bytes).hexdigest()}  {MANIFEST_NAME}")
    lines.sort(key=lambda line: line.partition("  ")[2])
    return "\n".join(lines) + "\n"


def main(argv: list[str]) -> int:
    root = package_root()
    manifest = root / MANIFEST_NAME
    sums = root / SUMS_NAME
    fresh = render(root)
    fresh_bytes = fresh.encode("utf-8")
    fresh_sums = render_sums(root, fresh_bytes)
    if "--check" in argv:
        problems = []
        if not manifest.is_file() or manifest.read_text(encoding="utf-8") != fresh:
            problems.append(MANIFEST_NAME)
        if not sums.is_file() or sums.read_text(encoding="utf-8") != fresh_sums:
            problems.append(SUMS_NAME)
        if problems:
            print("FAIL: stale or missing " + ", ".join(problems))
            return 1
        print(f"OK: both manifests match the public tree ({fresh.count(chr(10))} files)")
        return 0
    manifest.write_bytes(fresh_bytes)
    sums.write_text(fresh_sums, encoding="utf-8", newline="\n")
    print(f"wrote {MANIFEST_NAME} and {SUMS_NAME}: {fresh.count(chr(10)) + 1} entries")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```
