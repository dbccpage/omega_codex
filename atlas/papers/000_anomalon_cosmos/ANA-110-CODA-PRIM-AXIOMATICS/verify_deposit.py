#!/usr/bin/env python3
"""Verify Paper A (FOC-006 / Primitive Axiomatics) deposit package.

Audits cryptographic checksums (SHA256SUMS), Zenodo deposit metadata (zenodo_metadata.json),
executes the non-vacuous pytest suite with statement coverage on l000_replay,
builds the Lean 4 formalization, captures theorem-level axiom dependencies within
{propext, Classical.choice, Quot.sound}, and tests archive reproducibility.
"""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path, PurePosixPath

try:
    import yaml
except ImportError:
    yaml = None


ROOT = Path(__file__).resolve().parent
PAPER_STEM = "primitive_axiomatics"
RELEASE_DATE = "2026-09-21"
ARCHIVE_NAME = f"{PAPER_STEM}_{RELEASE_DATE}.zip"
MANIFEST = ROOT / "SHA256SUMS"
AXIOM_REPORT = Path("lean4") / "axiom_report.txt"
EXPECTED_AXIOM_REPORTS = 29
AXIOM_WHITELIST = frozenset({"propext", "choice", "Classical.choice", "Quot.sound"})
COVERAGE_THRESHOLD = 95.0
PRODUCTION_MODULES = ("l000_replay.py",)

LEAN_MODULES = (
    "TriangleReplay.lean",
    "KappaWellDefined.lean",
    "ExactSequence.lean",
    "ClosureRatioBound.lean",
    "ObserverPassivity.lean",
    "ObserverFamilyPoset.lean",
    "GrammarBound.lean",
    "ConstructorIncrement.lean",
)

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
    "STAGE_1_REPORT.md",
    "STAGE_2_REPORT.md",
    "cov.json",
    ARCHIVE_NAME,
}

REQUIRED_FILES = (
    ".gitignore",
    "code/l000_replay.py",
    "code/search_s6_countermodel.py",
    "code/test_l000_replay.py",
    "docs/claim_code_map.yaml",
    "docs/claim_ir.yaml",
    "docs/descriptions.md",
    "docs/lean_claim_map.md",
    "docs/nonclaims.md",
    "docs/quick_start.md",
    "jupyter_notebooks/001_reviewer_primitive_axiomatics.ipynb",
    "lean4/PROVENANCE.md",
    "lean4/README.md",
    "lean4/Core.lean",
    "lean4/TriangleReplay.lean",
    "lean4/KappaWellDefined.lean",
    "lean4/ExactSequence.lean",
    "lean4/ClosureRatioBound.lean",
    "lean4/ObserverPassivity.lean",
    "lean4/ObserverFamilyPoset.lean",
    "lean4/GrammarBound.lean",
    "lean4/ConstructorIncrement.lean",
    "lean4/lake-manifest.json",
    "lean4/lakefile.lean",
    "lean4/lean-toolchain",
    "lean4/axiom_report.txt",
    "primitive_axiomatics.md",
    "primitive_axiomatics.pdf",
    "primitive_axiomatics.tex",
    "primitive_axiomatics_change_log.md",
    "primitive_axiomatics_claim_ledger.md",
    "public_export/run_notebook.bat",
    "public_export/run_notebook.sh",
    "pyproject.toml",
    "scripts/build_paper_artifacts.py",
    "scripts/build_deposit_zip.py",
    "scripts/capture_axiom_report.py",
    "scripts/obstruction-preamble.tex",
    "scripts/regen_sha256sums.py",
    "verify_deposit.py",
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
        try:
            rel = path.relative_to(root_dir)
        except ValueError:
            problems.append(f"path escapes deposit root: {path}")
            continue

        parts = rel.parts
        if any(part in IGNORED_DIR_NAMES for part in parts[:-1]):
            continue
        if any(part.endswith(".egg-info") for part in parts[:-1]):
            continue

        # Fail-closed symlink check: symlinks are prohibited in deposit releases
        if path.is_symlink():
            problems.append(f"unauthorized symlink detected: {rel.as_posix()}")
            continue

        if path.is_dir():
            continue

        if not path.is_file():
            problems.append(f"unauthorized non-regular entry: {rel.as_posix()}")
            continue

        relative = "/".join(parts)
        if relative in IGNORED_FILE_NAMES or path.name in IGNORED_FILE_NAMES:
            continue
        if path.suffix in {".zip", ".pyc", ".pyo"}:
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


def check_zenodo_metadata(root_dir: Path = ROOT) -> list[str]:
    zenodo_path = root_dir / "zenodo_metadata.json"
    if not zenodo_path.is_file():
        return ["zenodo_metadata.json is missing"]
    try:
        data = json.loads(zenodo_path.read_text(encoding="utf-8"))
    except Exception as exc:
        return [f"zenodo_metadata.json JSON decode error: {exc}"]
    required_keys = ["title", "description", "creators", "access_right", "license", "keywords"]
    problems = []
    for key in required_keys:
        if key not in data or not data[key]:
            problems.append(f"zenodo_metadata.json lacks required key: {key}")
    return problems


def check_public_metrics(root_dir: Path = ROOT, expected_count: int = 81) -> list[str]:
    problems: list[str] = []
    readme_path = root_dir / "README.md"
    if readme_path.is_file():
        text = readme_path.read_text(encoding="utf-8")
        if f"pytest-{expected_count}%20passed" not in text and f"pytest-{expected_count} passed" not in text:
            problems.append(f"README.md does not state expected {expected_count} passed tests")
        if "pytest-82" in text or "82 passed" in text:
            problems.append("README.md contains stale reference to 82 tests")

    qs_path = root_dir / "docs" / "quick_start.md"
    if qs_path.is_file():
        text = qs_path.read_text(encoding="utf-8")
        if f"Ran {expected_count} tests" not in text:
            problems.append(f"docs/quick_start.md does not state expected {expected_count} tests")
        if "Ran 82 tests" in text or "82 tests" in text:
            problems.append("docs/quick_start.md contains stale reference to 82 tests")

    zenodo_path = root_dir / "zenodo_metadata.json"
    if zenodo_path.is_file():
        text = zenodo_path.read_text(encoding="utf-8")
        if f"{expected_count} unit tests" not in text:
            problems.append(f"zenodo_metadata.json does not state expected {expected_count} unit tests")
        if "82 unit tests" in text:
            problems.append("zenodo_metadata.json contains stale reference to 82 unit tests")

    return problems


def check_claim_code_map(root_dir: Path = ROOT) -> list[str]:
    problems: list[str] = []
    map_path = root_dir / "docs" / "claim_code_map.yaml"
    if not map_path.is_file():
        return ["docs/claim_code_map.yaml is missing"]
    if yaml is None:
        return ["PyYAML is required to parse docs/claim_code_map.yaml"]

    try:
        with map_path.open("r", encoding="utf-8") as f:
            data = yaml.safe_load(f)
    except Exception as exc:
        return [f"docs/claim_code_map.yaml decode error: {exc}"]

    claims = data.get("claims", [])
    if not claims:
        return ["docs/claim_code_map.yaml contains no claims"]

    test_nodes: list[tuple[str, str]] = []

    for claim in claims:
        cid = claim.get("id", "UNKNOWN")
        l_file = claim.get("lean4_file")
        l_decl = claim.get("lean4_decl")
        if l_file:
            lf_path = root_dir / l_file
            if not lf_path.is_file():
                problems.append(f"[{cid}] lean4_file not found: {l_file}")
            elif l_decl:
                decls = [l_decl] if isinstance(l_decl, str) else l_decl
                content = lf_path.read_text(encoding="utf-8")
                if l_file == "lean4/Core.lean":
                    for imp in re.findall(r"import\s+(\w+)", content):
                        imp_p = root_dir / "lean4" / f"{imp}.lean"
                        if imp_p.is_file():
                            content += "\n" + imp_p.read_text(encoding="utf-8")
                for d in decls:
                    if not re.search(r"\b(?:theorem|def|lemma)\s+" + re.escape(d) + r"\b", content):
                        problems.append(f"[{cid}] Lean declaration not found: {d} in {l_file}")

        p_file = claim.get("python_file")
        p_comp = claim.get("python_component")
        p_test = claim.get("python_test")
        if p_file:
            pf_path = root_dir / p_file
            if not pf_path.is_file():
                problems.append(f"[{cid}] python_file not found: {p_file}")
            elif p_comp:
                content = pf_path.read_text(encoding="utf-8")
                for part in p_comp.split("."):
                    if not re.search(r"\b(?:def|class)\s+" + re.escape(part) + r"\b|\b" + re.escape(part) + r"\b", content):
                        problems.append(f"[{cid}] Python component not found: {p_comp} in {p_file}")
                        break

        if p_test:
            test_nodes.append((cid, p_test))

    if test_nodes:
        node_args = [t[1] for t in test_nodes]
        proc = subprocess.run(
            [sys.executable, "-m", "pytest", "--collect-only", "-q"] + node_args,
            cwd=root_dir,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            problems.append(f"pytest could not collect claim map tests: {proc.stderr or proc.stdout}")

    return problems


def check_notebooks(root_dir: Path = ROOT) -> list[str]:
    problems: list[str] = []
    nb_path = root_dir / "jupyter_notebooks" / "001_reviewer_primitive_axiomatics.ipynb"
    if not nb_path.is_file():
        return [f"notebook missing: {nb_path.relative_to(root_dir)}"]
    try:
        data = json.loads(nb_path.read_text(encoding="utf-8"))
    except Exception as exc:
        return [f"notebook JSON decode error: {exc}"]

    cells = data.get("cells", [])
    if not cells:
        return ["notebook has no cells"]

    has_3d_trace_output = False
    for idx, cell in enumerate(cells):
        if cell.get("cell_type") == "code":
            if cell.get("execution_count") is None:
                problems.append(f"notebook code cell {idx} has not been executed")
            for out in cell.get("outputs", []):
                if out.get("output_type") == "error":
                    problems.append(f"notebook cell {idx} contains error output: {out.get('ename')}")
                text = "".join(out.get("text", []))
                if "3D trace distance D(diag(1,0,0), I3/3) = 0.666667 (exact 2/3): VERIFIED." in text:
                    has_3d_trace_output = True

    if not has_3d_trace_output:
        problems.append("notebook missing verified 3D trace distance output in cell 15")

    # Headless execution check of all code cells: fresh kernel attempt via nbconvert with in-process isolated fallback
    executed_fresh = False
    try:
        proc = subprocess.run(
            [
                sys.executable,
                "-m",
                "jupyter",
                "nbconvert",
                "--execute",
                "--to",
                "notebook",
                "--stdout",
                str(nb_path),
            ],
            cwd=root_dir,
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        if proc.returncode == 0:
            executed_fresh = True
            executed_data = json.loads(proc.stdout)
            for c_idx, cell in enumerate(executed_data.get("cells", [])):
                if cell.get("cell_type") == "code":
                    for out in cell.get("outputs", []):
                        if out.get("output_type") == "error":
                            problems.append(
                                f"fresh-kernel execution cell {c_idx} produced error: {out.get('ename')}"
                            )
    except Exception:
        pass

    if not executed_fresh:
        try:
            import matplotlib
            matplotlib.use("Agg")
            ctx = {"__file__": str(nb_path)}
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                for c_idx, cell in enumerate(cells):
                    if cell.get("cell_type") == "code":
                        source = "".join(cell.get("source", []))
                        exec(source, ctx)
        except Exception as exc:
            problems.append(f"notebook headless execution failed at cell {c_idx}: {exc}")

    return problems


def check_pdf_source_synchronization(root_dir: Path = ROOT) -> list[str]:
    problems: list[str] = []
    pdf_path = root_dir / "primitive_axiomatics.pdf"
    if not pdf_path.is_file():
        return ["primitive_axiomatics.pdf is missing"]
    try:
        import pypdf
        reader = pypdf.PdfReader(str(pdf_path))
        full_text = "\n".join(page.extract_text() or "" for page in reader.pages)
        if "appears exact over Q" in full_text:
            problems.append("PDF contains stale, rejected assertion 'appears exact over Q'")
        if "not a rational cocycle" not in full_text:
            problems.append("PDF missing corrected Claim L6 theorem statement 'not a rational cocycle'")
    except Exception as exc:
        problems.append(f"failed to verify PDF text synchronization: {exc}")
    return problems


def _group_axiom_reports(text: str) -> list[str]:
    reports: list[str] = []
    lines = text.splitlines()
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


def normalize_lean_toolchain(raw_version: str) -> str:
    # Strip platform target triple (e.g. x86_64-w64-windows-gnu or x86_64-unknown-linux-gnu)
    # so that the axiom report is platform-independent and byte-reproducible across OS targets.
    return re.sub(
        r",\s*[a-zA-Z0-9_]+-[a-zA-Z0-9_]+-[a-zA-Z0-9_]+(?:-[a-zA-Z0-9_]+)?,",
        ",",
        raw_version.strip(),
    )


def render_axiom_report(lean_version: str, reports: list[str]) -> str:
    body = "\n".join(reports)
    norm_version = normalize_lean_toolchain(lean_version)
    return (
        "Primitive Axiomatics (FOC-006) — theorem-level Lean axiom report\n"
        f"Date: {RELEASE_DATE}\n"
        f"Toolchain: {norm_version}\n"
        "Build command: lake build\n"
        f"Census command: lake env lean <modules>\n"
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

    if not shutil.which("lake"):
        return "", [], ["lake/elan executable not found on PATH; required for Lean 4 verification"]

    version = subprocess.run(
        ["lake", "env", "lean", "--version"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    if version.returncode:
        return "", [], ["Lean version probe failed"]

    build = subprocess.run(
        ["lake", "build"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        timeout=1800,
        check=False,
    )
    if build.returncode:
        print(build.stdout + build.stderr, file=sys.stderr)
        return "", [], ["lake build failed"]

    reports: list[str] = []
    for module_name in LEAN_MODULES:
        module_path = lean_dir / module_name
        if not module_path.is_file():
            problems.append(f"Lean module missing: {module_name}")
            continue
        census = subprocess.run(
            ["lake", "env", "lean", module_name],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            timeout=300,
            check=False,
        )
        if census.returncode:
            print(census.stdout + census.stderr, file=sys.stderr)
            problems.append(f"axiom census failed for {module_name}")
            continue
        reports.extend(_group_axiom_reports(census.stdout + census.stderr))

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


def normalize_report_for_comparison(text: str) -> str:
    return normalize_lean_toolchain(text.replace("\r\n", "\n").replace("\r", "\n")).strip()


def run_lean(root_dir: Path = ROOT) -> tuple[list[str], int]:
    rendered, reports, problems = capture_axiom_report(root_dir)
    report_path = root_dir / AXIOM_REPORT
    if not report_path.is_file():
        problems.append(f"bundled axiom report is missing: {AXIOM_REPORT.as_posix()}")
    elif rendered:
        stored_norm = normalize_report_for_comparison(report_path.read_text(encoding="utf-8"))
        rendered_norm = normalize_report_for_comparison(rendered)
        if stored_norm != rendered_norm:
            problems.append("bundled axiom report is stale or non-deterministic")
    if not problems:
        print(
            f"lean: build clean; bundled report matches {len(reports)} theorem "
            f"reports within {sorted(AXIOM_WHITELIST)}"
        )
    return problems, len(reports)


def run_tests(
    root_dir: Path = ROOT,
) -> tuple[int, str, dict[str, tuple[int, int]], list[str]]:
    with tempfile.TemporaryDirectory(prefix="primitive-axiomatics-pytest-") as raw_tmp:
        temporary = Path(raw_tmp)
        coverage_json = temporary / "coverage.json"
        environment = dict(os.environ)
        environment["COVERAGE_FILE"] = str(temporary / ".coverage")
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        process = subprocess.run(
            [
                sys.executable,
                "-m",
                "pytest",
                "code/test_l000_replay.py",
                "--cov=l000_replay",
                f"--cov-report=json:{coverage_json}",
                "-q",
                "-o",
                "addopts=",
                "-p",
                "no:cacheprovider",
            ],
            cwd=root_dir,
            capture_output=True,
            text=True,
            timeout=300,
            env=environment,
            check=False,
        )
        summary = ""
        for line in reversed((process.stdout + process.stderr).splitlines()):
            if "passed" in line:
                summary = line.strip()
                break
        if not summary:
            summary = (process.stdout + process.stderr).strip().splitlines()[-1]

        if process.returncode != 0:
            return process.returncode, summary, {}, [f"pytest failed with code {process.returncode}"]

        if not coverage_json.is_file():
            return 1, summary, {}, ["coverage JSON was not generated"]

        try:
            cov_data = json.loads(coverage_json.read_text(encoding="utf-8"))
        except Exception as exc:
            return 1, summary, {}, [f"failed to read coverage JSON: {exc}"]

        files = cov_data.get("files", {})
        counts: dict[str, tuple[int, int]] = {}
        coverage_problems: list[str] = []

        for mod in PRODUCTION_MODULES:
            mod_entry = None
            for key, val in files.items():
                if PurePosixPath(key.replace("\\", "/")).name == mod:
                    mod_entry = val
                    break
            if mod_entry is None:
                coverage_problems.append(f"no coverage data for {mod}")
                continue
            summary_info = mod_entry.get("summary", {})
            covered = int(summary_info.get("covered_lines", 0))
            statements = int(summary_info.get("num_statements", 0))
            counts[mod] = (covered, statements)
            rate = 100.0 if statements == 0 else 100.0 * covered / statements
            if rate < COVERAGE_THRESHOLD:
                coverage_problems.append(
                    f"{mod} statement coverage {rate:.2f}% is below {COVERAGE_THRESHOLD}%"
                )

        return 0, summary, counts, coverage_problems


def check_archive_reproducibility(
    entries: dict[str, str], root_dir: Path = ROOT
) -> list[str]:
    problems: list[str] = []
    script = root_dir / "scripts" / "build_deposit_zip.py"
    environment = dict(os.environ)
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    with tempfile.TemporaryDirectory(prefix="primitive-axiomatics-archive-") as raw_tmp:
        tmp_dir = Path(raw_tmp)
        archive_path1 = tmp_dir / "test_archive1.zip"
        archive_path2 = tmp_dir / "test_archive2.zip"

        proc1 = subprocess.run(
            [sys.executable, str(script), "--out", str(archive_path1)],
            cwd=root_dir,
            capture_output=True,
            text=True,
            timeout=300,
            env=environment,
            check=False,
        )
        if proc1.returncode:
            print(proc1.stdout + proc1.stderr, file=sys.stderr)
            return ["archive producer failed on first build"]

        proc2 = subprocess.run(
            [sys.executable, str(script), "--out", str(archive_path2)],
            cwd=root_dir,
            capture_output=True,
            text=True,
            timeout=300,
            env=environment,
            check=False,
        )
        if proc2.returncode:
            print(proc2.stdout + proc2.stderr, file=sys.stderr)
            return ["archive producer failed on second build"]

        digest1 = sha256_of(archive_path1)
        digest2 = sha256_of(archive_path2)
        if digest1 != digest2:
            problems.append(f"archive builder is non-deterministic: {digest1} != {digest2}")

        prefix = PAPER_STEM
        expected = {f"{prefix}/{relative}" for relative in entries}
        expected.add(f"{prefix}/SHA256SUMS")
        with zipfile.ZipFile(archive_path1) as handle:
            names = handle.namelist()
            if len(names) != len(set(names)):
                problems.append("archive has duplicate members")
            if set(names) != expected:
                diff = set(names) ^ expected
                problems.append(f"archive member set mismatch: {diff}")
            for rel, expected_hash in entries.items():
                member_name = f"{prefix}/{rel}"
                if member_name in names:
                    data = handle.read(member_name)
                    h = hashlib.sha256(data).hexdigest()
                    if h != expected_hash:
                        problems.append(f"archive member {rel} content hash mismatch: {h} != {expected_hash}")

    if not problems:
        print(f"archive: content-equivalent deterministic build verified (2 independent builds byte-identical: {digest1[:16]}..., {len(entries) + 1} members)")
    return problems


def main(argv: list[str]) -> int:
    entries = parse_manifest()
    problems = (
        check_hashes(entries)
        + sweep_unlisted(entries)
        + check_required(entries)
        + check_zenodo_metadata()
        + check_public_metrics()
        + check_claim_code_map()
        + check_notebooks()
        + check_pdf_source_synchronization()
    )
    if problems:
        for problem in problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        print(f"verification FAILED: {len(problems)} package problem(s)")
        return 1
    print(f"files: all {len(entries)} pinned members verified")
    print("claim-map: all machine-facing targets resolved successfully")

    return_code, summary, counts, coverage_problems = run_tests()
    if return_code or coverage_problems:
        for problem in coverage_problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        print(f"verification FAILED: test or coverage gate failed -- {summary}")
        return 1
    print(f"tests: {summary}")
    for mod, (cov, total) in counts.items():
        print(f"coverage: {mod}: {cov}/{total} ({100.0 * cov / total:.2f}%)")

    match = re.search(r"(\d+)\s+passed", summary)
    collected_count = int(match.group(1)) if match else 0
    if collected_count != 81:
        problems.append(f"test suite ran {collected_count} tests, expected exactly 81")

    axiom_count = 0
    if "--lean" in argv:
        lean_problems, axiom_count = run_lean()
        problems.extend(lean_problems)
        problems.extend(check_archive_reproducibility(entries))
    if problems:
        for problem in problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        print(f"verification FAILED: {len(problems)} problem(s)")
        return 1

    detail = f", {axiom_count} axiom reports" if "--lean" in argv else ""
    print(f"verified: {len(entries)} files pinned, tests passed{detail}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
