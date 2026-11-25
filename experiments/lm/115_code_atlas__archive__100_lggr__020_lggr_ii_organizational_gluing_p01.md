# code bundle for atlas/archive/100_lggr/020_lggr_ii_organizational_gluing

Part 1. Unique sources: 20.

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/verify_deposit.py.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/verify_deposit.py`
- sha256: `03f46c74dd9dfd9e7e46b84c4e2a96a3d38847b0ccfc1e289f5606ea3b2cd827`
- words: 3171

```python
#!/usr/bin/env python3
"""One-command verifier for the Local Green, Global Red II (Organizational Gluing) deposit.

Deterministic, and it fails in both directions. Four checks, all required:

1. Every file listed in SHA256SUMS exists and hashes to its recorded value.
2. Sweep: no file is present in the deposit tree that SHA256SUMS does not
   list (SHA256SUMS itself and build/cache noise excepted). Both directions,
   so neither an altered file nor a smuggled extra file passes.
3. The files a reader needs in order to re-run anything are present and
   pinned -- not merely present on disk.
4. The full Python suite passes with no failures, errors, or skips, while the
   branch-aware production coverage remains at least 95 percent.

Optionally (`--lean`) it also runs `lake build` and elaborates the axiom
census, requiring a clean build and no axiom outside the recorded whitelist.
Lean is off by default because it needs a toolchain a reader may not have;
everything else uses the package's ``dev`` dependency set.

Exit status is 0 only if every check passes. The final line is a summary.

A hash match certifies that the bytes on disk are the bytes that were
hashed. It is not evidence for any mathematical claim in the paper.
"""

from __future__ import annotations

import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / "SHA256SUMS"

# Build output, caches and scratch are not deposit members. `b` is the Lake
# buildDir set in lean4/lakefile.lean; its files embed absolute local paths.
IGNORED_DIR_NAMES = {
    "__pycache__", ".pytest_cache", ".lake", "b", "scratch",
    ".ipynb_checkpoints", ".mypy_cache", ".ruff_cache", ".git",
    # Repository review records are not part of the public deposit payload.
    "_support",
    "dev_rips",
    "rt",
}
RELEASE_DATE = "2026-10-15"
ARCHIVE_NAME = f"{ROOT.name}_{RELEASE_DATE}.zip"
IGNORED_FILE_NAMES = {
    "SHA256SUMS",
    ".coverage",
    "DEPOSIT_CHECKLIST.md",
    ARCHIVE_NAME,
    "0_lggr_ii_organizational_gluing.pdf",
    f"1_{ARCHIVE_NAME}",
}

REQUIRED_FILES = (
    "code/organizational_gluing_core.py",
    "code/generate_figures.py",
    "code/tests/test_organizational_gluing_core.py",
    "code/tests/test_invasive_injections.py",
    "code/tests/test_notebook.py",
    "code/tests/test_release_contract.py",
    "jupyter_notebooks/lggr_ii_organizational_gluing.ipynb",
    "lggr_ii_organizational_gluing.md",
    "lggr_ii_organizational_gluing.tex",
    "lggr_ii_organizational_gluing.pdf",
    "lggr_ii_organizational_gluing_claim_ledger.md",
    "lggr_ii_organizational_gluing_change_log.md",
    "public_export/figure_1_organizational_cut_architecture.png",
    "public_export/figure_1_organizational_cut_architecture.pdf",
    "public_export/figure_2_case_studies_defect_matrix.png",
    "public_export/figure_2_case_studies_defect_matrix.pdf",
    "docs/claim_code_map.yaml",
    "docs/lean_claim_map.md",
    "docs/descriptions.md",
    "docs/keywords.md",
    "docs/mutation_audit.md",
    "docs/nonclaims.md",
    "docs/quick_start.md",
    "docs/references.md",
    "lean4/01_certified_closure.lean",
    "lean4/02_boundary_sufficiency.lean",
    "lean4/03_non_additivity.lean",
    "lean4/04_carrier_boundary_obstruction.lean",
    "lean4/05_detector_adequacy.lean",
    "lean4/core.lean",
    "lean4/lggr_ii_organizational_gluing.lean",
    "lean4/primitive_difference.lean",
    "lean4/lakefile.lean",
    "lean4/lake-manifest.json",
    "lean4/lean-toolchain",
    "lean4/check_axioms.lean",
    "lean4/axiom_report.txt",
    "LICENSE",
    "LICENSE-CODE",
    "MANIFEST.sha256",
    "pyproject.toml",
    "uv.lock",
    "README.md",
    "scripts/build_deposit_zip.py",
    "scripts/build_paper_artifacts.py",
    "scripts/obstruction-preamble.tex",
    "scripts/regen_sha256sums.py",
    "verify_deposit.py",
    "zenodo_metadata.json",
)

AXIOM_WHITELIST = frozenset({"Quot.sound", "Classical.choice"})
CANONICAL_PREAMBLE_SHA256 = (
    "e2a8ac43c7abd8b971916d51e68f126798352d1bc0f2f05e3b2764c8176fb6dd"
)
LEAN_TARGET = "LGGR2"
EXPECTED_AXIOM_REPORTS = 18

LEAN_MAP_ROWS = (
    ("M1", "PaperAE005.orgDelta_range", "lean4/03_non_additivity.lean", "MECHANIZED"),
    ("M2", "PaperAE005.orgDelta_is_negative_one_iff", "lean4/03_non_additivity.lean", "MECHANIZED"),
    ("M3", "PaperAE005.weak_boundary_sufficiency_does_not_force_factorization", "lean4/02_boundary_sufficiency.lean", "MECHANIZED"),
    ("M4", "PaperAE005.product_sufficiency_iff_evaluator_factorization", "lean4/02_boundary_sufficiency.lean", "MECHANIZED"),
    ("M5", "PaperAE005.three_binary_defects_sum_can_leave_binary_range", "lean4/03_non_additivity.lean", "MECHANIZED"),
    ("M6", "PaperAE005.zero_defect_does_not_imply_all_pass", "lean4/05_detector_adequacy.lean", "MECHANIZED"),
    ("M7", "PaperAE005.aligned_validator_forces_zero_defect", "lean4/05_detector_adequacy.lean", "MECHANIZED"),
    ("M7", "PaperAE005.aligned_validator_proxy_collapsing_detector", "lean4/05_detector_adequacy.lean", "MECHANIZED-SUPPORT"),
    ("M8", "PaperAE005.boundary_carrier_mixing_blocks_quotient_factorization", "lean4/04_carrier_boundary_obstruction.lean", "MECHANIZED"),
    ("M9", "PaperAE005.boundary_carrier_mixing_forces_lggr", "lean4/04_carrier_boundary_obstruction.lean", "MECHANIZED"),
    ("D1", "PaperAE005.governancePrerequisitesSatisfied", "lean4/01_certified_closure.lean", "MECHANIZED-DEFINITION"),
    ("D1", "PaperAE005.governance_prerequisites_require_auth", "lean4/01_certified_closure.lean", "MECHANIZED"),
)

LEDGER_MECHANIZATION = {
    "M1": "LEAN", "M2": "LEAN", "M3": "LEAN", "M4": "LEAN",
    "M5": "LEAN", "M6": "LEAN", "M7": "LEAN", "M8": "LEAN",
    "M9": "LEAN", "D1": "LEAN", "D2": "PYTHON", "D3": "PYTHON",
    "I1": "PROSE", "I2": "PYTHON", "R1": "PYTHON", "R2": "PYTHON",
}

PUBLIC_TEXT_FILES = (
    "README.md",
    "lggr_ii_organizational_gluing.md",
    "lggr_ii_organizational_gluing.tex",
    "lggr_ii_organizational_gluing_claim_ledger.md",
    "lggr_ii_organizational_gluing_change_log.md",
    "docs/descriptions.md",
    "docs/keywords.md",
    "docs/lean_claim_map.md",
    "docs/mutation_audit.md",
    "docs/nonclaims.md",
    "docs/quick_start.md",
    "docs/references.md",
    "jupyter_notebooks/lggr_ii_organizational_gluing.ipynb",
    "zenodo_metadata.json",
)

FORBIDDEN_PUBLIC_PATTERNS = (
    re.compile(r"Authority\s*Effect", re.IGNORECASE),
    re.compile(r"authority_effect", re.IGNORECASE),
    re.compile(r"GlobalGreen", re.IGNORECASE),
    re.compile(r"\brole[- ]receipt", re.IGNORECASE),
    re.compile(r"\bpipeline custody\b", re.IGNORECASE),
    re.compile(r"\bi3_review_receipt\b", re.IGNORECASE),
    re.compile(r"\bagent_proposal\b", re.IGNORECASE),
    re.compile(r"\breceipts?\b", re.IGNORECASE),
)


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
    current = root_dir
    for part in pure.parts:
        current = current / part
        if current.is_symlink():
            unsafe = True
            break
    if unsafe:
        print(
            f"FAIL: SHA256SUMS line {lineno} has unsafe path {relative!r}",
            file=sys.stderr,
        )
        raise SystemExit(1)
    return candidate


def parse_manifest(
    manifest_path: Path = MANIFEST, root_dir: Path = ROOT
) -> dict[str, str]:
    """Parse SHA256SUMS lines of the form '<sha256>  <relative/path>'."""
    if not manifest_path.is_file():
        print("FAIL: SHA256SUMS is missing", file=sys.stderr)
        raise SystemExit(1)
    entries: dict[str, str] = {}
    seen_files_casefold: set[str] = set()
    seen_dirs: dict[str, str] = {}
    for lineno, raw in enumerate(
        manifest_path.read_text(encoding="utf-8").splitlines(), start=1
    ):
        line = raw.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2 or re.fullmatch(r"[0-9a-fA-F]{64}", parts[0]) is None:
            print(f"FAIL: SHA256SUMS line {lineno} is malformed: {raw!r}", file=sys.stderr)
            raise SystemExit(1)
        digest, rel = parts[0].lower(), parts[1].strip().lstrip("*")
        _validated_manifest_path(rel, lineno, root_dir)
        key = rel.casefold()
        if key in seen_files_casefold:
            print(f"FAIL: SHA256SUMS lists {rel} more than once", file=sys.stderr)
            raise SystemExit(1)
        if key in seen_dirs:
            print(
                f"FAIL: SHA256SUMS path {rel!r} collides with directory {seen_dirs[key]!r}",
                file=sys.stderr,
            )
            raise SystemExit(1)
        pure = PurePosixPath(rel)
        for i in range(1, len(pure.parts)):
            dir_parts = pure.parts[:i]
            dir_str = "/".join(dir_parts)
            dir_cf = dir_str.casefold()
            if dir_cf in seen_files_casefold:
                print(
                    f"FAIL: SHA256SUMS directory component {dir_str!r} collides with file path",
                    file=sys.stderr,
                )
                raise SystemExit(1)
            if dir_cf in seen_dirs:
                if seen_dirs[dir_cf] != dir_str:
                    print(
                        f"FAIL: SHA256SUMS directory component case collision: {dir_str!r} vs {seen_dirs[dir_cf]!r}",
                        file=sys.stderr,
                    )
                    raise SystemExit(1)
            else:
                seen_dirs[dir_cf] = dir_str
        seen_files_casefold.add(key)
        entries[rel] = digest
    return entries


def check_hashes(entries: dict[str, str], root_dir: Path = ROOT) -> list[str]:
    problems: list[str] = []
    for rel, digest in sorted(entries.items()):
        path = root_dir / rel
        if not path.is_file():
            problems.append(f"missing file listed in SHA256SUMS: {rel}")
            continue
        actual = sha256_of(path)
        if actual != digest:
            problems.append(f"hash mismatch for {rel}: manifest {digest}, actual {actual}")
    return problems


def sweep_unlisted(entries: dict[str, str], root_dir: Path = ROOT) -> list[str]:
    problems: list[str] = []
    for path in sorted(root_dir.rglob("*")):
        if not path.is_file():
            continue
        rel_parts = path.relative_to(root_dir).parts
        if any(
            part in IGNORED_DIR_NAMES or part.endswith(".egg-info")
            for part in rel_parts[:-1]
        ):
            continue
        rel = "/".join(rel_parts)
        if (
            rel in IGNORED_FILE_NAMES
            or path.name in IGNORED_FILE_NAMES
            or path.name.startswith(".coverage")
        ):
            continue
        if rel not in entries:
            problems.append(f"file present but not listed in SHA256SUMS: {rel}")
    return problems


def check_required(entries: dict[str, str], root_dir: Path = ROOT) -> list[str]:
    problems: list[str] = []
    for required in REQUIRED_FILES:
        if required not in entries:
            problems.append(f"required file not pinned in SHA256SUMS: {required}")
        elif not (root_dir / required).is_file():
            problems.append(f"required file missing on disk: {required}")
    return problems


def _normalized_lean_text(path: Path) -> str:
    return path.read_text(encoding="utf-8").replace("\r\n", "\n").replace("\r", "\n")


def lean_statement_hash(path: Path, declaration: str) -> str:
    """Hash the exact normalized declaration statement, excluding its body."""
    text = _normalized_lean_text(path)
    local_name = declaration.rsplit(".", 1)[-1]
    start_match = re.search(
        rf"(?m)^(?:theorem|def|abbrev)\s+{re.escape(local_name)}\b", text
    )
    if start_match is None:
        raise ValueError(f"declaration not found: {declaration} in {path.name}")
    end = text.find(":=", start_match.start())
    if end < 0:
        raise ValueError(f"declaration body delimiter not found: {declaration}")
    statement = text[start_match.start():end].rstrip().encode("utf-8")
    return hashlib.sha256(statement).hexdigest()


def lean_import_hash(path: Path) -> str:
    """Hash normalized top-level import lines in source order."""
    text = _normalized_lean_text(path)
    imports = [line for line in text.split("\n") if line.startswith("import ")]
    block = (("\n".join(imports) + "\n") if imports else "").encode("utf-8")
    return hashlib.sha256(block).hexdigest()


def check_lean_claim_map(root_dir: Path = ROOT) -> list[str]:
    """Check claim/declaration coverage and the pinned statement/import hashes."""
    path = root_dir / "docs" / "lean_claim_map.md"
    if not path.is_file():
        return ["docs/lean_claim_map.md is missing"]
    text = path.read_text(encoding="utf-8")
    required_markers = (
        "**Default build target:** `LGGR2`",
        "**Lean version:** `4.33.1`",
        "**Build result:** 11 jobs completed successfully",
        "**Axiom result:** 18 reports; 17 axiom-free; one uses only `Quot.sound`",
    )
    problems = [
        f"lean claim map missing current-check marker: {marker}"
        for marker in required_markers if marker not in text
    ]

    rows: list[tuple[str, str, str, str, str, str]] = []
    for line in text.splitlines():
        if not line.startswith("| `"):
            continue
        cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
        if len(cells) != 6:
            problems.append(f"malformed lean claim-map row: {line}")
            continue
        rows.append(tuple(cell.strip("`") for cell in cells))  # type: ignore[arg-type]

    expected = set(LEAN_MAP_ROWS)
    actual = {(claim, decl, source, status) for claim, decl, source, status, _, _ in rows}
    for missing in sorted(expected - actual):
        problems.append(f"lean claim map missing row: {missing}")
    for extra in sorted(actual - expected):
        problems.append(f"lean claim map has unexpected row: {extra}")
    if len(rows) != len(actual):
        problems.append("lean claim map contains duplicate declaration rows")

    for claim, declaration, source, status, statement_digest, import_digest in rows:
        if (claim, declaration, source, status) not in expected:
            continue
        source_path = root_dir / source
        if not source_path.is_file():
            problems.append(f"lean claim source missing: {source}")
            continue
        try:
            expected_statement = lean_statement_hash(source_path, declaration)
            expected_import = lean_import_hash(source_path)
        except ValueError as exc:
            problems.append(str(exc))
            continue
        if statement_digest != expected_statement:
            problems.append(
                f"statement hash mismatch for {declaration}: "
                f"map {statement_digest}, actual {expected_statement}"
            )
        if import_digest != expected_import:
            problems.append(
                f"import hash mismatch for {source}: "
                f"map {import_digest}, actual {expected_import}"
            )
    return problems


def check_ledger_mechanization(root_dir: Path = ROOT) -> list[str]:
    """Require a complete host-readable Mechanization column in the ledger."""
    path = root_dir / "lggr_ii_organizational_gluing_claim_ledger.md"
    text = path.read_text(encoding="utf-8")
    header: list[str] | None = None
    actual: dict[str, str] = {}
    problems: list[str] = []
    for line in text.splitlines():
        if not line.strip().startswith("|"):
            continue
        cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
        lowered = [cell.lower() for cell in cells]
        if header is None and "id" in lowered and "mechanization" in lowered:
            header = lowered
            continue
        if header is None or all(set(cell) <= set("-: ") for cell in cells):
            continue
        row = dict(zip(header, cells))
        claim_id = row.get("id", "").strip().strip("`")
        if claim_id in actual:
            problems.append(f"duplicate claim-ledger row: {claim_id}")
        elif claim_id:
            actual[claim_id] = row.get("mechanization", "").strip()
    if header is None:
        return ["claim ledger lacks a structured Mechanization column"]
    for missing in sorted(set(LEDGER_MECHANIZATION) - set(actual)):
        problems.append(f"claim ledger missing mechanization row: {missing}")
    for extra in sorted(set(actual) - set(LEDGER_MECHANIZATION)):
        problems.append(f"unexpected claim-ledger row: {extra}")
    for claim_id, expected in LEDGER_MECHANIZATION.items():
        if actual.get(claim_id) != expected:
            problems.append(
                f"claim-ledger mechanization mismatch for {claim_id}: "
                f"expected {expected}, got {actual.get(claim_id)!r}"
            )
    return problems


def _description_block(text: str, heading: str) -> str:
    match = re.search(
        rf"(?ms)^## {re.escape(heading)}\s*\n(.*?)(?=^## |\Z)", text
    )
    return " ".join(match.group(1).split()) if match else ""


def check_descriptions(root_dir: Path = ROOT) -> list[str]:
    """Keep the two public descriptions explicit and Zenodo on the primary text."""
    text = (root_dir / "docs" / "descriptions.md").read_text(encoding="utf-8")
    primary = _description_block(text, "Primary description")
    secondary = _description_block(text, "Secondary description")
    problems: list[str] = []
    if not primary:
        problems.append("docs/descriptions.md lacks a Primary description block")
    if not secondary:
        problems.append("docs/descriptions.md lacks a Secondary description block")
    metadata = json.loads((root_dir / "zenodo_metadata.json").read_text(encoding="utf-8"))
    zenodo_description = " ".join(str(metadata.get("description", "")).split())
    if primary and zenodo_description != primary:
        problems.append("zenodo_metadata.json description does not equal the Primary description")
    return problems


def check_build_contract(root_dir: Path = ROOT) -> list[str]:
    """Pin the shared-kit, pdfLaTeX, two-pass artifact-build contract."""
    problems: list[str] = []
    preamble = root_dir / "scripts" / "obstruction-preamble.tex"
    if not preamble.is_file():
        problems.append("packaged obstruction preamble is missing")
    elif sha256_of(preamble) != CANONICAL_PREAMBLE_SHA256:
        problems.append("packaged obstruction preamble differs from the canonical kit")
    script = (root_dir / "scripts" / "build_paper_artifacts.py").read_text(
        encoding="utf-8"
    )
    forbidden = ("xelatex", "lualatex", "--number-sections")
    for token in forbidden:
        if token in script.lower():
            problems.append(f"artifact builder contains forbidden option or engine: {token}")
    required = (
        'PDFLATEX_RUNS = 2',
        'SOURCE_DATE_EPOCH = "1789473600"',
        CANONICAL_PREAMBLE_SHA256,
        '"lake", "build", LEAN_TARGET',
        'AXIOM_REPORT.write_text',
    )
    for marker in required:
        if marker not in script:
            problems.append(f"artifact builder lacks required marker: {marker}")
    archive_script = (root_dir / "scripts" / "build_deposit_zip.py").read_text(
        encoding="utf-8"
    )
    for marker in (
        'ZIP_DATE = (2026, 10, 15, 0, 0, 0)',
        'RELEASE_DATE = "2026-10-15"',
        'f"{ROOT.name}_{RELEASE_DATE}.zip"',
    ):
        if marker not in archive_script:
            problems.append(f"archive builder lacks required marker: {marker}")
    tex = root_dir / "lggr_ii_organizational_gluing.tex"
    if tex.is_file():
        tex_text = tex.read_text(encoding="utf-8")
        if "% obstruction_preamble.tex — shared house style" not in tex_text:
            problems.append("generated TeX does not embed the canonical obstruction preamble")
        if "\\pdftrailerid{}" not in tex_text:
            problems.append("generated TeX does not suppress the nondeterministic trailer ID")
    return problems


def coverage_rates(totals: dict[str, object]) -> tuple[float, float]:
    statements = int(totals.get("num_statements", 0))
    covered_lines = int(totals.get("covered_lines", 0))
    branches = int(totals.get("num_branches", 0))
    covered_branches = int(totals.get("covered_branches", 0))
    line_rate = 0.0 if statements == 0 else 100.0 * covered_lines / statements
    branch_rate = 0.0 if branches == 0 else 100.0 * covered_branches / branches
    return line_rate, branch_rate


def coverage_gate_problems(
    totals: dict[str, object], threshold: float = 95.0
) -> list[str]:
    """Enforce line/statement and branch coverage as separate production gates."""
    statements = int(totals.get("num_statements", 0))
    branches = int(totals.get("num_branches", 0))
    problems = []
    if statements == 0:
        problems.append("coverage report contains zero statements")
    if branches == 0:
        problems.append("coverage report contains zero branches")
    line_rate, branch_rate = coverage_rates(totals)
    if line_rate < threshold:
        problems.append(f"line coverage {line_rate:.2f}% is below {threshold:.2f}%")
    if branch_rate < threshold:
        problems.append(f"branch coverage {branch_rate:.2f}% is below {threshold:.2f}%")
    return problems


def check_public_language(root_dir: Path = ROOT) -> list[str]:
    """Keep reader-facing package surfaces free of internal process dialect."""
    problems: list[str] = []
    for rel in PUBLIC_TEXT_FILES:
        path = root_dir / rel
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8")
        for pattern in FORBIDDEN_PUBLIC_PATTERNS:
            match = pattern.search(text)
            if match:
                line = text.count("\n", 0, match.start()) + 1
                problems.append(
                    f"forbidden public-language token {match.group(0)!r} in {rel}:{line}"
                )
    return problems


def run_tests(root_dir: Path = ROOT) -> tuple[int, str, float, float]:
    """Run tests and return status, summary, line rate, and branch rate."""
    with tempfile.TemporaryDirectory(prefix="lggr2-pytest-") as raw:
        coverage_json = Path(raw) / "coverage.json"
        basetemp = Path(raw) / "pytest"
        basetemp.mkdir(parents=True, exist_ok=True)
        proc = subprocess.run(
            [
                sys.executable, "-m", "pytest", "-q", "-n", "4",
                "--basetemp", str(basetemp),
                "-p", "no:cacheprovider", "-p", "no:asyncio", "--no-header",
                "--cov=organizational_gluing_core", "--cov=generate_figures",
                "--cov-branch", "--cov-report=term-missing",
                f"--cov-report=json:{coverage_json}",
            ],
            cwd=str(root_dir), capture_output=True, text=True,
        )
        out = (proc.stdout or "") + (proc.stderr or "")
        tail = [ln for ln in out.splitlines() if ln.strip()]
        passed_lines = [ln for ln in tail if re.search(r"\d+ passed", ln)]
        summary = passed_lines[-1] if passed_lines else (tail[-1] if tail else "(no pytest output)")
        if proc.returncode != 0 or not coverage_json.is_file():
            print(out, file=sys.stderr)
            return proc.returncode or 1, summary, 0.0, 0.0
        totals = json.loads(coverage_json.read_text(encoding="utf-8"))["totals"]
        line_rate, branch_rate = coverage_rates(totals)
        gate_problems = coverage_gate_problems(totals)
        if gate_problems:
            print("\n".join(f"FAIL: {problem}" for problem in gate_problems), file=sys.stderr)
            return 1, summary, line_rate, branch_rate
    return 0, summary, line_rate, branch_rate


def _normalized_output(text: str) -> str:
    lines = text.replace("\r\n", "\n").replace("\r", "\n").splitlines()
    return "\n".join(line.rstrip() for line in lines).strip() + "\n"


EXPECTED_AXIOM_DECLARATIONS = (
    "PaperAE005.certified_closure_requires_auth",
    "PaperAE005.boundary_owner_not_sufficient",
    "PaperAE005.weak_boundary_sufficiency_does_not_force_factorization",
    "PaperAE005.product_sufficiency_iff_evaluator_factorization",
    "PaperAE005.three_binary_defects_sum_can_leave_binary_range",
    "PaperAE005.organizational_lggr_instance",
    "PaperAE005.orgDelta_range",
    "PaperAE005.orgDelta_is_negative_one_iff",
    "PaperAE005.boundary_carrier_mixing_forces_lggr",
    "PaperAE005.boundary_carrier_mixing_blocks_quotient_factorization",
    "PaperAE005.aligned_validator_collapsing_detector",
    "PaperAE005.aligned_validator_proxy_collapsing_detector",
    "PaperAE005.red_verdict_sound_detection",
    "PaperAE005.green_verdict_unsound_as_certificate",
    "PaperAE005.governance_prerequisites_require_auth",
    "PaperAE005.governancePrerequisitesSatisfied",
    "PaperAE005.zero_defect_does_not_imply_all_pass",
    "PaperAE005.aligned_validator_forces_zero_defect",
)


def _normalize_lean_version(lean_version: str) -> str:
    return re.sub(
        r",\s*[a-zA-Z0-9_]+-(?:w64-windows-gnu|unknown-linux-gnu|apple-darwin)[^,]*,",
        ",",
        lean_version.strip(),
    )


def _render_axiom_report(lean_version: str, census: str) -> str:
    return (
        "Paper II Lean axiom report\n"
        "Date: 2026-10-15\n"
        f"Toolchain: {_normalize_lean_version(lean_version)}\n"
        f"Build target: {LEAN_TARGET}\n"
        "Build result: success\n"
        "Census command: lake env lean check_axioms.lean\n\n"
        f"{_normalized_output(census)}"
    )


def _parse_axiom_reports(text: str) -> tuple[dict[str, list[str]], list[str]]:
    reports: dict[str, list[str]] = {}
    problems: list[str] = []
    for line in text.splitlines():
        line = line.strip()
        if not line or not line.startswith("'"):
            continue
        m_decl = re.search(r"^'([^']+)'", line)
        if not m_decl:
            problems.append(f"could not parse declaration from axiom report: {line}")
            continue
        decl = m_decl.group(1)
        if decl in reports:
            problems.append(f"duplicate axiom report for declaration: {decl}")
            continue
        if "does not depend on any axioms" in line:
            reports[decl] = []
            continue
        _, _, tail = line.partition("depends on axioms: ")
        names = [n.strip(" []") for n in re.split(r"[,\s]+", tail) if n.strip(" []")]
        reports[decl] = names
    return reports, problems


def _axiom_reports(lean_dir: Path) -> tuple[list[str], str, str | None]:
    """Collect `#print axioms` reports."""
    census = lean_dir / "check_axioms.lean"
    if census.is_file():
        proc = subprocess.run(["lake", "env", "lean", "check_axioms.lean"],
                              cwd=str(lean_dir), capture_output=True, text=True)
        if proc.returncode != 0:
            detail = proc.stdout + proc.stderr
            return [], "", "axiom census failed to elaborate: " + detail.strip()
        census = (proc.stdout or "") + (proc.stderr or "")
        return [ln for ln in census.splitlines() if ln.strip().startswith("'")], census, None
    build = subprocess.run(["lake", "build"], cwd=str(lean_dir),
                           capture_output=True, text=True)
    reports = [ln for ln in build.stdout.splitlines() if ln.strip().startswith("'")]
    if not reports:
        for f in lean_dir.glob("*.lean"):
            f.touch()
        build = subprocess.run(["lake", "build"], cwd=str(lean_dir),
                               capture_output=True, text=True)
        reports = [ln for ln in build.stdout.splitlines() if ln.strip().startswith("'")]
    census = (build.stdout or "") + (build.stderr or "")
    return reports, census, None


def run_lean(root_dir: Path = ROOT) -> list[str]:
    """Build a short-path copy, then run the axiom census.

    The package path is long enough to exceed legacy Windows path limits in
    Lean's object-file writer. Copying source files to the system temporary
    directory makes the same source replayable without mutating the deposit.
    """
    problems: list[str] = []
    source = root_dir / "lean4"
    for path in source.glob("*.lean"):
        if re.search(r"\b(?:sorry|admit)\b", path.read_text(encoding="utf-8")):
            problems.append(f"placeholder proof token in {path.name}")
    if problems:
        return problems
    with tempfile.TemporaryDirectory(prefix="lggr2-lean-") as raw:
        lean_dir = Path(raw)
        for path in source.iterdir():
            if path.is_file():
                shutil.copy2(path, lean_dir / path.name)
        version = subprocess.run(
            ["lake", "env", "lean", "--version"], cwd=str(lean_dir),
            capture_output=True, text=True,
        )
        if version.returncode != 0:
            problems.append("Lean version check failed")
            return problems
        lean_version = _normalized_output(
            (version.stdout or "") + (version.stderr or "")
        ).strip()
        build = subprocess.run(["lake", "build", LEAN_TARGET], cwd=str(lean_dir),
                               capture_output=True, text=True)
        if build.returncode != 0:
            problems.append("lake build failed")
            print(build.stdout + build.stderr, file=sys.stderr)
            return problems
        reports, census, err = _axiom_reports(lean_dir)
        if err:
            problems.append(err)
            return problems
    report_path = source / "axiom_report.txt"
    if not report_path.is_file():
        problems.append("captured axiom report is missing")
        return problems
    stored_report = report_path.read_text(encoding="utf-8")
    for triple in ("w64-windows-gnu", "unknown-linux-gnu", "apple-darwin"):
        if triple in stored_report:
            problems.append(f"platform target triple {triple!r} found in stored axiom report")

    # Verify toolchain identity independently from platform target triple
    m_stored_toolchain = re.search(r"(?m)^Toolchain:\s*(.+)$", stored_report)
    expected_toolchain = f"Toolchain: {_normalize_lean_version(lean_version)}"
    if not m_stored_toolchain:
        problems.append("stored axiom report lacks a Toolchain line")
    elif m_stored_toolchain.group(0).strip() != expected_toolchain:
        problems.append(
            f"stored toolchain {m_stored_toolchain.group(0).strip()!r} does not match "
            f"current normalized toolchain {expected_toolchain!r}"
        )

    # Compare declaration and axiom content separately
    census_decls, census_errs = _parse_axiom_reports(census)
    stored_decls, stored_errs = _parse_axiom_reports(stored_report)
    problems.extend(census_errs)
    problems.extend(stored_errs)

    if len(census_decls) != EXPECTED_AXIOM_REPORTS:
        problems.append(
            f"axiom census produced {len(census_decls)} distinct reports, expected {EXPECTED_AXIOM_REPORTS}"
        )
    missing = set(EXPECTED_AXIOM_DECLARATIONS) - set(census_decls)
    if missing:
        problems.append(f"axiom census missing expected declarations: {sorted(missing)}")
    extra = set(census_decls) - set(EXPECTED_AXIOM_DECLARATIONS)
    if extra:
        problems.append(f"axiom census has unexpected declarations: {sorted(extra)}")

    for decl, axioms in census_decls.items():
        for ax in axioms:
            if ax not in AXIOM_WHITELIST:
                problems.append(f"axiom outside whitelist: {ax} in {decl}")

    if census_decls != stored_decls:
        problems.append("census declaration/axiom content differs from stored axiom report")

    if not problems:
        print(f"lean: build clean, {len(census_decls)} axiom reports, all within "
              f"{sorted(AXIOM_WHITELIST)}")
    return problems


def check_release_archive(entries: dict[str, str], root_dir: Path = ROOT) -> list[str]:
    """Verify source-to-release agreement against the release candidate archive."""
    archive_name = f"{root_dir.name}_{RELEASE_DATE}.zip"
    archive_path = root_dir / archive_name
    if not archive_path.is_file():
        return [f"release archive is missing: {archive_name}"]
    problems: list[str] = []

    canonical_pdf = root_dir / f"{root_dir.name}.pdf"
    upload_pdf = root_dir / f"0_{root_dir.name}.pdf"
    if upload_pdf.is_file() and canonical_pdf.is_file():
        if sha256_of(upload_pdf) != sha256_of(canonical_pdf):
            problems.append(f"upload PDF {upload_pdf.name} differs from canonical PDF {canonical_pdf.name}")

    obsolete_zip = root_dir / f"1_{archive_name}"
    if obsolete_zip.is_file():
        problems.append(f"obsolete archive {obsolete_zip.name} must be removed")

    try:
        import zipfile
        with zipfile.ZipFile(archive_path, "r") as zf:
            names = zf.namelist()
            if len(names) != len(set(names)):
                problems.append("release archive contains duplicate member names")
            prefix = root_dir.name
            expected_members = {f"{prefix}/{rel}" for rel in entries}
            expected_members.add(f"{prefix}/SHA256SUMS")
            if set(names) != expected_members:
                missing = sorted(expected_members - set(names))
                extra = sorted(set(names) - expected_members)
                if missing:
                    problems.append(f"release archive missing members: {missing[:5]}")
                if extra:
                    problems.append(f"release archive contains unexpected members: {extra[:5]}")
            for info in zf.infolist():
                if info.date_time != (2026, 10, 15, 0, 0, 0):
                    problems.append(
                        f"release archive timestamp drift in {info.filename}: {info.date_time}"
                    )
                    break
            for member in names:
                rel = member.partition("/")[2]
                disk_path = root_dir / rel
                if not disk_path.is_file():
                    problems.append(f"release archive member missing on disk: {rel}")
                    continue
                if zf.read(member) != disk_path.read_bytes():
                    problems.append(f"release archive member differs from disk source: {rel}")
    except Exception as exc:
        problems.append(f"could not verify release archive: {exc}")
    return problems


def main(argv: list[str]) -> int:
    entries = parse_manifest()
    problems = (
        check_hashes(entries)
        + sweep_unlisted(entries)
        + check_required(entries)
        + check_release_archive(entries)
        + check_descriptions()
        + check_build_contract()
        + check_public_language()
    )
    for p in problems:
        print(f"FAIL: {p}", file=sys.stderr)
    if problems:
        print(f"verification FAILED: {len(problems)} manifest problem(s)")
        return 1
    print(f"SHA256SUMS: all {len(entries)} files verified")

    collected = subprocess.run(
        [sys.executable, "-m", "pytest", "--collect-only", "-q", "-p", "no:cacheprovider"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    match = re.search(r"(\d+) tests collected", collected.stdout + collected.stderr)
    if match is None:
        print("verification FAILED: could not collect tests", file=sys.stderr)
        return 1
    expected = int(match.group(1))

    rc, summary, line_rate, branch_rate = run_tests()
    if rc != 0:
        print(f"verification FAILED: test suite did not pass -- {summary}", file=sys.stderr)
        return 1
    if "xfail" in summary or "error" in summary:
        print(f"verification FAILED: suite was not clean -- {summary}", file=sys.stderr)
        return 1
    if f"{expected} passed" not in summary:
        print(f"verification FAILED: expected {expected} passing tests, got "
              f"-- {summary}", file=sys.stderr)
        return 1
    print(f"tests: {summary}")
    print(f"coverage: lines {line_rate:.2f}%, branches {branch_rate:.2f}%")

    if "--lean" in argv:
        lean_problems = run_lean()
        for p in lean_problems:
            print(f"FAIL: {p}", file=sys.stderr)
        if lean_problems:
            print("verification FAILED: Lean checks did not pass")
            return 1

    print(f"verified: {len(entries)} files pinned, {expected} tests passed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))


```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/code/generate_figures.py.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/code/generate_figures.py`
- sha256: `2f2c358d2656a0333c86a6ce76d47ae920dcf60439ca6988743cb6f8c4d533e4`
- words: 888

```python
"""
Generate the two publication figures for LGGR II.

Renders:
- public_export/figure_1_organizational_cut_architecture.png (.pdf)
- public_export/figure_2_case_studies_defect_matrix.png (.pdf)

The module always uses the headless Agg backend.
"""

from __future__ import annotations

from datetime import datetime, timezone
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


RELEASE_INSTANT = datetime(2026, 9, 15, 12, tzinfo=timezone.utc)
PDF_METADATA = {
    "Title": "Local Green, Global Red II: Organizational Evaluator Gluing",
    "Author": "Jeremy H. Carroll",
    "Creator": "code/generate_figures.py",
    "CreationDate": RELEASE_INSTANT,
    "ModDate": RELEASE_INSTANT,
}


def ensure_export_dir() -> str:
    export_dir = os.path.join(os.path.dirname(__file__), "..", "public_export")
    os.makedirs(export_dir, exist_ok=True)
    return export_dir


def generate_figure_1(export_dir: str):
    """Generates Figure 1: 4-panel organizational cut architecture."""
    fig, axs = plt.subplots(2, 2, figsize=(15, 11))
    fig.suptitle("Local Green, Global Red II: Organizational Evaluator Gluing", fontsize=16, fontweight="bold")

    # Panel A: Truth Table of Evaluator Gluing Defect Δ_E = E_G - E_1 * E_2
    ax_a = axs[0, 0]
    ax_a.set_title("A. Evaluator Gluing Defect Trichotomy Δ_E", fontsize=12, fontweight="bold")
    truth_data = [
        ("0", "0", "0", "0", "0", "Agreement at Joint Failure"),
        ("0", "1", "0", "0", "0", "Agreement (Partial Fail)"),
        ("1", "0", "0", "0", "0", "Agreement (Partial Fail)"),
        ("1", "1", "1", "0", "-1", "Disagreement: Local Green, Global Red (LGGR)"),
        ("0", "0", "0", "1", "+1", "Disagreement: Global-Only Pass"),
        ("0", "1", "0", "1", "+1", "Disagreement: Global-Only Pass"),
        ("1", "0", "0", "1", "+1", "Disagreement: Global-Only Pass"),
        ("1", "1", "1", "1", "0", "Agreement at Joint Pass"),
    ]
    col_labels = ["E1", "E2", "∏ Ei", "EG", "Δ_E", "Regime"]
    col_widths = [0.09, 0.09, 0.11, 0.09, 0.10, 0.52]
    cell_colors = []
    for row in truth_data:
        delta = row[4]
        if delta == "-1":
            cell_colors.append(["#ffcccc"] * len(row))
        elif delta == "+1":
            cell_colors.append(["#fff2cc"] * len(row))
        else:
            cell_colors.append(["#e2f0d9"] * len(row))

    table = ax_a.table(
        cellText=truth_data,
        colLabels=col_labels,
        colWidths=col_widths,
        cellColours=cell_colors,
        loc="center",
        cellLoc="center",
    )
    table.scale(1, 1.4)
    table.auto_set_font_size(False)
    table.set_fontsize(9.5)
    ax_a.axis("off")

    # Panel B: Range Violation (Lemma 4.2.1) vs Shapley Values
    ax_b = axs[0, 1]
    ax_b.set_title("B. Direct sums can leave the Boolean defect range", fontsize=12, fontweight="bold")
    x = np.arange(1, 4)
    individual_defects = [-1, -1, -1]
    cumulative = np.cumsum(individual_defects)

    for val, lbl in [(-1, "-1"), (0, "0"), (1, "+1")]:
        ax_b.axhspan(val - 0.15, val + 0.15, color="#e2f0d9", alpha=0.6)
    ax_b.plot([], [], color="#e2f0d9", linewidth=8, alpha=0.6, label="Allowed Evaluator Defect Values {-1, 0, +1}")
    ax_b.plot(x, cumulative, marker="s", color="crimson", linewidth=2.5, markersize=10, label="Direct Scalar Sum (-1, -2, -3)")
    for xi, yi in zip(x, cumulative):
        ax_b.annotate(f"{yi}", (xi, yi), textcoords="offset points", xytext=(8, 8), fontweight="bold", fontsize=10)
    ax_b.axhline(-1, color="red", linestyle="--", alpha=0.7)
    ax_b.axhline(1, color="green", linestyle="--", alpha=0.7)
    ax_b.set_xticks([1, 2, 3])
    ax_b.set_xticklabels(["Δ_rep (-1)", "+ Δ_auth (-1)", "+ Δ_time (-1)"])
    ax_b.set_ylabel("Accumulated Defect Value")
    ax_b.set_ylim(-3.5, 1.5)
    ax_b.annotate("Range Violation: -3 ∉ {-1, 0, 1}", xy=(3, -3), xytext=(2.0, -2.5),
                 arrowprops=dict(arrowstyle="->", color="black", lw=1.5), fontweight="bold")
    ax_b.legend(loc="upper right", fontsize=9)
    ax_b.grid(True, alpha=0.3)

    # Panel C: three abstract assignments with the same defect.
    ax_c = axs[1, 0]
    ax_c.set_title("C. Three local-green / global-red assignments", fontsize=12, fontweight="bold", pad=16)
    cases = ["Boundary A", "Boundary B", "Boundary C"]
    lpr = [1.0, 1.0, 1.0]  # Local pass model inputs
    gpr = [0.0, 0.0, 0.0]  # Global pass model inputs
    width = 0.35
    ind = np.arange(len(cases))

    ax_c.bar(ind - width/2, lpr, width, label="Local Pass Verdict (E1·E2 = 1)", color="forestgreen")
    ax_c.bar(ind + width/2, gpr, width, label="Global Pass Verdict (EG = 0)", color="firebrick")
    ax_c.set_ylabel("Declared Verdict (Model Input)", fontweight="bold")
    ax_c.set_xticks(ind)
    ax_c.set_xticklabels(cases, fontweight="bold")
    ax_c.set_ylim(0, 1.25)
    ax_c.text(0.5, 1.01, "Boolean inputs, not measured rates",
              transform=ax_c.transAxes, ha="center", fontsize=8.5, fontstyle="italic", color="#444444")
    ax_c.legend(loc="upper right", fontsize=9)
    for i in ind:
        ax_c.text(i, 0.5, "Δ_E = -1\n(LGGR)", ha="center", va="center", color="black", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.3", fc="#ffcccc", ec="red"))
    ax_c.grid(axis="y", alpha=0.3)

    # Panel D: Conjunction & Boundary Governance Architecture
    ax_d = axs[1, 1]
    ax_d.set_title("D. Boundary Governance & Verification Architecture", fontsize=12, fontweight="bold")
    ax_d.axis("off")
    formula_text = (
        "Boolean boundary model:\n\n"
        "  Evaluator Defect: Δ_E = E_G - ∏ E_i ∈ {-1, 0, +1}\n"
        "  Factorization:    E_G = ∏ E_i  (Δ_E = 0)\n\n"
        "Declared governance checks:\n\n"
        "  • G_rep  (Representational sufficiency)\n"
        "  • G_auth (authority + accountability)\n"
        "  • G_time (Temporal coherence)\n\n"
        "Weak-sufficiency counterexample (Proposition 2):\n\n"
        "  G_rep ∧ G_auth ∧ G_time DOES NOT FORCE E_G = ∏ E_i\n"
        "  (Counterexample: R recovers E_G, yet Δ_E = -1)\n\n"
        "Checked-closure eligibility (definition):\n\n"
        "  Requires BOTH evaluator agreement (Δ_E = 0)\n"
        "  AND verified governance prerequisites.\n"
        "  GovernanceReady ==> G_auth  [conjunction elimination]\n\n"
        "Detector note:\n\n"
        "  • RED (Δ_E = -1): Sound detection of non-factorization\n"
        "  • GREEN (Δ_E = 0): Unsound certificate without adequacy\n"
    )
    ax_d.text(0.04, 0.5, formula_text, fontsize=9.5, family="monospace", va="center",
              bbox=dict(boxstyle="round,pad=0.8", fc="#f8f9fa", ec="#dee2e6", lw=2))

    plt.tight_layout()
    png_path = os.path.join(export_dir, "figure_1_organizational_cut_architecture.png")
    pdf_path = os.path.join(export_dir, "figure_1_organizational_cut_architecture.pdf")
    plt.savefig(png_path, dpi=300)
    plt.savefig(pdf_path, metadata=PDF_METADATA)
    plt.close(fig)
    print(f"Saved Figure 1 to {png_path} and {pdf_path}")


def generate_figure_2(export_dir: str):
    """Generate Figure 2: a generic boundary-condition matrix."""
    fig, ax = plt.subplots(figsize=(14, 3.8))
    ax.set_title("Figure 2: Boundary-condition matrix\n"
                 "(declared Boolean assignments)", fontsize=13, fontweight="bold")

    headers = [
        "Scenario",
        "Incoming Side",
        "Outgoing Side",
        "E1 Validator",
        "E2 Validator",
        "EG Evaluator",
        "Ownership state",
        "Δ_E",
    ]
    matrix_data = [
        [
            "A: handoff",
            "Validated input",
            "Integrated output",
            "Unit check 1 (1)",
            "Unit check 2 (1)",
            "End-to-end check (0)",
            "authority only",
            "-1",
        ],
        [
            "B: scale-up",
            "Pilot output",
            "Production output",
            "Unit check 1 (1)",
            "Unit check 2 (1)",
            "End-to-end check (0)",
            "accountability only",
            "-1",
        ],
        [
            "C: composed test",
            "Subsystem outputs",
            "System outcome",
            "Unit check 1 (1)",
            "Unit check 2 (1)",
            "End-to-end check (0)",
            "no declared owner",
            "-1",
        ],
    ]
    col_widths = [0.16, 0.13, 0.13, 0.12, 0.12, 0.14, 0.15, 0.05]

    colors = [["#ffcccc"] * len(headers) for _ in matrix_data]
    tbl = ax.table(
        cellText=matrix_data,
        colLabels=headers,
        colWidths=col_widths,
        cellColours=colors,
        loc="center",
        cellLoc="center",
    )
    tbl.scale(1, 1.8)
    tbl.auto_set_font_size(False)
    tbl.set_fontsize(9)
    ax.axis("off")

    plt.tight_layout()
    png_path = os.path.join(export_dir, "figure_2_case_studies_defect_matrix.png")
    pdf_path = os.path.join(export_dir, "figure_2_case_studies_defect_matrix.pdf")
    plt.savefig(png_path, dpi=300)
    plt.savefig(pdf_path, metadata=PDF_METADATA)
    plt.close(fig)
    print(f"Saved Figure 2 to {png_path} and {pdf_path}")


if __name__ == "__main__":
    out_dir = ensure_export_dir()
    generate_figure_1(out_dir)
    generate_figure_2(out_dir)

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/code/organizational_gluing_core.py.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/code/organizational_gluing_core.py`
- sha256: `c093876210aad17815e3729f420229363b51ea1ec5c6d146e3a982915a128d62`
- words: 2966

```python
"""
Finite organizational evaluator model for Local Green, Global Red II.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from enum import Enum
from typing import Any, Callable, Dict, FrozenSet, List, Optional, Tuple


def _require_exact_bool(value: Any, field_name: str) -> bool:
    """Validate a Python Boolean value, rejecting int, float, str, None, etc."""
    if type(value) is not bool:
        raise TypeError(
            f"{field_name} must be an exact bool, got "
            f"{type(value).__name__} ({value!r})"
        )
    return value


def _exact_bool_to_bit(value: Any, source: str) -> int:
    """Validate a Python Boolean verdict and return its integer encoding."""
    if type(value) is not bool:
        raise ValueError(
            f"{source} must return an exact bool, got "
            f"{type(value).__name__} ({value!r})"
        )
    return int(value)


class DefectSign(Enum):
    """Trichotomy of evaluator gluing defect Δ_E."""
    LOCAL_GREEN_GLOBAL_RED = -1   # E_G = 0, ∏ E_i = 1 (failure of composition)
    EVALUATOR_AGREEMENT = 0       # E_G = ∏ E_i (evaluator agreement; does NOT imply closure)
    UNEARNED_SUCCESS = 1          # E_G = 1, ∏ E_i = 0 (global pass despite local failure)


class EvidenceCeiling(Enum):
    """Evidence labels retained by the trace-record adapter."""
    BoundaryChecked = "BoundaryChecked"
    EmpiricalOracleRequired = "EmpiricalOracleRequired"
    CertifiedTerminal = "CertifiedTerminal"


@dataclass(frozen=True)
class BoundaryCut:
    """Declared composition cut b with incoming and outgoing pole tokens."""
    name: str
    incoming_token: str
    outgoing_token: str
    description: str = ""

    def __post_init__(self):
        if not self.name.strip():
            raise ValueError("BoundaryCut must have a non-empty name.")
        if not self.incoming_token.strip() or not self.outgoing_token.strip():
            raise ValueError("BoundaryCut requires non-empty incoming and outgoing pole tokens.")


@dataclass(frozen=True)
class FunctionUnit:
    """Operational function or departmental unit F_i."""
    name: str
    department: str
    description: str = ""


@dataclass(frozen=True)
class LocalValidator:
    """Local validator E_i evaluating isolated departmental performance."""
    name: str
    function_unit: FunctionUnit
    evaluator_fn: Callable[[Any], bool]

    def evaluate(self, trace: Any) -> int:
        return _exact_bool_to_bit(
            self.evaluator_fn(trace), f"LocalValidator {self.name}"
        )


@dataclass(frozen=True)
class BoundaryOwner:
    """Declared boundary owner object O = (Authority, Accountability)."""
    name: str
    role: str
    has_authority: bool      # A: standing to install boundary tests and modify E_i
    has_accountability: bool # C: grading and incentives tied directly to E_G

    def __post_init__(self):
        _require_exact_bool(self.has_authority, "BoundaryOwner.has_authority")
        _require_exact_bool(self.has_accountability, "BoundaryOwner.has_accountability")

    @property
    def is_complete(self) -> bool:
        """Authority closure G_auth requires both authority (A) and accountability (C)."""
        return self.has_authority and self.has_accountability


@dataclass(frozen=True)
class EvaluatorGluingDefect:
    """
    Evaluator gluing defect:
    Δ_E(b) = E_G(b) - ∏_i E_i(b) ∈ {-1, 0, +1}.
    """
    delta_E: int
    global_evaluator_pass: int
    local_evaluator_passes: Tuple[int, ...]
    local_product: int

    def __post_init__(self):
        try:
            passes = tuple(self.local_evaluator_passes)
        except TypeError:
            raise TypeError("local_evaluator_passes must be an iterable of binary integers (0 or 1)")
        object.__setattr__(self, "local_evaluator_passes", passes)
        if type(self.delta_E) is not int or self.delta_E not in (-1, 0, 1):
            raise ValueError(f"EvaluatorGluingDefect delta_E must be in {{-1, 0, 1}}, got {self.delta_E}")
        if type(self.global_evaluator_pass) is not int or self.global_evaluator_pass not in (0, 1):
            raise ValueError("global_evaluator_pass must be a binary integer (0 or 1)")
        for p in self.local_evaluator_passes:
            if type(p) is not int or p not in (0, 1):
                raise ValueError("local_evaluator_passes must be binary integers (0 or 1)")
        if type(self.local_product) is not int or self.local_product not in (0, 1):
            raise ValueError("local_product must be a binary integer (0 or 1)")
        expected_prod = 1 if all(p == 1 for p in self.local_evaluator_passes) else 0
        if self.local_product != expected_prod:
            raise ValueError(f"local_product mismatch: expected {expected_prod}, got {self.local_product}")
        expected_delta = self.global_evaluator_pass - self.local_product
        if self.delta_E != expected_delta:
            raise ValueError(f"delta_E mismatch: expected {expected_delta}, got {self.delta_E}")

    @property
    def is_local_green_global_red(self) -> bool:
        return self.delta_E == -1

    @property
    def is_evaluator_agreement(self) -> bool:
        """Δ_E = 0: evaluator agreement (not organizational closure)."""
        return self.delta_E == 0

    @property
    def is_unearned_success(self) -> bool:
        return self.delta_E == 1

    @property
    def defect_sign(self) -> DefectSign:
        return DefectSign(self.delta_E)


class OrganizationalEvaluatorSystem:
    """
    Organizational evaluator system:
    S_b = ({F_i}, {E_i}, E_G, O)
    """

    def __init__(
        self,
        cut: BoundaryCut,
        functions: List[FunctionUnit],
        validators: List[LocalValidator],
        global_evaluator: Callable[[Any], bool],
        boundary_owner: Optional[BoundaryOwner] = None,
    ):
        if not validators:
            raise ValueError("OrganizationalEvaluatorSystem requires at least one local validator.")
        self.cut = cut
        self.functions = list(functions)
        self.validators = list(validators)
        self.global_evaluator = global_evaluator
        self.boundary_owner = boundary_owner

    def evaluate(self, trace: Any) -> EvaluatorGluingDefect:
        """Evaluates trace and computes Δ_E(b) = E_G(b) - ∏ E_i(b)."""
        local_passes = tuple(v.evaluate(trace) for v in self.validators)
        local_prod = 1 if all(p == 1 for p in local_passes) else 0

        eg_val = _exact_bool_to_bit(self.global_evaluator(trace), "Global evaluator")

        delta = eg_val - local_prod
        return EvaluatorGluingDefect(
            delta_E=delta,
            global_evaluator_pass=eg_val,
            local_evaluator_passes=local_passes,
            local_product=local_prod,
        )


@dataclass(frozen=True)
class OrganizationalClosureConditions:
    """
    The three declared organizational boundary governance prerequisites:
    G_rep (Representational Sufficiency)
    G_auth (Authority Closure)
    G_time (Temporal Coherence)

    Note: As established by Lemma 4.4, these conditions do NOT force evaluator
    factorization (E_G = ∏ E_i). Boundary closure requires both evaluator agreement
    and governance prerequisites.
    """
    g_rep: bool
    g_auth: bool
    g_time: bool

    def __post_init__(self):
        _require_exact_bool(self.g_rep, "OrganizationalClosureConditions.g_rep")
        _require_exact_bool(self.g_auth, "OrganizationalClosureConditions.g_auth")
        _require_exact_bool(self.g_time, "OrganizationalClosureConditions.g_time")

    @property
    def governance_prerequisites_satisfied(self) -> bool:
        """Conjunction of declared governance prerequisites: G_rep ∧ G_auth ∧ G_time."""
        return self.g_rep and self.g_auth and self.g_time

    def is_checked_closure_eligible(self, defect: EvaluatorGluingDefect) -> bool:
        """
        Checked closure eligibility requires BOTH evaluator agreement (Δ_E = 0)
        AND governance prerequisites (G_rep ∧ G_auth ∧ G_time).
        Per Lemma 4.4, governance alone does NOT force evaluator factorization.
        """
        return defect.delta_E == 0 and self.governance_prerequisites_satisfied

    def audit_boundary_governance(self, defect: EvaluatorGluingDefect) -> Dict[str, Any]:
        """
        Audits evaluator defect and governance prerequisites separately.
        Per Lemma 4.4, governance prerequisites do NOT force evaluator factorization.
        """
        evaluator_agrees = (defect.delta_E == 0)
        gov_ok = self.governance_prerequisites_satisfied
        return {
            "evaluator_agrees": evaluator_agrees,
            "delta_E": defect.delta_E,
            "governance_prerequisites_satisfied": gov_ok,
            "closure_eligible": evaluator_agrees and gov_ok,
            "failed_prerequisites": [
                k for k, v in [("G_rep", self.g_rep), ("G_auth", self.g_auth), ("G_time", self.g_time)]
                if not v
            ],
        }

    def contrapositive_audit(self, defect: EvaluatorGluingDefect) -> Dict[str, Any]:
        """
        Backward-compatible audit method returning boundary governance status.
        """
        return self.audit_boundary_governance(defect)


class DefinitionalNecessityGuard:
    """
    Enforces the Organizational Boundary Closure Lemma (§5):
    L^1_declared(b) = 0 ⟹ G_auth(b)

    This is a NECESSITY GUARD only. It asserts that G_auth is required
    when declared closure eligibility is claimed. It does NOT compute
    full closure eligibility (which additionally requires Δ_E = 0).
    """

    @staticmethod
    def assert_auth_required_for_declared_closure(
        conditions: OrganizationalClosureConditions,
        declared_L1_zero: bool,
    ) -> None:
        """
        If declared_L1_zero is True, G_auth must be present by definition.
        Raises PermissionError on violation. Does not return eligibility.
        """
        _require_exact_bool(declared_L1_zero, "declared_L1_zero")
        if declared_L1_zero and not conditions.g_auth:
            raise PermissionError(
                "Violation of Closure Lemma necessity: declared closure eligibility requires G_auth."
            )

    @staticmethod
    def assert_owner_alone_is_insufficient(
        g_auth: bool, g_rep: bool, g_time: bool
    ) -> bool:
        """
        An owner object alone (G_auth=True) does not suffice if G_rep or G_time fails.
        """
        _require_exact_bool(g_auth, "g_auth")
        _require_exact_bool(g_rep, "g_rep")
        _require_exact_bool(g_time, "g_time")
        if g_auth and (not g_rep or not g_time):
            # Owner present, but boundary remains unclosed
            return True
        return False


class NonAdditivityAuditor:
    """
    Mechanizes Lemma 4.2.1: Non-Additivity of Scalar Channel Defects.
    Direct scalar sums of channel defects can leave {-1, 0, 1}.
    Provides Shapley value coalitional attribution as a non-disjoint alternative.
    """

    @staticmethod
    def direct_scalar_sum(channel_defects: List[int]) -> int:
        """Computes direct scalar sum and detects range violations."""
        total = sum(channel_defects)
        return total

    @staticmethod
    def is_range_violation(total: int) -> bool:
        return total not in (-1, 0, 1)

    @staticmethod
    def compute_shapley_attribution(
        players: List[str],
        coalitional_value_fn: Callable[[FrozenSet[str]], float],
    ) -> Dict[str, float]:
        r"""
        Computes exact Shapley attribution over non-orthogonal conditions:
        φ_i = ∑_{S ⊆ N \ {i}} (|S|!(|N|-|S|-1)! / |N|!) [v(S ∪ {i}) - v(S)]

        Rejects duplicate player identifiers and non-finite coalition values.
        """
        if len(players) != len(set(players)):
            raise ValueError("players list must contain unique identifiers.")

        n = len(players)
        shapley_values: Dict[str, float] = {p: 0.0 for p in players}

        for i, player in enumerate(players):
            other_players = [p for p in players if p != player]
            phi_i = 0.0

            for r in range(len(other_players) + 1):
                for subset in itertools.combinations(other_players, r):
                    s_set = frozenset(subset)
                    with_player = s_set | {player}
                    v_with = coalitional_value_fn(with_player)
                    v_without = coalitional_value_fn(s_set)
                    marginal_contribution = v_with - v_without
                    if not math.isfinite(marginal_contribution):
                        raise ValueError("coalitional_value_fn returned non-finite value.")
                    weight = (math.factorial(len(s_set)) * math.factorial(n - len(s_set) - 1)) / math.factorial(n)
                    phi_i += weight * marginal_contribution

            shapley_values[player] = phi_i

        return shapley_values


class WeakSufficiencyAuditor:
    """
    Mechanizes Lemma 4.4: Weak Boundary Sufficiency Does Not Force Factorization.
    Exhibits the finite Boolean counterexample where representation recovers E_G,
    G_auth and G_time hold, yet E_G ≠ E_1 * E_2.
    """

    @staticmethod
    def evaluate_counterexample() -> Dict[str, Any]:
        e1 = 1
        e2 = 1
        eg = 0
        rep = (1, 1, 0)  # rep[2] = 0 = eg (weak sufficiency holds)
        g_auth = True
        g_time = True

        weak_sufficiency = (rep[2] == eg)
        local_product = e1 * e2
        evaluator_factorization = (eg == local_product)

        return {
            "weak_sufficiency_holds": weak_sufficiency,
            "g_auth": g_auth,
            "g_time": g_time,
            "evaluator_factorization_holds": evaluator_factorization,
            "delta_E": eg - local_product,  # -1
            "refutes_factorization_implication": weak_sufficiency and g_auth and g_time and (not evaluator_factorization),
        }


class DetectorAdequacyGuard:
    """
    Distinguish a negative witness from a zero-defect observation:
    - RED (Δ_E = -1) is sound as a detection of non-factorization under the declared assignment.
    - GREEN (Δ_E = 0) is unsound as a certificate without an adequacy certificate.
    """

    @staticmethod
    def is_aligned_validator_collapsing(
        validators: List[LocalValidator],
        sample_traces: List[Any],
        global_evaluator: Callable[[Any], bool],
    ) -> bool:
        """
        Evaluate the finite collapse proxy used by M7.

        The result is true exactly when the product of all supplied local
        validators equals E_G on every supplied sample trace. A single local
        validator copying E_G is therefore insufficient when a peer validator
        makes the product disagree with E_G.
        """
        if not validators:
            raise ValueError("validators must be non-empty to evaluate detector alignment.")
        if not sample_traces:
            raise ValueError("sample_traces must be non-empty to evaluate detector alignment.")
        matches: List[bool] = []
        for trace in sample_traces:
            local_passes = tuple(v.evaluate(trace) for v in validators)
            local_product = 1 if all(value == 1 for value in local_passes) else 0
            global_value = _exact_bool_to_bit(global_evaluator(trace), "Global evaluator")
            matches.append(local_product == global_value)
        return all(matches)

    @staticmethod
    def audit_verdict(
        defect: EvaluatorGluingDefect,
        has_detector_adequacy_cert: bool = False,
    ) -> Dict[str, Any]:
        """
        Report the finite evaluator defect without promoting it to certification.

        - RED (Δ_E = -1): Sound detection of non-factorization under declared assignment.
        - GREEN (Δ_E = 0):
            * If EG = 1, prod = 1: Observed passing agreement. Caller-declared adequacy
              is reported as a diagnostic observation, but cannot certify organizational
              closure without verified boundary owner and governance audit.
            * If EG = 0, prod = 0: Joint failure agreement (EG=0, prod=0). Agreement at failure
              is NOT organizational success.
        - UNEARNED_SUCCESS (Δ_E = +1): Diagnostic anomaly.

        Note: Certified closure is never emitted by this diagnostic helper (certified=False).
        """
        _require_exact_bool(has_detector_adequacy_cert, "has_detector_adequacy_cert")
        if defect.delta_E == -1:
            return {
                "verdict": "RED",
                "soundness": "SOUND_AS_DETECTION",
                "certified": False,
                "message": "Local green, global red detected at composition boundary.",
            }
        elif defect.delta_E == 0:
            if defect.global_evaluator_pass == 0:
                return {
                    "verdict": "AGREEMENT_AT_FAILURE",
                    "soundness": "OBSERVED_JOINT_FAILURE",
                    "certified": False,
                    "message": "Evaluator agreement at failing outcome (EG=0, prod=0); agreement does not denote organizational success.",
                }
            if not has_detector_adequacy_cert:
                return {
                    "verdict": "GREEN",
                    "soundness": "UNSOUND_AS_CERTIFICATE",
                    "certified": False,
                    "message": "Observed passing evaluator agreement, but detector adequacy has not been established; diagnostic only.",
                }
            return {
                "verdict": "GREEN",
                "soundness": "OBSERVED_AGREEMENT_ADEQUACY_DECLARED",
                "certified": False,
                "message": "Observed agreement at passing outcome with caller-declared adequacy certificate; diagnostic only.",
            }
        else:
            return {
                "verdict": "UNEARNED_SUCCESS",
                "soundness": "DIAGNOSTIC_ANOMALY",
                "certified": False,
                "message": "Global pass despite local failure (Δ_E = +1).",
            }


class CaseStudyFactory:
    """
    Legacy named Boolean examples.

    The names preserve the public API of earlier releases. The returned values
    are illustrative inputs, not empirical findings.
    """

    @staticmethod
    def create_pear_therapeutics() -> Tuple[OrganizationalEvaluatorSystem, OrganizationalClosureConditions, EvaluatorGluingDefect]:
        """Return one fixed local-pass/global-fail assignment."""
        cut = BoundaryCut("Pear_Handoff", "Prescriptions_Written", "Insurance_Reimbursement", "Digital therapeutics payer cut")
        f_reg = FunctionUnit("Regulatory", "Clinical/Regulatory", "FDA clearance")
        f_sales = FunctionUnit("CommercialSales", "Sales", "Prescriptions written")

        # Illustrative Boolean model assignment
        trace = {"fda_authorized": True, "rx_written": True, "enterprise_viability_threshold_met": False}

        v_fda = LocalValidator("FDA_Clearance", f_reg, lambda t: t["fda_authorized"])
        v_rx = LocalValidator("Prescriptions", f_sales, lambda t: t["rx_written"])
        global_eval = lambda t: t["enterprise_viability_threshold_met"]

        # Boundary owner missing / unaccountable to reimbursement (model assignment)
        owner = BoundaryOwner("BrandManager", "Product Lead", has_authority=True, has_accountability=False)

        system = OrganizationalEvaluatorSystem(cut, [f_reg, f_sales], [v_fda, v_rx], global_eval, owner)
        conditions = OrganizationalClosureConditions(g_rep=False, g_auth=False, g_time=True)
        defect = system.evaluate(trace)
        return system, conditions, defect

    @staticmethod
    def create_northvolt_ett() -> Tuple[OrganizationalEvaluatorSystem, OrganizationalClosureConditions, EvaluatorGluingDefect]:
        """Return a second fixed local-pass/global-fail assignment."""
        cut = BoundaryCut("Northvolt_Handoff", "FAT_Signoff", "Volume_Production", "Battery cell scaling cut")
        f_fat = FunctionUnit("Commissioning", "FAT", "Machine-level signoff")
        f_ass = FunctionUnit("Assembly", "Manufacturing", "Cell assembly")

        trace = {"fat_passed": True, "assembly_passed": True, "volume_delivery": False}

        v_fat = LocalValidator("FAT_Validator", f_fat, lambda t: t["fat_passed"])
        v_ass = LocalValidator("Assembly_Validator", f_ass, lambda t: t["assembly_passed"])
        global_eval = lambda t: t["volume_delivery"]

        owner = BoundaryOwner("PlantLead", "Plant Manager", has_authority=False, has_accountability=True)

        system = OrganizationalEvaluatorSystem(cut, [f_fat, f_ass], [v_fat, v_ass], global_eval, owner)
        conditions = OrganizationalClosureConditions(g_rep=False, g_auth=False, g_time=True)
        defect = system.evaluate(trace)
        return system, conditions, defect

    @staticmethod
    def create_boeing_mcas() -> Tuple[OrganizationalEvaluatorSystem, OrganizationalClosureConditions, EvaluatorGluingDefect]:
        """Return a third fixed local-pass/global-fail assignment."""
        cut = BoundaryCut("Boeing_MCAS_Handoff", "Software_Flight_Control", "Pilot_Reaction_Envelope", "Safety interface cut")
        f_sw = FunctionUnit("FlightControl", "Software", "MCAS algorithm")
        f_aero = FunctionUnit("Aerodynamics", "Flight Sciences", "Simulator envelope")

        trace = {"sw_unit_test": True, "aero_envelope": True, "continuous_flight_safety": False}

        v_sw = LocalValidator("MCAS_Test", f_sw, lambda t: t["sw_unit_test"])
        v_aero = LocalValidator("Aero_Test", f_aero, lambda t: t["aero_envelope"])
        global_eval = lambda t: t["continuous_flight_safety"]

        # Fragmented authority across software, sensor assumptions, and training (model assignment)
        owner = None

        system = OrganizationalEvaluatorSystem(cut, [f_sw, f_aero], [v_sw, v_aero], global_eval, owner)
        conditions = OrganizationalClosureConditions(g_rep=False, g_auth=False, g_time=False)
        defect = system.evaluate(trace)
        return system, conditions, defect


@dataclass(frozen=True)
class ObservedPerformanceTrace:
    """Boolean trace consumed by the composition-record adapter."""
    contract_id: str
    composed_id: str
    left_id: str
    right_id: str
    local_left_pass: bool   # E1
    local_right_pass: bool  # E2
    global_pass: bool       # EG

    def __post_init__(self):
        for field_name in ("local_left_pass", "local_right_pass", "global_pass"):
            val = getattr(self, field_name)
            if not isinstance(val, bool):
                raise TypeError(
                    f"ObservedPerformanceTrace {field_name} must be a bool, got {type(val).__name__} ({val!r})"
                )


@dataclass(frozen=True)
class CompositionRecord:
    """Target composition record schema with strict invariant validation."""
    composed_id: str
    left_id: str
    right_id: str
    local_left_pass: bool
    local_right_pass: bool
    global_pass: bool
    delta_E: int
    evidence_ceiling: EvidenceCeiling = EvidenceCeiling.BoundaryChecked

    def __post_init__(self):
        for field_name in ("local_left_pass", "local_right_pass", "global_pass"):
            val = getattr(self, field_name)
            if not isinstance(val, bool):
                raise TypeError(
                    f"CompositionRecord {field_name} must be a bool, got {type(val).__name__} ({val!r})"
                )

        if type(self.delta_E) is not int or self.delta_E not in (-1, 0, 1):
            raise ValueError(f"CompositionRecord delta_E must be in {{-1, 0, 1}}, got {self.delta_E}")

        expected_delta = (1 if self.global_pass else 0) - (
            (1 if self.local_left_pass else 0) * (1 if self.local_right_pass else 0)
        )
        if self.delta_E != expected_delta:
            raise ValueError(f"CompositionRecord delta_E mismatch: expected {expected_delta}, got {self.delta_E}")

        if self.evidence_ceiling != EvidenceCeiling.BoundaryChecked:
            raise PermissionError(
                f"Prospective composition record ceiling is restricted to BoundaryChecked, got {self.evidence_ceiling}"
            )

    @classmethod
    def from_trace(
        cls,
        trace: ObservedPerformanceTrace,
        claimed_ceiling: EvidenceCeiling = EvidenceCeiling.EmpiricalOracleRequired,
    ) -> "CompositionRecord":
        """Maps observed trace to composition record, capping ceiling at BoundaryChecked."""
        left_val = 1 if trace.local_left_pass else 0
        right_val = 1 if trace.local_right_pass else 0
        global_val = 1 if trace.global_pass else 0
        delta = global_val - (left_val * right_val)

        effective_ceiling = EvidenceCeiling.BoundaryChecked

        return cls(
            composed_id=trace.composed_id,
            left_id=trace.left_id,
            right_id=trace.right_id,
            local_left_pass=trace.local_left_pass,
            local_right_pass=trace.local_right_pass,
            global_pass=trace.global_pass,
            delta_E=delta,
            evidence_ceiling=effective_ceiling,
        )


@dataclass(frozen=True)
class BooleanBoundary:
    """Finite Boolean boundary record matching the Lean `BooleanBoundary` fields."""

    e1: bool
    e2: bool
    e_g: bool
    rep: Tuple[bool, bool, bool]
    g_auth: bool
    g_time: bool

    def __post_init__(self) -> None:
        _require_exact_bool(self.e1, "BooleanBoundary.e1")
        _require_exact_bool(self.e2, "BooleanBoundary.e2")
        _require_exact_bool(self.e_g, "BooleanBoundary.e_g")
        _require_exact_bool(self.g_auth, "BooleanBoundary.g_auth")
        _require_exact_bool(self.g_time, "BooleanBoundary.g_time")
        if type(self.rep) is not tuple or len(self.rep) != 3:
            raise ValueError("BooleanBoundary.rep must be a 3-tuple of bools")
        _require_exact_bool(self.rep[0], "BooleanBoundary.rep[0]")
        _require_exact_bool(self.rep[1], "BooleanBoundary.rep[1]")
        _require_exact_bool(self.rep[2], "BooleanBoundary.rep[2]")


def weak_boundary_sufficiency(boundary: BooleanBoundary) -> bool:
    """The third representation coordinate recovers the global verdict."""
    return boundary.rep[2] == boundary.e_g


def product_sufficiency(boundary: BooleanBoundary) -> bool:
    """The recovered global coordinate equals the local product."""
    return boundary.rep[2] == (boundary.e1 and boundary.e2)


def evaluator_factorization(boundary: BooleanBoundary) -> bool:
    """The global verdict equals the local product."""
    return boundary.e_g == (boundary.e1 and boundary.e2)


@dataclass(frozen=True)
class ComposedTrace:
    """One composed trace `c = (left, right)`."""

    left: Any
    right: Any


def joint_carrier(
    pi1: Callable[[Any], Any],
    pi2: Callable[[Any], Any],
    trace: ComposedTrace,
) -> Tuple[Any, Any]:
    """Joint carrier `J(c) = (pi1(left), pi2(right))`."""
    return (pi1(trace.left), pi2(trace.right))


def carrier_local_product(
    e1: Callable[[Any], bool],
    e2: Callable[[Any], bool],
    pi1: Callable[[Any], Any],
    pi2: Callable[[Any], Any],
    trace: ComposedTrace,
) -> bool:
    """Local product of carrier-local evaluators on one trace."""
    left_pass = _require_exact_bool(e1(pi1(trace.left)), "e1")
    right_pass = _require_exact_bool(e2(pi2(trace.right)), "e2")
    return left_pass and right_pass


def org_delta(global_pass: bool, local_product: bool) -> int:
    """`Δ_E = E_G - L` on exact Booleans, encoded as integers 0 and 1."""
    global_bit = int(_require_exact_bool(global_pass, "global_pass"))
    local_bit = int(_require_exact_bool(local_product, "local_product"))
    return global_bit - local_bit


class FiniteTheoremCensus:
    """Finite checks for the Boolean equivalence and the carrier-class obstruction."""

    @staticmethod
    def product_sufficiency_iff_factorization_census() -> Dict[str, int]:
        """Evaluate every 8-bit Boolean boundary.

        Under weak recovery, product sufficiency and evaluator factorization
        are counted separately and then compared by the caller. Assignments
        that fail weak recovery are counted only when the two predicates disagree.
        """
        recovered = 0
        matched = 0
        unconditional_disagreements = 0
        for bits in itertools.product((False, True), repeat=8):
            boundary = BooleanBoundary(
                bits[0],
                bits[1],
                bits[2],
                (bits[3], bits[4], bits[5]),
                bits[6],
                bits[7],
            )
            same = product_sufficiency(boundary) == evaluator_factorization(boundary)
            if weak_boundary_sufficiency(boundary):
                recovered += 1
                matched += int(same)
            else:
                unconditional_disagreements += int(not same)
        return {
            "recovered": recovered,
            "matched": matched,
            "unconditional_disagreements": unconditional_disagreements,
        }

    @staticmethod
    def quotient_factor_table(
        traces: List[ComposedTrace],
        pi1: Callable[[Any], Any],
        pi2: Callable[[Any], Any],
        global_evaluator: Callable[[ComposedTrace], bool],
    ) -> Dict[str, Any]:
        """Build a quotient factor when each joint-carrier class has one verdict.

        A class that carries two global verdicts is returned in `blocked_classes`
        and is omitted from `factor`.
        """
        if not traces:
            raise ValueError("traces must be nonempty")
        classes: Dict[Tuple[Any, Any], set] = {}
        order: List[Tuple[Any, Any]] = []
        for trace in traces:
            key = joint_carrier(pi1, pi2, trace)
            verdict = _require_exact_bool(global_evaluator(trace), "global evaluator")
            if key not in classes:
                classes[key] = set()
                order.append(key)
            classes[key].add(verdict)
        factor: Dict[Tuple[Any, Any], bool] = {}
        blocked: List[Tuple[Any, Any]] = []
        for key in order:
            verdicts = classes[key]
            if len(verdicts) == 1:
                factor[key] = next(iter(verdicts))
            else:
                blocked.append(key)
        return {
            "factors": not blocked,
            "factor": factor,
            "blocked_classes": tuple(blocked),
        }

    @staticmethod
    def negative_defect_witness(
        trace: ComposedTrace,
        other: ComposedTrace,
        pi1: Callable[[Any], Any],
        pi2: Callable[[Any], Any],
        e1: Callable[[Any], bool],
        e2: Callable[[Any], bool],
        global_evaluator: Callable[[ComposedTrace], bool],
    ) -> Dict[str, Any]:
        """Locate a defect of -1 when mixing meets a transported local-green class.

        Local evaluators receive only the carrier coordinates, so equal joint
        carriers transport the local product. The witness is the trace whose
        global verdict is false.
        """
        same_carrier = joint_carrier(pi1, pi2, trace) == joint_carrier(pi1, pi2, other)
        if not same_carrier:
            raise ValueError("traces are not in one joint-carrier class")
        local_trace = carrier_local_product(e1, e2, pi1, pi2, trace)
        if not local_trace:
            raise ValueError("the first trace is not locally green")
        global_trace = _require_exact_bool(global_evaluator(trace), "global evaluator")
        global_other = _require_exact_bool(global_evaluator(other), "global evaluator")
        if global_trace == global_other:
            raise ValueError("global verdicts do not differ")
        local_other = carrier_local_product(e1, e2, pi1, pi2, other)
        if local_trace != local_other:
            raise ValueError("local product failed to transport under carrier-local evaluators")
        delta_trace = org_delta(global_trace, local_trace)
        delta_other = org_delta(global_other, local_other)
        if not global_trace:
            witness_is_first = True
            witness_delta = delta_trace
        else:
            witness_is_first = False
            witness_delta = delta_other
        if witness_delta != -1:
            raise ValueError(f"witness defect must be -1, got {witness_delta}")
        return {
            "same_carrier": same_carrier,
            "locally_green": local_trace,
            "local_transported": True,
            "delta_trace": delta_trace,
            "delta_other": delta_other,
            "witness_is_first": witness_is_first,
            "witness_delta": witness_delta,
        }

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/code/tests/test_invasive_injections.py.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/code/tests/test_invasive_injections.py`
- sha256: `23f7f162efb7a56aa2bfda4d47326e14d63b7d88f7b526d08e16494bfb23bb56`
- words: 719

```python
"""
Break-and-recover mutation tests for LGGR II.

Probes fault injection, domain contract violations, collapsing detectors,
additive overflows, and unsupported evidence-level escalation.
"""

import pytest
from organizational_gluing_core import (
    BoundaryCut,
    BoundaryOwner,
    CompositionRecord,
    DefinitionalNecessityGuard,
    DetectorAdequacyGuard,
    EvaluatorGluingDefect,
    EvidenceCeiling,
    FunctionUnit,
    LocalValidator,
    NonAdditivityAuditor,
    ObservedPerformanceTrace,
    OrganizationalClosureConditions,
    OrganizationalEvaluatorSystem,
    WeakSufficiencyAuditor,
)


class TestInvasiveFaultInjections:
    """12 break-and-recover mutation tests."""

    def test_injection_1_non_binary_validator_verdict(self):
        BoundaryCut("Cut", "In", "Out")
        f1 = FunctionUnit("F1", "D1")
        # Mutate validator to return float 0.5
        v_bad = LocalValidator("VBad", f1, lambda t: 0.5)  # type: ignore
        with pytest.raises(ValueError, match="must return an exact bool"):
            v_bad.evaluate({})

        # Recovery: wrap with an explicit Boolean threshold
        v_recovered = LocalValidator("VFixed", f1, lambda t: v_bad.evaluator_fn(t) >= 1.0)
        assert v_recovered.evaluate({}) == 0

    def test_injection_2_non_binary_global_evaluator_verdict(self):
        cut = BoundaryCut("Cut", "In", "Out")
        f1 = FunctionUnit("F1", "D1")
        v1 = LocalValidator("V1", f1, lambda t: True)
        # Mutate global evaluator to return string
        sys_bad = OrganizationalEvaluatorSystem(cut, [f1], [v1], lambda t: "PASS")  # type: ignore
        with pytest.raises(ValueError, match="must return an exact bool"):
            sys_bad.evaluate({})

        # Recovery: exact Boolean verdict
        sys_recovered = OrganizationalEvaluatorSystem(cut, [f1], [v1], lambda t: bool(t.get("success")))
        assert sys_recovered.evaluate({"success": True}).delta_E == 0

    def test_injection_3_missing_boundary_owner_refuses_closure(self):
        cond_no_owner = OrganizationalClosureConditions(g_rep=True, g_auth=False, g_time=True)
        # Break: Attempt to declare boundary certified closed (L^1_declared = 0)
        with pytest.raises(PermissionError, match="requires G_auth"):
            DefinitionalNecessityGuard.assert_auth_required_for_declared_closure(cond_no_owner, declared_L1_zero=True)

        # Recovery: Appoint accountable boundary owner
        owner = BoundaryOwner("Alice", "Chief Risk Officer", has_authority=True, has_accountability=True)
        cond_recovered = OrganizationalClosureConditions(g_rep=True, g_auth=owner.is_complete, g_time=True)
        DefinitionalNecessityGuard.assert_auth_required_for_declared_closure(cond_recovered, declared_L1_zero=True)

    def test_injection_4_authority_without_accountability_refuses_closure(self):
        owner_no_acc = BoundaryOwner("Bob", "TechLead", has_authority=True, has_accountability=False)
        assert owner_no_acc.is_complete is False
        cond = OrganizationalClosureConditions(g_rep=True, g_auth=owner_no_acc.is_complete, g_time=True)
        with pytest.raises(PermissionError, match="requires G_auth"):
            DefinitionalNecessityGuard.assert_auth_required_for_declared_closure(cond, declared_L1_zero=True)

        # Recovery: Bind accountability to global business outcome
        owner_acc = BoundaryOwner("Bob", "TechLead", has_authority=True, has_accountability=True)
        cond_rec = OrganizationalClosureConditions(g_rep=True, g_auth=owner_acc.is_complete, g_time=True)
        DefinitionalNecessityGuard.assert_auth_required_for_declared_closure(cond_rec, declared_L1_zero=True)

    def test_injection_5_accountability_without_authority_refuses_closure(self):
        owner_no_auth = BoundaryOwner("Charlie", "ProductManager", has_authority=False, has_accountability=True)
        assert owner_no_auth.is_complete is False
        cond = OrganizationalClosureConditions(g_rep=True, g_auth=owner_no_auth.is_complete, g_time=True)
        with pytest.raises(PermissionError, match="requires G_auth"):
            DefinitionalNecessityGuard.assert_auth_required_for_declared_closure(cond, declared_L1_zero=True)

        # Recovery: Grant authority to install boundary tests
        owner_auth = BoundaryOwner("Charlie", "ProductManager", has_authority=True, has_accountability=True)
        cond_rec = OrganizationalClosureConditions(g_rep=True, g_auth=owner_auth.is_complete, g_time=True)
        DefinitionalNecessityGuard.assert_auth_required_for_declared_closure(cond_rec, declared_L1_zero=True)

    def test_injection_6_corrupted_cut_tokens(self):
        with pytest.raises(ValueError, match="non-empty incoming and outgoing"):
            BoundaryCut("Cut", "", "Out")
        with pytest.raises(ValueError, match="non-empty name"):
            BoundaryCut("   ", "In", "Out")

        # Recovery: Well-formed cut
        cut = BoundaryCut("Cut", "In_Token", "Out_Token")
        assert cut.name == "Cut"

    def test_injection_7_collapsing_detector_caught(self):
        BoundaryCut("Cut", "In", "Out")
        f1 = FunctionUnit("F1", "D1")
        # Collapsing validator that is identical to EG
        v_collapse = LocalValidator("VCollapse", f1, lambda t: t["outcome"])
        global_eval = lambda t: t["outcome"]
        traces = [{"outcome": False}, {"outcome": True}, {"outcome": True}]

        is_collapsing = DetectorAdequacyGuard.is_aligned_validator_collapsing([v_collapse], traces, global_eval)
        assert is_collapsing is True

        # A copied E_G validator alone collapses, but a failing peer prevents
        # collapse when the complete product disagrees with a passing E_G.
        v_peer = LocalValidator("VPeer", f1, lambda t: t["peer"])
        traces_with_failure = [
            {"outcome": False, "peer": False},
            {"outcome": True, "peer": False},
        ]
        assert DetectorAdequacyGuard.is_aligned_validator_collapsing(
            [v_collapse, v_peer], traces_with_failure, global_eval
        ) is False

        # Recovery: independent local evidence with no product/global collapse.
        v_independent = LocalValidator("VIndep", f1, lambda t: t["internal_check"])
        traces_indep = [
            {"outcome": False, "internal_check": True},
            {"outcome": True, "internal_check": False},
        ]
        assert DetectorAdequacyGuard.is_aligned_validator_collapsing(
            [v_independent], traces_indep, global_eval
        ) is False

    def test_injection_8_degenerate_green_refused_without_certificate(self):
        defect_green = EvaluatorGluingDefect(0, 1, (1, 1), 1)
        audit_res = DetectorAdequacyGuard.audit_verdict(defect_green, has_detector_adequacy_cert=False)
        assert audit_res["soundness"] == "UNSOUND_AS_CERTIFICATE"
        assert audit_res["certified"] is False

        # Recovery: Caller-declared adequacy certificate is reported as diagnostic observation,
        # never minting certified closure without verified owner and governance audit.
        audit_res_cert = DetectorAdequacyGuard.audit_verdict(defect_green, has_detector_adequacy_cert=True)
        assert audit_res_cert["soundness"] == "OBSERVED_AGREEMENT_ADEQUACY_DECLARED"
        assert audit_res_cert["certified"] is False

    def test_injection_9_additive_defect_sum_overflow(self):
        # Three failed channels summing to -3
        raw_sum = NonAdditivityAuditor.direct_scalar_sum([-1, -1, -1])
        assert NonAdditivityAuditor.is_range_violation(raw_sum) is True

        # Recovery: Replace direct scalar addition with non-disjoint Shapley attribution
        players = ["rep", "auth", "time"]
        v_fn = lambda c: 1.0 if set(players).issubset(c) else 0.0
        phi = NonAdditivityAuditor.compute_shapley_attribution(players, v_fn)
        # Each channel receives 1/3, summing to 1.0 within bounded scope
        assert all(0.0 <= val <= 1.0 for val in phi.values())
        assert pytest.approx(sum(phi.values()), 0.001) == 1.0

    def test_injection_10_weak_sufficiency_spoof_refuted(self):
        res = WeakSufficiencyAuditor.evaluate_counterexample()
        # Even though representation completely determines EG (weak sufficiency),
        # evaluator factorization fails: EG != E1 * E2
        assert res["refutes_factorization_implication"] is True

    def test_injection_11_temporal_mismatch_blocks_closure(self):
        cond_clock_desync = OrganizationalClosureConditions(g_rep=True, g_auth=True, g_time=False)
        assert cond_clock_desync.governance_prerequisites_satisfied is False
        assert DefinitionalNecessityGuard.assert_owner_alone_is_insufficient(
            cond_clock_desync.g_auth, cond_clock_desync.g_rep, cond_clock_desync.g_time
        ) is True

        # Recovery: Synchronize temporal gauges
        cond_sync = OrganizationalClosureConditions(g_rep=True, g_auth=True, g_time=True)
        assert cond_sync.governance_prerequisites_satisfied is True

    def test_injection_12_evidence_ceiling_escalation_capped(self):
        trace = ObservedPerformanceTrace("C-1", "COMP-1", "L", "R", True, True, False)
        # Attempt to create record with CertifiedTerminal authority via from_trace
        rec = CompositionRecord.from_trace(trace, claimed_ceiling=EvidenceCeiling.CertifiedTerminal)
        # Asserts prospective ceiling is strictly capped at BoundaryChecked
        assert rec.evidence_ceiling == EvidenceCeiling.BoundaryChecked
        assert rec.evidence_ceiling != EvidenceCeiling.CertifiedTerminal

        # Direct construction or replace attempting CertifiedTerminal raises PermissionError
        with pytest.raises(PermissionError):
            CompositionRecord("COMP-1", "L", "R", True, True, False, -1, EvidenceCeiling.CertifiedTerminal)
        from dataclasses import replace
        with pytest.raises(PermissionError):
            replace(rec, evidence_ceiling=EvidenceCeiling.CertifiedTerminal)

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/code/tests/test_notebook.py.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/code/tests/test_notebook.py`
- sha256: `77325cffeccc12441155e66742c4160218db853c891c900c91d836a214a1b380`
- words: 134

```python
"""Execute the public notebook in a fresh kernel."""

import asyncio
import sys
from pathlib import Path

import nbformat
import pytest
from nbclient import NotebookClient

ROOT = Path(__file__).resolve().parents[2]
NOTEBOOK = ROOT / "jupyter_notebooks" / "lggr_ii_organizational_gluing.ipynb"


def test_notebook_executes_headlessly(monkeypatch):
    if sys.platform == "win32" and hasattr(asyncio, "WindowsSelectorEventLoopPolicy"):
        asyncio.set_event_loop_policy(asyncio.WindowsSelectorEventLoopPolicy())
    monkeypatch.setenv("MPLBACKEND", "Agg")
    with NOTEBOOK.open(encoding="utf-8") as stream:
        notebook = nbformat.read(stream, as_version=4)
    nbformat.validate(notebook)

    source_code_cells = [cell for cell in notebook.cells if cell.cell_type == "code"]
    assert source_code_cells
    assert all(cell.execution_count is not None for cell in source_code_cells)
    assert all(cell.outputs for cell in source_code_cells)

    executed = NotebookClient(
        notebook,
        timeout=300,
        kernel_name="python3",
        resources={"metadata": {"path": str(ROOT)}},
    ).execute()
    executed_code_cells = [cell for cell in executed.cells if cell.cell_type == "code"]
    assert executed_code_cells
    assert all(cell.execution_count is not None for cell in executed_code_cells)


@pytest.mark.parametrize("failure", [RuntimeError("kernel failed"), AssertionError("cell failed")])
def test_notebook_execution_failure_propagates(monkeypatch, failure):
    def fail_execution(self):
        raise failure

    monkeypatch.setattr(NotebookClient, "execute", fail_execution)
    with pytest.raises(type(failure), match=str(failure)):
        test_notebook_executes_headlessly(monkeypatch)


```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/code/tests/test_organizational_gluing_core.py.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/code/tests/test_organizational_gluing_core.py`
- sha256: `c3677ffc9f4e9be655cc02e543092703186554134a56a5da9701aa597a0cfe26`
- words: 2900

```python
"""
Unit tests for the organizational evaluator gluing core.

Targeting full statement and branch coverage of organizational_gluing_core.py.
"""

from dataclasses import replace
import pytest
from organizational_gluing_core import (
    BooleanBoundary,
    BoundaryCut,
    BoundaryOwner,
    CaseStudyFactory,
    CompositionRecord,
    ComposedTrace,
    DefectSign,
    DefinitionalNecessityGuard,
    DetectorAdequacyGuard,
    EvaluatorGluingDefect,
    EvidenceCeiling,
    FiniteTheoremCensus,
    FunctionUnit,
    LocalValidator,
    NonAdditivityAuditor,
    ObservedPerformanceTrace,
    OrganizationalClosureConditions,
    OrganizationalEvaluatorSystem,
    WeakSufficiencyAuditor,
    carrier_local_product,
    evaluator_factorization,
    joint_carrier,
    org_delta,
    product_sufficiency,
    weak_boundary_sufficiency,
)


class TestBoundaryCutAndUnits:
    def test_valid_boundary_cut(self):
        cut = BoundaryCut("Cut1", "IncomingPole", "OutgoingPole", "A test cut")
        assert cut.name == "Cut1"
        assert cut.incoming_token == "IncomingPole"
        assert cut.outgoing_token == "OutgoingPole"
        assert cut.description == "A test cut"

    def test_invalid_boundary_cut_empty_name(self):
        with pytest.raises(ValueError, match="non-empty name"):
            BoundaryCut("", "In", "Out")

    def test_invalid_boundary_cut_empty_tokens(self):
        with pytest.raises(ValueError, match="non-empty incoming and outgoing"):
            BoundaryCut("Cut", "", "Out")
        with pytest.raises(ValueError, match="non-empty incoming and outgoing"):
            BoundaryCut("Cut", "In", "   ")

    def test_function_unit(self):
        fn = FunctionUnit("Eng", "Engineering", "Builds things")
        assert fn.name == "Eng"
        assert fn.department == "Engineering"


class TestBoundaryOwner:
    def test_owner_completeness(self):
        # Both authority and accountability
        o1 = BoundaryOwner("Alice", "VP", has_authority=True, has_accountability=True)
        assert o1.is_complete is True

        # Authority without accountability
        o2 = BoundaryOwner("Bob", "Director", has_authority=True, has_accountability=False)
        assert o2.is_complete is False

        # Accountability without authority
        o3 = BoundaryOwner("Charlie", "PM", has_authority=False, has_accountability=True)
        assert o3.is_complete is False

        # Neither
        o4 = BoundaryOwner("Dave", "Intern", has_authority=False, has_accountability=False)
        assert o4.is_complete is False

    def test_owner_rejects_non_boolean_flags(self):
        for invalid in (0, 1, "True", "False", None, 1.0):
            with pytest.raises(TypeError, match="must be an exact bool"):
                BoundaryOwner("Alice", "VP", has_authority=invalid, has_accountability=True)  # type: ignore
            with pytest.raises(TypeError, match="must be an exact bool"):
                BoundaryOwner("Alice", "VP", has_authority=True, has_accountability=invalid)  # type: ignore


class TestEvaluatorGluingDefect:
    def test_defect_trichotomy_and_invariants(self):
        # Local green, global red: EG=0, local_prod=1 => delta = -1
        d_lggr = EvaluatorGluingDefect(
            delta_E=-1,
            global_evaluator_pass=0,
            local_evaluator_passes=(1, 1),
            local_product=1,
        )
        assert d_lggr.is_local_green_global_red is True
        assert d_lggr.is_evaluator_agreement is False
        assert d_lggr.is_unearned_success is False
        assert d_lggr.defect_sign == DefectSign.LOCAL_GREEN_GLOBAL_RED

        # Composing (all pass): EG=1, local_prod=1 => delta = 0
        d_comp = EvaluatorGluingDefect(
            delta_E=0,
            global_evaluator_pass=1,
            local_evaluator_passes=(1, 1),
            local_product=1,
        )
        assert d_comp.is_evaluator_agreement is True
        assert d_comp.defect_sign == DefectSign.EVALUATOR_AGREEMENT

        # Composing (all fail): EG=0, local_prod=0 => delta = 0
        d_fail = EvaluatorGluingDefect(
            delta_E=0,
            global_evaluator_pass=0,
            local_evaluator_passes=(0, 1),
            local_product=0,
        )
        assert d_fail.is_evaluator_agreement is True

        # Unearned success: EG=1, local_prod=0 => delta = 1
        d_unearned = EvaluatorGluingDefect(
            delta_E=1,
            global_evaluator_pass=1,
            local_evaluator_passes=(0, 1),
            local_product=0,
        )
        assert d_unearned.is_unearned_success is True
        assert d_unearned.defect_sign == DefectSign.UNEARNED_SUCCESS

    def test_invalid_defect_construction(self):
        with pytest.raises(ValueError, match="must be in"):
            EvaluatorGluingDefect(delta_E=-2, global_evaluator_pass=0, local_evaluator_passes=(1,), local_product=1)
        with pytest.raises(ValueError, match="global_evaluator_pass must be a binary integer"):
            EvaluatorGluingDefect(delta_E=0, global_evaluator_pass=2, local_evaluator_passes=(1,), local_product=1)
        with pytest.raises(ValueError, match="local_evaluator_passes must be binary"):
            EvaluatorGluingDefect(delta_E=0, global_evaluator_pass=1, local_evaluator_passes=(2,), local_product=1)
        with pytest.raises(ValueError, match="binary integer"):
            EvaluatorGluingDefect(delta_E=0, global_evaluator_pass=1.0, local_evaluator_passes=(1,), local_product=1)  # type: ignore[arg-type]
        with pytest.raises(ValueError, match="binary integers"):
            EvaluatorGluingDefect(delta_E=0, global_evaluator_pass=1, local_evaluator_passes=(1.0,), local_product=1)  # type: ignore[arg-type]
        with pytest.raises(ValueError, match="local_product must be a binary integer"):
            EvaluatorGluingDefect(delta_E=0, global_evaluator_pass=1, local_evaluator_passes=(1,), local_product=1.0)  # type: ignore[arg-type]
        with pytest.raises(ValueError, match="delta_E must be in"):
            EvaluatorGluingDefect(delta_E=False, global_evaluator_pass=1, local_evaluator_passes=(1,), local_product=1)  # type: ignore[arg-type]
        with pytest.raises(ValueError, match="local_product mismatch"):
            EvaluatorGluingDefect(delta_E=0, global_evaluator_pass=1, local_evaluator_passes=(1, 0), local_product=1)
        with pytest.raises(ValueError, match="delta_E mismatch"):
            EvaluatorGluingDefect(delta_E=0, global_evaluator_pass=0, local_evaluator_passes=(1, 1), local_product=1)

    def test_defect_local_evaluator_passes_materializes_immutable_tuple(self):
        mutable_passes = [1, 1]
        defect = EvaluatorGluingDefect(
            delta_E=-1, global_evaluator_pass=0, local_evaluator_passes=mutable_passes, local_product=1  # type: ignore[arg-type]
        )
        assert isinstance(defect.local_evaluator_passes, tuple)
        assert defect.local_evaluator_passes == (1, 1)
        mutable_passes[0] = 0
        mutable_passes.append(0)
        assert defect.local_evaluator_passes == (1, 1)

    def test_defect_local_evaluator_passes_iterator_consumed_once(self):
        # Generator yielding 0 and 1 has local_product 0.
        # If consumed twice without materialization, the second iteration sees an empty iterator
        # where all() vacuously returns True, wrongly accepting local_product=1.
        it_bad = (x for x in (0, 1))
        with pytest.raises(ValueError, match="local_product mismatch"):
            EvaluatorGluingDefect(
                delta_E=0, global_evaluator_pass=1, local_evaluator_passes=it_bad, local_product=1  # type: ignore[arg-type]
            )
        it_good = (x for x in (0, 1))
        defect = EvaluatorGluingDefect(
            delta_E=1, global_evaluator_pass=1, local_evaluator_passes=it_good, local_product=0  # type: ignore[arg-type]
        )
        assert defect.local_evaluator_passes == (0, 1)
        assert defect.local_product == 0
        assert defect.delta_E == 1


class TestOrganizationalEvaluatorSystem:
    def test_empty_validators_raises(self):
        cut = BoundaryCut("Cut", "In", "Out")
        with pytest.raises(ValueError, match="at least one local validator"):
            OrganizationalEvaluatorSystem(cut, [], [], lambda t: True)

    def test_system_evaluation_success(self):
        cut = BoundaryCut("Cut", "In", "Out")
        f1 = FunctionUnit("F1", "D1")
        f2 = FunctionUnit("F2", "D2")
        v1 = LocalValidator("V1", f1, lambda t: t["v1"])
        v2 = LocalValidator("V2", f2, lambda t: t["v2"])
        global_fn = lambda t: t["g"]
        owner = BoundaryOwner("Alice", "Lead", True, True)

        sys = OrganizationalEvaluatorSystem(cut, [f1, f2], [v1, v2], global_fn, owner)

        # Trace 1: LGGR
        defect = sys.evaluate({"v1": True, "v2": True, "g": False})
        assert defect.delta_E == -1
        assert defect.local_evaluator_passes == (1, 1)
        assert defect.global_evaluator_pass == 0
        assert type(defect.delta_E) is int
        assert type(defect.global_evaluator_pass) is int
        assert all(type(value) is int for value in defect.local_evaluator_passes)

        # Trace 2: Composing
        defect2 = sys.evaluate({"v1": True, "v2": True, "g": True})
        assert defect2.delta_E == 0

    def test_validator_non_binary_raises(self):
        BoundaryCut("Cut", "In", "Out")
        f1 = FunctionUnit("F1", "D1")
        for bad_value in (0, 1, 0.0, 1.0, "true", None):
            v1 = LocalValidator("V1", f1, lambda t, value=bad_value: value)  # type: ignore[arg-type]
            with pytest.raises(ValueError, match="must return an exact bool"):
                v1.evaluate({})

    def test_global_evaluator_non_binary_raises(self):
        cut = BoundaryCut("Cut", "In", "Out")
        f1 = FunctionUnit("F1", "D1")
        v1 = LocalValidator("V1", f1, lambda t: True)
        for bad_value in (0, 1, 0.0, 1.0, "PASS", None):
            sys = OrganizationalEvaluatorSystem(
                cut, [f1], [v1], lambda t, value=bad_value: value  # type: ignore[arg-type]
            )
            with pytest.raises(ValueError, match="must return an exact bool"):
                sys.evaluate({})


class TestOrganizationalClosureConditions:
    def test_conjunction_and_checked_closure_eligibility(self):
        c_all = OrganizationalClosureConditions(g_rep=True, g_auth=True, g_time=True)
        assert c_all.governance_prerequisites_satisfied is True

        # Checked closure eligibility requires BOTH governance AND evaluator agreement
        defect_agree = EvaluatorGluingDefect(0, 1, (1, 1), 1)
        defect_lggr = EvaluatorGluingDefect(-1, 0, (1, 1), 1)
        assert c_all.is_checked_closure_eligible(defect_agree) is True
        assert c_all.is_checked_closure_eligible(defect_lggr) is False  # P0: governance alone insufficient

        c_no_rep = OrganizationalClosureConditions(g_rep=False, g_auth=True, g_time=True)
        assert c_no_rep.governance_prerequisites_satisfied is False
        assert c_no_rep.is_checked_closure_eligible(defect_agree) is False

        c_no_auth = OrganizationalClosureConditions(g_rep=True, g_auth=False, g_time=True)
        assert c_no_auth.governance_prerequisites_satisfied is False

        c_no_time = OrganizationalClosureConditions(g_rep=True, g_auth=True, g_time=False)
        assert c_no_time.governance_prerequisites_satisfied is False

    def test_closure_conditions_reject_non_boolean_flags(self):
        for invalid in (0, 1, "True", "False", None, 1.0):
            with pytest.raises(TypeError, match="must be an exact bool"):
                OrganizationalClosureConditions(g_rep=invalid, g_auth=True, g_time=True)  # type: ignore
            with pytest.raises(TypeError, match="must be an exact bool"):
                OrganizationalClosureConditions(g_rep=True, g_auth=invalid, g_time=True)  # type: ignore
            with pytest.raises(TypeError, match="must be an exact bool"):
                OrganizationalClosureConditions(g_rep=True, g_auth=True, g_time=invalid)  # type: ignore

    def test_boundary_governance_audit(self):
        # Case 1: Defect is LGGR (-1), governance prerequisites partially fail
        cond = OrganizationalClosureConditions(g_rep=False, g_auth=True, g_time=True)
        defect_lggr = EvaluatorGluingDefect(-1, 0, (1, 1), 1)
        audit = cond.audit_boundary_governance(defect_lggr)
        assert audit["evaluator_agrees"] is False
        assert audit["closure_eligible"] is False
        assert audit["governance_prerequisites_satisfied"] is False
        assert "G_rep" in audit["failed_prerequisites"]

        # Case 2: Defect is Composing (0), governance prerequisites hold
        cond_ok = OrganizationalClosureConditions(g_rep=True, g_auth=True, g_time=True)
        defect_comp = EvaluatorGluingDefect(0, 1, (1, 1), 1)
        audit_comp = cond_ok.audit_boundary_governance(defect_comp)
        assert audit_comp["evaluator_agrees"] is True
        assert audit_comp["closure_eligible"] is True
        assert audit_comp["governance_prerequisites_satisfied"] is True
        assert len(audit_comp["failed_prerequisites"]) == 0

        # Case 3: Lemma 4.4 counterexample: all governance conditions True, but defect is -1
        audit_lemma = cond_ok.audit_boundary_governance(defect_lggr)
        assert audit_lemma["evaluator_agrees"] is False
        assert audit_lemma["governance_prerequisites_satisfied"] is True
        assert audit_lemma["closure_eligible"] is False

        # Verify contrapositive_audit alias behaves identically
        assert cond_ok.contrapositive_audit(defect_comp) == audit_comp


class TestDefinitionalNecessityGuard:
    def test_auth_necessity_enforcement(self):
        cond_ok = OrganizationalClosureConditions(True, True, True)
        # No raise when auth is present
        DefinitionalNecessityGuard.assert_auth_required_for_declared_closure(cond_ok, declared_L1_zero=True)

        cond_no_auth = OrganizationalClosureConditions(True, False, True)
        with pytest.raises(PermissionError, match="requires G_auth"):
            DefinitionalNecessityGuard.assert_auth_required_for_declared_closure(cond_no_auth, declared_L1_zero=True)

        # When L1 is not zero, no PermissionError is raised regardless of G_auth
        DefinitionalNecessityGuard.assert_auth_required_for_declared_closure(cond_no_auth, declared_L1_zero=False)

    def test_owner_alone_insufficient(self):
        assert DefinitionalNecessityGuard.assert_owner_alone_is_insufficient(g_auth=True, g_rep=False, g_time=True) is True
        assert DefinitionalNecessityGuard.assert_owner_alone_is_insufficient(g_auth=True, g_rep=True, g_time=False) is True
        assert DefinitionalNecessityGuard.assert_owner_alone_is_insufficient(g_auth=True, g_rep=True, g_time=True) is False
        assert DefinitionalNecessityGuard.assert_owner_alone_is_insufficient(g_auth=False, g_rep=True, g_time=True) is False

    def test_guard_rejects_non_boolean_inputs(self):
        cond = OrganizationalClosureConditions(True, True, True)
        for invalid in (0, 1, "True", "False", None, 1.0):
            with pytest.raises(TypeError, match="must be an exact bool"):
                DefinitionalNecessityGuard.assert_auth_required_for_declared_closure(cond, declared_L1_zero=invalid)  # type: ignore
            with pytest.raises(TypeError, match="must be an exact bool"):
                DefinitionalNecessityGuard.assert_owner_alone_is_insufficient(g_auth=invalid, g_rep=True, g_time=True)  # type: ignore
            with pytest.raises(TypeError, match="must be an exact bool"):
                DefinitionalNecessityGuard.assert_owner_alone_is_insufficient(g_auth=True, g_rep=invalid, g_time=True)  # type: ignore
            with pytest.raises(TypeError, match="must be an exact bool"):
                DefinitionalNecessityGuard.assert_owner_alone_is_insufficient(g_auth=True, g_rep=True, g_time=invalid)  # type: ignore


class TestNonAdditivityAuditor:
    def test_direct_scalar_sum_range_violation(self):
        # 3 channel defects each equal to -1
        total = NonAdditivityAuditor.direct_scalar_sum([-1, -1, -1])
        assert total == -3
        assert NonAdditivityAuditor.is_range_violation(total) is True

        # In-range sum
        total_ok = NonAdditivityAuditor.direct_scalar_sum([-1, 1, 0])
        assert total_ok == 0
        assert NonAdditivityAuditor.is_range_violation(total_ok) is False

    def test_shapley_attribution(self):
        players = ["rep", "auth", "time"]

        # Coalitional game where all 3 are required for closure (value = 1.0, otherwise 0.0)
        def v_conjunction(coalition):
            if set(players).issubset(coalition):
                return 1.0
            return 0.0

        phi = NonAdditivityAuditor.compute_shapley_attribution(players, v_conjunction)
        assert pytest.approx(phi["rep"], 0.001) == 1.0 / 3.0
        assert pytest.approx(phi["auth"], 0.001) == 1.0 / 3.0
        assert pytest.approx(phi["time"], 0.001) == 1.0 / 3.0
        assert pytest.approx(sum(phi.values()), 0.001) == 1.0

    def test_shapley_duplicate_players_raises(self):
        with pytest.raises(ValueError, match="unique identifiers"):
            NonAdditivityAuditor.compute_shapley_attribution(["rep", "rep"], lambda s: 1.0)

    def test_shapley_non_finite_value_raises(self):
        with pytest.raises(ValueError, match="non-finite value"):
            NonAdditivityAuditor.compute_shapley_attribution(["rep"], lambda s: float("inf"))


class TestWeakSufficiencyAuditor:
    def test_weak_sufficiency_counterexample(self):
        res = WeakSufficiencyAuditor.evaluate_counterexample()
        assert res["weak_sufficiency_holds"] is True
        assert res["g_auth"] is True
        assert res["g_time"] is True
        assert res["evaluator_factorization_holds"] is False
        assert res["delta_E"] == -1
        assert res["refutes_factorization_implication"] is True


class TestDetectorAdequacyGuard:
    def test_aligned_collapsing_detector(self):
        BoundaryCut("Cut", "In", "Out")
        f1 = FunctionUnit("F1", "D1")
        # Validator proxies global outcome exactly
        v_proxy = LocalValidator("Proxy", f1, lambda t: t["g"])
        global_fn = lambda t: t["g"]
        traces = [{"g": False}, {"g": True}, {"g": False}]

        is_collapsing = DetectorAdequacyGuard.is_aligned_validator_collapsing([v_proxy], traces, global_fn)
        assert is_collapsing is True

    def test_copied_global_validator_with_failing_peer_is_not_collapsing(self):
        unit = FunctionUnit("F", "D")
        copied_global = LocalValidator("copied global", unit, lambda t: t["g"])
        peer = LocalValidator("peer", unit, lambda t: t["peer"])
        global_fn = lambda t: t["g"]

        # The copied validator agrees pointwise, but at the second trace the
        # peer fails while E_G passes. Hence the complete local product is 0
        # and E_G is 1: M7's premise is false and the detector is not collapsed.
        traces = [
            {"g": False, "peer": False},
            {"g": True, "peer": False},
        ]
        assert DetectorAdequacyGuard.is_aligned_validator_collapsing(
            [copied_global, peer], traces, global_fn
        ) is False

        repaired = [
            {"g": False, "peer": True},
            {"g": True, "peer": True},
        ]
        assert DetectorAdequacyGuard.is_aligned_validator_collapsing(
            [copied_global, peer], repaired, global_fn
        ) is True

    def test_aligned_detector_empty_traces_raises(self):
        BoundaryCut("Cut", "In", "Out")
        f1 = FunctionUnit("F1", "D1")
        v = LocalValidator("V", f1, lambda t: True)
        with pytest.raises(ValueError, match="sample_traces must be non-empty"):
            DetectorAdequacyGuard.is_aligned_validator_collapsing([v], [], lambda t: True)
        with pytest.raises(ValueError, match="validators must be non-empty"):
            DetectorAdequacyGuard.is_aligned_validator_collapsing([], [{}], lambda t: True)

    def test_audit_verdict_asymmetry_and_diagnostics(self):
        # 1. RED verdict: Sound as detection of non-factorization
        d_red = EvaluatorGluingDefect(-1, 0, (1, 1), 1)
        r_red = DetectorAdequacyGuard.audit_verdict(d_red, has_detector_adequacy_cert=False)
        assert r_red["verdict"] == "RED"
        assert r_red["soundness"] == "SOUND_AS_DETECTION"
        assert r_red["certified"] is False

        # 2. GREEN without adequacy cert: Unsound as certificate
        d_green = EvaluatorGluingDefect(0, 1, (1, 1), 1)
        r_green_nocert = DetectorAdequacyGuard.audit_verdict(d_green, has_detector_adequacy_cert=False)
        assert r_green_nocert["verdict"] == "GREEN"
        assert r_green_nocert["soundness"] == "UNSOUND_AS_CERTIFICATE"
        assert r_green_nocert["certified"] is False
        assert r_green_nocert["message"] == "Observed passing evaluator agreement, but detector adequacy has not been established; diagnostic only."

    def test_audit_verdict_rejects_non_boolean_cert(self):
        d_green = EvaluatorGluingDefect(0, 1, (1, 1), 1)
        for invalid in (0, 1, "True", "False", None, 1.0):
            with pytest.raises(TypeError, match="must be an exact bool"):
                DetectorAdequacyGuard.audit_verdict(d_green, has_detector_adequacy_cert=invalid)  # type: ignore

        # 3. GREEN with adequacy cert: Diagnostic only, NOT certified closure
        r_green_cert = DetectorAdequacyGuard.audit_verdict(d_green, has_detector_adequacy_cert=True)
        assert r_green_cert["verdict"] == "GREEN"
        assert r_green_cert["soundness"] == "OBSERVED_AGREEMENT_ADEQUACY_DECLARED"
        assert r_green_cert["certified"] is False

        # 4. Joint failure agreement (EG=0, prod=0): Agreement at failure is not success
        d_joint_fail = EvaluatorGluingDefect(0, 0, (0, 0), 0)
        r_joint = DetectorAdequacyGuard.audit_verdict(d_joint_fail, has_detector_adequacy_cert=True)
        assert r_joint["verdict"] == "AGREEMENT_AT_FAILURE"
        assert r_joint["soundness"] == "OBSERVED_JOINT_FAILURE"
        assert r_joint["certified"] is False

        # 5. Unearned success (EG=1, prod=0)
        d_unearned = EvaluatorGluingDefect(1, 1, (0, 0), 0)
        r_unearned = DetectorAdequacyGuard.audit_verdict(d_unearned)
        assert r_unearned["verdict"] == "UNEARNED_SUCCESS"
        assert r_unearned["soundness"] == "DIAGNOSTIC_ANOMALY"
        assert r_unearned["certified"] is False


class TestCaseStudyWitnesses:
    def test_pear_therapeutics(self):
        sys, cond, defect = CaseStudyFactory.create_pear_therapeutics()
        assert defect.delta_E == -1
        assert defect.is_local_green_global_red is True
        assert cond.g_auth is False
        assert sys.boundary_owner.has_authority is True
        assert sys.boundary_owner.has_accountability is False
        assert sys.boundary_owner.is_complete is False

    def test_northvolt_ett(self):
        sys, cond, defect = CaseStudyFactory.create_northvolt_ett()
        assert defect.delta_E == -1
        assert defect.is_local_green_global_red is True
        assert cond.g_auth is False
        assert sys.boundary_owner.has_authority is False
        assert sys.boundary_owner.has_accountability is True
        assert sys.boundary_owner.is_complete is False

    def test_boeing_mcas(self):
        sys, cond, defect = CaseStudyFactory.create_boeing_mcas()
        assert defect.delta_E == -1
        assert defect.is_local_green_global_red is True
        assert cond.g_auth is False
        assert cond.g_time is False
        assert sys.boundary_owner is None


class TestObservedPerformanceTraceAndRecord:
    def test_schema_mapping_and_ceiling_capping(self):
        trace = ObservedPerformanceTrace(
            contract_id="CNT-001",
            composed_id="COMP-001",
            left_id="LEFT-01",
            right_id="RIGHT-01",
            local_left_pass=True,
            local_right_pass=True,
            global_pass=False,
        )

        rec = CompositionRecord.from_trace(trace, claimed_ceiling=EvidenceCeiling.EmpiricalOracleRequired)
        assert rec.composed_id == "COMP-001"
        assert rec.delta_E == -1
        assert rec.evidence_ceiling == EvidenceCeiling.BoundaryChecked

        # Even if a caller claims CertifiedTerminal, prospective findings are capped
        rec2 = CompositionRecord.from_trace(trace, claimed_ceiling=EvidenceCeiling.CertifiedTerminal)
        assert rec2.evidence_ceiling == EvidenceCeiling.BoundaryChecked

    def test_trace_rejects_non_boolean_verdicts(self):
        with pytest.raises(TypeError, match="must be a bool"):
            ObservedPerformanceTrace("CNT-01", "COMP-01", "L", "R", True, True, "False")  # type: ignore
        with pytest.raises(TypeError, match="must be a bool"):
            ObservedPerformanceTrace("CNT-01", "COMP-01", "L", "R", 1, True, True)  # type: ignore

    def test_composition_record_invariants_and_ceiling_guard(self):
        # Valid construction
        r = CompositionRecord("comp", "l", "r", True, True, False, -1, EvidenceCeiling.BoundaryChecked)
        assert r.delta_E == -1

        # Direct construction with delta_E outside {-1, 0, 1} raises ValueError
        with pytest.raises(ValueError, match="must be in"):
            CompositionRecord("comp", "l", "r", True, True, False, 999, EvidenceCeiling.BoundaryChecked)

        # Direct construction with delta_E mismatch raises ValueError
        with pytest.raises(ValueError, match="delta_E mismatch"):
            CompositionRecord("comp", "l", "r", True, True, False, 0, EvidenceCeiling.BoundaryChecked)

        # Direct construction with non-boolean raises TypeError
        with pytest.raises(TypeError, match="must be a bool"):
            CompositionRecord("comp", "l", "r", "True", True, False, -1, EvidenceCeiling.BoundaryChecked)  # type: ignore

        # Direct construction with bool for delta_E (e.g. False == 0, True == 1) raises ValueError
        with pytest.raises(ValueError, match="must be in"):
            CompositionRecord("comp", "l", "r", True, True, False, False, EvidenceCeiling.BoundaryChecked)  # type: ignore
        with pytest.raises(ValueError, match="must be in"):
            CompositionRecord("comp", "l", "r", True, False, True, True, EvidenceCeiling.BoundaryChecked)  # type: ignore

        # Direct construction with elevated ceiling raises PermissionError
        with pytest.raises(PermissionError, match="restricted to BoundaryChecked"):
            CompositionRecord("comp", "l", "r", True, True, False, -1, EvidenceCeiling.CertifiedTerminal)

        # Elevation via dataclasses.replace raises PermissionError
        with pytest.raises(PermissionError, match="restricted to BoundaryChecked"):
            replace(r, evidence_ceiling=EvidenceCeiling.CertifiedTerminal)


class TestFiniteRegressionCases:
    """Verify the finite guards retained from earlier regression reports."""

    def test_regression_cases(self):
        # 1. The weak-sufficiency witness refutes factorization without false eligibility.
        d = EvaluatorGluingDefect(-1, 0, (1, 1), 1)
        c = OrganizationalClosureConditions(True, True, True)
        assert WeakSufficiencyAuditor.evaluate_counterexample()["refutes_factorization_implication"]
        audit = c.audit_boundary_governance(d)
        assert audit["governance_prerequisites_satisfied"] is True
        assert audit["evaluator_agrees"] is False
        assert audit["closure_eligible"] is False

        # 2. Bare boolean adequacy cert cannot produce certified closure
        green = EvaluatorGluingDefect(0, 1, (1, 1), 1)
        res_green = DetectorAdequacyGuard.audit_verdict(green, has_detector_adequacy_cert=True)
        assert res_green["certified"] is False
        assert res_green["soundness"] == "OBSERVED_AGREEMENT_ADEQUACY_DECLARED"

        # 3. Impossible record delta_E is rejected
        with pytest.raises(ValueError):
            CompositionRecord("comp", "left", "right", True, True, False, 999, EvidenceCeiling.BoundaryChecked)

        # 4. Textual boolean in trace is rejected with TypeError
        with pytest.raises(TypeError):
            ObservedPerformanceTrace("c", "comp", "left", "right", True, True, "False")  # type: ignore

        # 5. Elevated ceiling via replace is rejected
        r = CompositionRecord("comp", "left", "right", True, True, False, -1, EvidenceCeiling.BoundaryChecked)
        with pytest.raises(PermissionError):
            replace(r, evidence_ceiling=EvidenceCeiling.CertifiedTerminal)

        # 6. Duplicate player IDs in Shapley value are rejected
        with pytest.raises(ValueError, match="unique identifiers"):
            NonAdditivityAuditor.compute_shapley_attribution(["rep", "rep"], lambda s: float("rep" in s))


class TestFiniteTheoremCensus:
    """Finite checks for M4, M8, and M9. Each assertion calls the shipped census."""

    def test_product_sufficiency_iff_on_boolean_cube(self):
        census = FiniteTheoremCensus.product_sufficiency_iff_factorization_census()
        assert census["recovered"] == 128
        assert census["matched"] == 128
        assert census["unconditional_disagreements"] == 128

        recovered = BooleanBoundary(True, True, False, (True, True, False), True, True)
        assert weak_boundary_sufficiency(recovered) is True
        assert product_sufficiency(recovered) is False
        assert evaluator_factorization(recovered) is False

        dropped = BooleanBoundary(True, True, True, (True, True, False), True, True)
        assert weak_boundary_sufficiency(dropped) is False
        assert product_sufficiency(dropped) is False
        assert evaluator_factorization(dropped) is True

    def test_boolean_boundary_rejects_malformed_records(self):
        with pytest.raises(ValueError, match="3-tuple"):
            BooleanBoundary(True, True, True, [True, True, True], True, True)  # type: ignore[arg-type]
        with pytest.raises(ValueError, match="3-tuple"):
            BooleanBoundary(True, True, True, (True, True), True, True)  # type: ignore[arg-type]
        with pytest.raises(TypeError, match="e1"):
            BooleanBoundary(1, True, True, (True, True, True), True, True)  # type: ignore[arg-type]
        with pytest.raises(TypeError, match="rep\\[2\\]"):
            BooleanBoundary(True, True, True, (True, True, 1), True, True)  # type: ignore[arg-type]

    def test_mixed_carrier_class_has_no_quotient_factor(self):
        first = ComposedTrace(left=("p", "hidden-a"), right="q")
        second = ComposedTrace(left=("p", "hidden-b"), right="q")
        pi1 = lambda left: left[0]
        pi2 = lambda right: right
        assert joint_carrier(pi1, pi2, first) == joint_carrier(pi1, pi2, second)

        mixed = FiniteTheoremCensus.quotient_factor_table(
            [first, second],
            pi1,
            pi2,
            lambda trace: trace.left[1] == "hidden-a",
        )
        assert mixed["factors"] is False
        assert mixed["blocked_classes"] == (("p", "q"),)
        assert mixed["factor"] == {}

        constant = FiniteTheoremCensus.quotient_factor_table(
            [first, second],
            pi1,
            pi2,
            lambda trace: True,
        )
        assert constant["factors"] is True
        assert constant["factor"] == {("p", "q"): True}
        assert constant["blocked_classes"] == ()

    def test_quotient_factor_table_rejects_empty_and_nonbool(self):
        with pytest.raises(ValueError, match="nonempty"):
            FiniteTheoremCensus.quotient_factor_table(
                [],
                lambda left: left,
                lambda right: right,
                lambda trace: True,
            )
        with pytest.raises(TypeError, match="global evaluator"):
            FiniteTheoremCensus.quotient_factor_table(
                [ComposedTrace(left=0, right=0)],
                lambda left: left,
                lambda right: right,
                lambda trace: 1,  # type: ignore[return-value]
            )

    def test_local_green_mixing_selects_negative_defect(self):
        first = ComposedTrace(left=(0, 0), right=0)
        second = ComposedTrace(left=(0, 1), right=0)
        pi1 = lambda left: left[0]
        pi2 = lambda right: right
        e1 = lambda carrier: carrier == 0
        e2 = lambda carrier: carrier == 0

        global_false_on_first = FiniteTheoremCensus.negative_defect_witness(
            first,
            second,
            pi1,
            pi2,
            e1,
            e2,
            lambda trace: trace.left[1] == 1,
        )
        assert global_false_on_first["local_transported"] is True
        assert global_false_on_first["witness_is_first"] is True
        assert global_false_on_first["witness_delta"] == -1
        assert global_false_on_first["delta_trace"] == -1
        assert global_false_on_first["delta_other"] == 0

        global_false_on_second = FiniteTheoremCensus.negative_defect_witness(
            first,
            second,
            pi1,
            pi2,
            e1,
            e2,
            lambda trace: trace.left[1] == 0,
        )
        assert global_false_on_second["witness_is_first"] is False
        assert global_false_on_second["witness_delta"] == -1
        assert global_false_on_second["delta_trace"] == 0
        assert global_false_on_second["delta_other"] == -1

    def test_negative_defect_requires_carrier_local_green_mixing(self):
        first = ComposedTrace(left=(0, 0), right=0)
        second = ComposedTrace(left=(0, 1), right=0)
        other_carrier = ComposedTrace(left=(1, 0), right=0)
        pi1 = lambda left: left[0]
        pi2 = lambda right: right
        e1 = lambda carrier: carrier == 0
        e2 = lambda carrier: carrier == 0

        with pytest.raises(ValueError, match="joint-carrier"):
            FiniteTheoremCensus.negative_defect_witness(
                first, other_carrier, pi1, pi2, e1, e2, lambda trace: True,
            )
        with pytest.raises(ValueError, match="locally green"):
            FiniteTheoremCensus.negative_defect_witness(
                first,
                second,
                pi1,
                pi2,
                lambda carrier: False,
                e2,
                lambda trace: trace.left[1] == 0,
            )
        with pytest.raises(ValueError, match="locally green"):
            FiniteTheoremCensus.negative_defect_witness(
                first,
                second,
                pi1,
                pi2,
                e1,
                lambda carrier: False,
                lambda trace: trace.left[1] == 0,
            )
        with pytest.raises(ValueError, match="do not differ"):
            FiniteTheoremCensus.negative_defect_witness(
                first, second, pi1, pi2, e1, e2, lambda trace: True,
            )
        with pytest.raises(TypeError, match="global evaluator"):
            FiniteTheoremCensus.negative_defect_witness(
                first, second, pi1, pi2, e1, e2, lambda trace: 0,  # type: ignore[return-value]
            )
        with pytest.raises(TypeError, match="e1"):
            FiniteTheoremCensus.negative_defect_witness(
                first, second, pi1, pi2, lambda carrier: 1, e2, lambda trace: False,  # type: ignore[return-value]
            )

        assert org_delta(True, False) == 1
        assert org_delta(False, False) == 0
        assert carrier_local_product(
            lambda carrier: True,
            lambda carrier: False,
            pi1,
            pi2,
            first,
        ) is False

    def test_negative_defect_rejects_failed_transport(self):
        first = ComposedTrace(left=(0, 0), right=0)
        second = ComposedTrace(left=(0, 1), right=0)
        pi1 = lambda left: left[0]
        pi2 = lambda right: right
        call_count = [0]

        def stateful_e1(carrier):
            call_count[0] += 1
            return call_count[0] == 1  # True on first call, False on second call

        e2 = lambda carrier: True
        with pytest.raises(ValueError, match="failed to transport"):
            FiniteTheoremCensus.negative_defect_witness(
                first, second, pi1, pi2, stateful_e1, e2, lambda trace: trace.left[1] == 0
            )


def test_generate_figures(monkeypatch, tmp_path):
    import os
    import tempfile
    import generate_figures

    fake_module = tmp_path / "code" / "generate_figures.py"
    monkeypatch.setattr(generate_figures, "__file__", str(fake_module))
    default_dir = generate_figures.ensure_export_dir()
    assert default_dir == str(tmp_path / "code" / ".." / "public_export")
    assert os.path.isdir(default_dir)

    with tempfile.TemporaryDirectory() as tmp_dir:
        import matplotlib.pyplot as plt
        try:
            generate_figures.generate_figure_1(tmp_dir)
            generate_figures.generate_figure_2(tmp_dir)
        finally:
            plt.close("all")
        assert os.path.exists(os.path.join(tmp_dir, "figure_1_organizational_cut_architecture.png"))
        assert os.path.exists(os.path.join(tmp_dir, "figure_1_organizational_cut_architecture.pdf"))
        assert os.path.exists(os.path.join(tmp_dir, "figure_2_case_studies_defect_matrix.png"))
        assert os.path.exists(os.path.join(tmp_dir, "figure_2_case_studies_defect_matrix.pdf"))
        for pdf_name in (
            "figure_1_organizational_cut_architecture.pdf",
            "figure_2_case_studies_defect_matrix.pdf",
        ):
            with open(os.path.join(tmp_dir, pdf_name), "rb") as stream:
                pdf_bytes = stream.read()
            assert b"/CreationDate (D:20260915120000Z)" in pdf_bytes
            assert b"/ModDate (D:20260915120000Z)" in pdf_bytes

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/code/tests/test_release_contract.py.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/code/tests/test_release_contract.py`
- sha256: `074a0a093e9a9253bb66349a20ac0d36cf16785cba9c6e796965bb6bc292fb75`
- words: 709

```python
"""Regression gates for the public build and release metadata contract."""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path

import pytest
import verify_deposit


ROOT = Path(__file__).resolve().parents[2]
BUILD_SCRIPT = ROOT / "scripts" / "build_paper_artifacts.py"


def load_build_module():
    spec = importlib.util.spec_from_file_location("lggr2_build", BUILD_SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def load_module(path: Path, name: str):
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
    archive = load_module(
        ROOT / "scripts" / "build_deposit_zip.py",
        "lggr2_archive_paths",
    )
    with pytest.raises(SystemExit):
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
    archive = load_module(
        ROOT / "scripts" / "build_deposit_zip.py",
        "lggr2_archive_duplicates",
    )
    with pytest.raises(SystemExit):
        verify_deposit.parse_manifest(manifest, tmp_path)
    with pytest.raises(ValueError, match="more than once"):
        archive.parse_manifest(manifest, tmp_path)


def test_manifest_paths_reject_symlink_ancestors(tmp_path: Path) -> None:
    real = tmp_path / "real"
    real.mkdir()
    target = real / "x.txt"
    target.write_text("content", encoding="utf-8")
    alias = tmp_path / "alias"
    try:
        alias.symlink_to(real, target_is_directory=True)
    except (OSError, NotImplementedError):
        pytest.skip("Symlink creation not permitted in this environment")

    digest = "0" * 64
    manifest = tmp_path / "SHA256SUMS"
    manifest.write_text(f"{digest}  alias/x.txt\n", encoding="utf-8")
    archive = load_module(
        ROOT / "scripts" / "build_deposit_zip.py",
        "lggr2_archive_symlink_ancestors",
    )
    with pytest.raises(SystemExit):
        verify_deposit.parse_manifest(manifest, tmp_path)
    with pytest.raises(ValueError, match="unsafe path"):
        archive.parse_manifest(manifest, tmp_path)


def test_shared_preamble_and_pdflatex_contract():
    build = load_build_module()
    preamble = ROOT / "scripts" / "obstruction-preamble.tex"
    assert build.sha256_of(preamble) == build.CANONICAL_PREAMBLE_SHA256
    assert build.PDFLATEX_RUNS == 2
    pandoc = build.pandoc_command("pandoc", preamble)
    assert any(arg.startswith("--include-in-header=") for arg in pandoc)
    assert "--number-sections" not in pandoc
    latex = build.pdflatex_command("pdflatex", ROOT)
    assert latex[0] == "pdflatex"
    assert all("xelatex" not in arg.lower() and "lualatex" not in arg.lower() for arg in latex)


def test_current_build_contract_is_complete():
    assert verify_deposit.check_build_contract() == []
    assert (ROOT / "lean4" / "axiom_report.txt").is_file()


def test_zenodo_description_is_the_primary_block(tmp_path):
    docs = tmp_path / "docs"
    docs.mkdir()
    (docs / "descriptions.md").write_bytes(
        (ROOT / "docs" / "descriptions.md").read_bytes()
    )
    metadata = json.loads((ROOT / "zenodo_metadata.json").read_text(encoding="utf-8"))
    (tmp_path / "zenodo_metadata.json").write_text(
        json.dumps(metadata), encoding="utf-8"
    )
    assert verify_deposit.check_descriptions(tmp_path) == []
    metadata["description"] = "An independently written blurb."
    (tmp_path / "zenodo_metadata.json").write_text(
        json.dumps(metadata), encoding="utf-8"
    )
    assert verify_deposit.check_descriptions(tmp_path) == [
        "zenodo_metadata.json description does not equal the Primary description"
    ]


def test_sub_95_branch_coverage_fails_even_with_high_line_coverage():
    totals = {
        "num_statements": 100,
        "covered_lines": 99,
        "num_branches": 100,
        "covered_branches": 94,
    }
    assert verify_deposit.coverage_gate_problems(totals) == [
        "branch coverage 94.00% is below 95.00%"
    ]


def test_empty_coverage_totals_fail_as_zero_rate():
    totals = {
        "num_statements": 0,
        "covered_lines": 0,
        "num_branches": 0,
        "covered_branches": 0,
    }
    line_rate, branch_rate = verify_deposit.coverage_rates(totals)
    assert line_rate == 0.0
    assert branch_rate == 0.0
    problems = verify_deposit.coverage_gate_problems(totals)
    assert "coverage report contains zero statements" in problems
    assert "coverage report contains zero branches" in problems
    assert "line coverage 0.00% is below 95.00%" in problems
    assert "branch coverage 0.00% is below 95.00%" in problems


def test_manifest_paths_reject_directory_case_collisions(tmp_path: Path) -> None:
    digest = "0" * 64
    manifest = tmp_path / "SHA256SUMS"
    manifest.write_text(
        f"{digest}  docs/item.txt\n{digest}  DOCS/other.txt\n",
        encoding="utf-8",
    )
    archive = load_module(
        ROOT / "scripts" / "build_deposit_zip.py",
        "lggr2_archive_dir_collisions",
    )
    with pytest.raises(SystemExit):
        verify_deposit.parse_manifest(manifest, tmp_path)
    with pytest.raises(ValueError, match="directory component case collision"):
        archive.parse_manifest(manifest, tmp_path)


def test_manifest_paths_reject_file_dir_clashes(tmp_path: Path) -> None:
    digest = "0" * 64
    manifest = tmp_path / "SHA256SUMS"
    manifest.write_text(
        f"{digest}  item\n{digest}  item/child.txt\n",
        encoding="utf-8",
    )
    archive = load_module(
        ROOT / "scripts" / "build_deposit_zip.py",
        "lggr2_archive_file_dir_clash",
    )
    with pytest.raises(SystemExit):
        verify_deposit.parse_manifest(manifest, tmp_path)
    with pytest.raises(ValueError, match="collides with"):
        archive.parse_manifest(manifest, tmp_path)


def test_parse_axiom_reports_rejects_duplicate_declarations():
    census = (
        "'PaperAE005.orgDelta_range' does not depend on any axioms\n"
        "'PaperAE005.orgDelta_range' does not depend on any axioms\n"
    )
    reports, problems = verify_deposit._parse_axiom_reports(census)
    assert any("duplicate axiom report" in p for p in problems)


def test_axiom_report_has_no_platform_target_triples():
    report_text = (ROOT / "lean4" / "axiom_report.txt").read_text(encoding="utf-8")
    for triple in ("w64-windows-gnu", "unknown-linux-gnu", "apple-darwin"):
        assert triple not in report_text


def test_check_release_archive_passes_on_current_estate():
    entries = verify_deposit.parse_manifest()
    assert verify_deposit.check_release_archive(entries) == []


def test_check_release_archive_detects_upload_pdf_drift(tmp_path: Path):
    entries = {"lggr_ii_organizational_gluing.pdf": "0" * 64}
    canonical_pdf = tmp_path / f"{tmp_path.name}.pdf"
    upload_pdf = tmp_path / f"0_{tmp_path.name}.pdf"
    canonical_pdf.write_bytes(b"canonical")
    upload_pdf.write_bytes(b"different")
    archive_path = tmp_path / f"{tmp_path.name}_2026-10-15.zip"
    import zipfile
    with zipfile.ZipFile(archive_path, "w") as zf:
        zf.writestr(f"{tmp_path.name}/lggr_ii_organizational_gluing.pdf", b"canonical")
        zf.writestr(f"{tmp_path.name}/SHA256SUMS", b"sums")
    problems = verify_deposit.check_release_archive(entries, root_dir=tmp_path)
    assert any("differs from canonical PDF" in p for p in problems)


def test_check_release_archive_detects_obsolete_archive(tmp_path: Path):
    entries = {"lggr_ii_organizational_gluing.pdf": "0" * 64}
    canonical_pdf = tmp_path / f"{tmp_path.name}.pdf"
    canonical_pdf.write_bytes(b"canonical")
    obsolete_zip = tmp_path / f"1_{tmp_path.name}_2026-10-15.zip"
    obsolete_zip.write_bytes(b"fake")
    archive_path = tmp_path / f"{tmp_path.name}_2026-10-15.zip"
    import zipfile
    with zipfile.ZipFile(archive_path, "w") as zf:
        zf.writestr(f"{tmp_path.name}/lggr_ii_organizational_gluing.pdf", b"canonical")
        zf.writestr(f"{tmp_path.name}/SHA256SUMS", b"sums")
    problems = verify_deposit.check_release_archive(entries, root_dir=tmp_path)
    assert any("obsolete archive" in p for p in problems)



```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/01_certified_closure.lean.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/01_certified_closure.lean`
- sha256: `8e1734dc981aa612915380f975c26b6033f225075b701a04f13727fb95f6e1f4`
- words: 276

```lean
namespace PaperAE005

structure BoundaryClosureConditions where
  gRep : Bool
  gAuth : Bool
  gTime : Bool
  deriving DecidableEq, Repr

def certifiedClosurePossible (c : BoundaryClosureConditions) : Bool :=
  c.gRep && c.gAuth && c.gTime

theorem certified_closure_requires_auth (c : BoundaryClosureConditions)
    (h : certifiedClosurePossible c = true) : c.gAuth = true := by
  unfold certifiedClosurePossible at h
  revert h
  cases c.gRep <;> cases c.gAuth <;> cases c.gTime <;> decide

theorem boundary_owner_not_sufficient :
    ∃ c : BoundaryClosureConditions, c.gAuth = true ∧ certifiedClosurePossible c = false := by
  refine ⟨⟨false, true, true⟩, by decide, by decide⟩

theorem owner_not_sufficient_without_rep :
    ∃ c : BoundaryClosureConditions, c.gAuth = true ∧ c.gRep = false ∧ certifiedClosurePossible c = false := by
  refine ⟨⟨false, true, true⟩, by decide, by decide, by decide⟩

theorem owner_not_sufficient_without_time :
    ∃ c : BoundaryClosureConditions, c.gAuth = true ∧ c.gTime = false ∧ certifiedClosurePossible c = false := by
  refine ⟨⟨true, true, false⟩, by decide, by decide, by decide⟩

theorem conjunction_requires_all_three (c : BoundaryClosureConditions) :
    certifiedClosurePossible c = true ↔ (c.gRep = true ∧ c.gAuth = true ∧ c.gTime = true) := by
  unfold certifiedClosurePossible
  cases c.gRep <;> cases c.gAuth <;> cases c.gTime <;> decide

theorem any_missing_blocks_closure (c : BoundaryClosureConditions)
    (h : c.gRep = false ∨ c.gAuth = false ∨ c.gTime = false) :
    certifiedClosurePossible c = false := by
  unfold certifiedClosurePossible
  rcases h with h1 | h2 | h3
  · rw [h1]; rfl
  · rw [h2]; cases c.gRep <;> rfl
  · rw [h3]; cases c.gRep <;> cases c.gAuth <;> rfl
-- Governance-focused aliases; earlier names remain available for compatibility.
abbrev governancePrerequisitesSatisfied := certifiedClosurePossible

theorem governance_prerequisites_require_auth (c : BoundaryClosureConditions)
    (h : governancePrerequisitesSatisfied c = true) : c.gAuth = true :=
  certified_closure_requires_auth c h

end PaperAE005

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/02_boundary_sufficiency.lean.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/02_boundary_sufficiency.lean`
- sha256: `aa2e308719c668fd9a6dc75e042ac4e3f53ed36826479197655dce597e1e09ef`
- words: 182

```lean
/-!
# Core L023-02: Boundary Sufficiency Audit and Factorization Equivalence

Mechanizes Lemma 4.4: Weak boundary sufficiency (the boundary representation
recovering the global outcome E_G) plus authority closure and temporal coherence does
not force evaluator factorization E_G = E_1 * E_2.

Also mechanizes the equivalence between product-sufficiency and evaluator factorization.
-/

namespace PaperAE005

structure BooleanBoundary where
  e1 : Bool
  e2 : Bool
  eG : Bool
  rep : Bool × Bool × Bool
  gAuth : Bool
  gTime : Bool
  deriving DecidableEq, Repr

def weakBoundarySufficiency (b : BooleanBoundary) : Prop :=
  b.rep.2.2 = b.eG

def evaluatorFactorization (b : BooleanBoundary) : Prop :=
  b.eG = (b.e1 && b.e2)

theorem weak_boundary_sufficiency_does_not_force_factorization :
    ∃ b : BooleanBoundary,
      weakBoundarySufficiency b ∧
      b.gAuth = true ∧
      b.gTime = true ∧
      ¬ evaluatorFactorization b := by
  refine ⟨⟨true, true, false, (true, true, false), true, true⟩, ?_⟩
  dsimp [weakBoundarySufficiency, evaluatorFactorization]
  decide

def productSufficiency (b : BooleanBoundary) : Prop :=
  b.rep.2.2 = (b.e1 && b.e2)

theorem product_sufficiency_iff_evaluator_factorization (b : BooleanBoundary)
    (h_rec : weakBoundarySufficiency b) :
    productSufficiency b ↔ evaluatorFactorization b := by
  dsimp [weakBoundarySufficiency] at h_rec
  dsimp [productSufficiency, evaluatorFactorization]
  rw [h_rec]

end PaperAE005

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/03_non_additivity.lean.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/03_non_additivity.lean`
- sha256: `f16ca80f8cd378eb366e7eb92012d9a3fa68b38df7cd46dca794dee5737efcbc`
- words: 272

```lean
/-!
# Core L023-03: Non-Additivity Audit and Direct Summation Range Obstruction

Mechanizes Lemma 4.2.1: Three binary channel defects in {-1, 0, 1}
cannot form a direct scalar sum for the binary evaluator defect channel, because
(-1) + (-1) + (-1) = -3 leaves {-1, 0, 1}.

Also establishes orgDelta_range, organizational_lggr_instance (rfl on 0 - 1 = -1),
and the complete defect trichotomy.
-/

namespace PaperAE005

def BinaryDefect (x : Int) : Prop :=
  x = -1 ∨ x = 0 ∨ x = 1

theorem three_binary_defects_sum_can_leave_binary_range :
    ∃ d1 d2 d3 : Int, BinaryDefect d1 ∧ BinaryDefect d2 ∧ BinaryDefect d3 ∧ ¬ BinaryDefect (d1 + d2 + d3) := by
  refine ⟨-1, -1, -1, ?_, ?_, ?_, ?_⟩
  · left; rfl
  · left; rfl
  · left; rfl
  · intro h
    rcases h with h | h | h <;> revert h <;> decide

def orgDelta (eG : Bool) (eLocalProd : Bool) : Int :=
  (if eG then 1 else 0) - (if eLocalProd then 1 else 0)

theorem orgDelta_range (eG : Bool) (eLocalProd : Bool) :
    BinaryDefect (orgDelta eG eLocalProd) := by
  unfold orgDelta BinaryDefect
  cases eG <;> cases eLocalProd <;> decide

theorem organizational_lggr_instance :
    orgDelta false true = -1 := by
  rfl

theorem organizational_all_pass_instance :
    orgDelta true true = 0 := by
  rfl

theorem organizational_all_fail_instance :
    orgDelta false false = 0 := by
  rfl

theorem organizational_unearned_success_instance :
    orgDelta true false = 1 := by
  rfl

theorem orgDelta_is_negative_one_iff (eG : Bool) (eLocalProd : Bool) :
    orgDelta eG eLocalProd = -1 ↔ (eG = false ∧ eLocalProd = true) := by
  unfold orgDelta
  cases eG <;> cases eLocalProd <;> decide

end PaperAE005

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/04_carrier_boundary_obstruction.lean.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/04_carrier_boundary_obstruction.lean`
- sha256: `d4835f736995ec5a1abbda52d660e7fb870cf49dfb788b5923ab171eecaeb356`
- words: 728

```lean
import primitive_difference
import «03_non_additivity»

namespace PaperAE005

open OmegaCore

universe u v w z

structure ComposedTrace (α : Type u) (β : Type v) where
  left : α
  right : β

def jointCarrier {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q) (c : ComposedTrace α β) : P × Q :=
  (π1 c.left, π2 c.right)

def jointCarrierPD {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q) :
    PrimitiveDifference (ComposedTrace α β) Prop where
  δ := fun a b => jointCarrier π1 π2 a = jointCarrier π1 π2 b
  Zero := fun h => h
  zero_refl := fun _ => rfl
  zero_symm := fun _ _ h => h.symm
  zero_trans := fun _ _ _ hxy hyz => hxy.trans hyz

def orgDeltaComposed {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q)
    (e1 : P → Bool) (e2 : Q → Bool) (Eg : ComposedTrace α β → Bool)
    (c : ComposedTrace α β) : Int :=
  orgDelta (Eg c) (e1 (π1 c.left) && e2 (π2 c.right))

def LocallyGreen {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q) (e1 : P → Bool) (e2 : Q → Bool)
    (c : ComposedTrace α β) : Prop :=
  e1 (π1 c.left) = true ∧ e2 (π2 c.right) = true

theorem locally_green_transport {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q) (e1 : P → Bool) (e2 : Q → Bool)
    {c c' : ComposedTrace α β}
    (hclass : jointCarrier π1 π2 c = jointCarrier π1 π2 c')
    (hgreen : LocallyGreen π1 π2 e1 e2 c) :
    LocallyGreen π1 π2 e1 e2 c' := by
  obtain ⟨hg1, hg2⟩ := hgreen
  have h1 : π1 c.left = π1 c'.left := congrArg Prod.fst hclass
  have h2 : π2 c.right = π2 c'.right := congrArg Prod.snd hclass
  refine ⟨?_, ?_⟩
  · rw [← h1]; exact hg1
  · rw [← h2]; exact hg2

theorem boundary_carrier_mixing_forces_lggr
    {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q) (e1 : P → Bool) (e2 : Q → Bool)
    (Eg : ComposedTrace α β → Bool) {c c' : ComposedTrace α β}
    (hclass : jointCarrier π1 π2 c = jointCarrier π1 π2 c')
    (hgreen : LocallyGreen π1 π2 e1 e2 c)
    (hmix : Eg c ≠ Eg c') :
    ∃ d : ComposedTrace α β,
      (d = c ∨ d = c') ∧
      jointCarrier π1 π2 d = jointCarrier π1 π2 c ∧
      orgDeltaComposed π1 π2 e1 e2 Eg d = -1 := by
  obtain ⟨hg1, hg2⟩ := hgreen
  obtain ⟨hg1', hg2'⟩ := locally_green_transport π1 π2 e1 e2 hclass ⟨hg1, hg2⟩
  cases hEc : Eg c with
  | false =>
    refine ⟨c, Or.inl rfl, rfl, ?_⟩
    unfold orgDeltaComposed orgDelta
    rw [hEc, hg1, hg2]
    rfl
  | true =>
    have hEc' : Eg c' = false := by
      cases hEc' : Eg c' with
      | false => rfl
      | true =>
        rw [hEc, hEc'] at hmix
        exact absurd rfl hmix
    refine ⟨c', Or.inr rfl, hclass.symm, ?_⟩
    unfold orgDeltaComposed orgDelta
    rw [hEc', hg1', hg2']
    rfl

theorem boundary_carrier_mixing_blocks_quotient_factorization
    {α : Type u} {β : Type v} {P : Type w} {Q : Type z}
    (π1 : α → P) (π2 : β → Q)
    (Eg : ComposedTrace α β → Bool) {c c' : ComposedTrace α β}
    (hclass : jointCarrier π1 π2 c = jointCarrier π1 π2 c')
    (hmix : Eg c ≠ Eg c') :
    ¬ (∃ F : (jointCarrierPD π1 π2).ResidualQuotient → Bool,
        ∀ x : ComposedTrace α β,
          F ((jointCarrierPD π1 π2).classOf x) = Eg x) := by
  intro ⟨F, hF⟩
  have hz : (jointCarrierPD π1 π2).ZeroRel c c' := hclass
  have h_eq : (jointCarrierPD π1 π2).classOf c = (jointCarrierPD π1 π2).classOf c' :=
    (jointCarrierPD π1 π2).classOf_eq_of_zero hz
  have hFc := hF c
  have hFc' := hF c'
  rw [← hFc, ← hFc', h_eq] at hmix
  exact hmix rfl

end PaperAE005

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/05_detector_adequacy.lean.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/05_detector_adequacy.lean`
- sha256: `ca280e1365e19189e922dad79bde61c0c7fe9a4b335b7e294f45f27c6ead65fc`
- words: 179

```lean
import «03_non_additivity»

namespace PaperAE005

theorem aligned_validator_collapsing_detector (eG : Bool) :
    orgDelta eG eG = 0 := by
  cases eG <;> rfl

theorem aligned_validator_proxy_collapsing_detector (eG : Bool) (other_passes : Bool)
    (h_other : other_passes = true) :
    orgDelta eG (eG && other_passes) = 0 := by
  rw [h_other]
  cases eG <;> rfl

theorem red_verdict_sound_detection (eG : Bool) (eLocalProd : Bool)
    (h : orgDelta eG eLocalProd = -1) :
    eLocalProd = true ∧ eG = false := by
  cases eG <;> cases eLocalProd <;> revert h <;> decide

theorem green_verdict_unsound_as_certificate :
    ∃ eG eLocalProd : Bool, orgDelta eG eLocalProd = 0 ∧ ¬ (eG = true ∧ eLocalProd = true) := by
  refine ⟨false, false, by rfl, by decide⟩
-- Defect-focused aliases; earlier names remain available for compatibility.
theorem zero_defect_does_not_imply_all_pass :
    ∃ eG eLocalProd : Bool, orgDelta eG eLocalProd = 0 ∧ ¬ (eG = true ∧ eLocalProd = true) :=
  green_verdict_unsound_as_certificate

theorem aligned_local_product_forces_zero_defect (eG : Bool) :
    orgDelta eG eG = 0 :=
  aligned_validator_collapsing_detector eG

theorem aligned_validator_forces_zero_defect (eG : Bool) :
    orgDelta eG eG = 0 :=
  aligned_local_product_forces_zero_defect eG

end PaperAE005

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/check_axioms.lean.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/check_axioms.lean`
- sha256: `7e91550a295c56618e4aec3a3f5a960da33d323bdda60b7790f8d3e8904c6acd`
- words: 69

```lean
import lggr_ii_organizational_gluing

-- Exact declarations cited by the paper and claim ledger.
#print axioms PaperAE005.certified_closure_requires_auth
#print axioms PaperAE005.boundary_owner_not_sufficient
#print axioms PaperAE005.weak_boundary_sufficiency_does_not_force_factorization
#print axioms PaperAE005.product_sufficiency_iff_evaluator_factorization
#print axioms PaperAE005.three_binary_defects_sum_can_leave_binary_range
#print axioms PaperAE005.organizational_lggr_instance
#print axioms PaperAE005.orgDelta_range
#print axioms PaperAE005.orgDelta_is_negative_one_iff
#print axioms PaperAE005.boundary_carrier_mixing_forces_lggr
#print axioms PaperAE005.boundary_carrier_mixing_blocks_quotient_factorization
#print axioms PaperAE005.aligned_validator_collapsing_detector
#print axioms PaperAE005.aligned_validator_proxy_collapsing_detector
#print axioms PaperAE005.red_verdict_sound_detection
#print axioms PaperAE005.green_verdict_unsound_as_certificate

-- Public aliases.
#print axioms PaperAE005.governance_prerequisites_require_auth
#print axioms PaperAE005.governancePrerequisitesSatisfied
#print axioms PaperAE005.zero_defect_does_not_imply_all_pass
#print axioms PaperAE005.aligned_validator_forces_zero_defect

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/core.lean.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/core.lean`
- sha256: `a8dcac59dbde06c2646d9f16de15aa0478c585fea5ecc7e4f4700031ae214a7a`
- words: 16

```lean
import primitive_difference
import «01_certified_closure»
import «02_boundary_sufficiency»
import «03_non_additivity»
import «04_carrier_boundary_obstruction»
import «05_detector_adequacy»

namespace PaperAE005

end PaperAE005

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/lakefile.lean.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/lakefile.lean`
- sha256: `33b2e4835e377d59fe7c305126985aba672f154f1d029bfbee443790b1a44670`
- words: 76

```lean
import Lake
open Lake DSL

package «LGGR2» where
  version := v!"1.3.0"
  buildDir := "b"

@[default_target]
lean_lib «LGGR2» where
  srcDir := "."
  roots := #[
    `primitive_difference,
    `«01_certified_closure»,
    `«02_boundary_sufficiency»,
    `«03_non_additivity»,
    `«04_carrier_boundary_obstruction»,
    `«05_detector_adequacy»,
    `core,
    `lggr_ii_organizational_gluing,
    -- The axiom census. It must be a build root: a module nothing imports is
    -- never elaborated, so without this line `lake build` emits no
    -- `#print axioms` report and the package's axiom claim is unwitnessed by
    -- its own build.
    `check_axioms
  ]

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/lggr_ii_organizational_gluing.lean.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/lggr_ii_organizational_gluing.lean`
- sha256: `b7210e3cfe2d86c7a57b06cb1354bb47572980ac78eabaa689b343b47e1755ef`
- words: 172

```lean
import core

namespace LGGR2

open PaperAE005

theorem governance_prerequisites_require_boundary_owner
    (c : BoundaryClosureConditions)
    (h : governancePrerequisitesSatisfied c = true) :
    c.gAuth = true :=
  governance_prerequisites_require_auth c h

-- Compatibility alias retained for earlier clients.
theorem certified_closure_requires_boundary_owner
    (c : BoundaryClosureConditions)
    (h : certifiedClosurePossible c = true) :
    c.gAuth = true :=
  governance_prerequisites_require_boundary_owner c h

theorem boundary_owner_alone_is_insufficient :
    ∃ c : BoundaryClosureConditions,
      c.gAuth = true ∧ certifiedClosurePossible c = false :=
  boundary_owner_not_sufficient

theorem non_additivity_range_obstruction :
    ∃ d1 d2 d3 : Int,
      BinaryDefect d1 ∧ BinaryDefect d2 ∧ BinaryDefect d3 ∧ ¬ BinaryDefect (d1 + d2 + d3) :=
  three_binary_defects_sum_can_leave_binary_range

theorem weak_sufficiency_counterexample :
    ∃ b : BooleanBoundary,
      weakBoundarySufficiency b ∧
      b.gAuth = true ∧
      b.gTime = true ∧
      ¬ evaluatorFactorization b :=
  weak_boundary_sufficiency_does_not_force_factorization

theorem worked_instance_lggr :
    orgDelta false true = -1 :=
  organizational_lggr_instance

theorem aligned_detector_collapses (eG : Bool) :
    orgDelta eG eG = 0 :=
  aligned_validator_collapsing_detector eG

theorem red_is_sound_detection (eG : Bool) (eLocalProd : Bool)
    (h : orgDelta eG eLocalProd = -1) :
    eLocalProd = true ∧ eG = false :=
  red_verdict_sound_detection eG eLocalProd h

end LGGR2

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/primitive_difference.lean.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/lean4/primitive_difference.lean`
- sha256: `1048d2704aec003d3ce17f4b35d0ac3ffd24c8a9ef4696b8fae42b3f3c0ce42d`
- words: 237

```lean
/-!
The quotient fragment used by the carrier-mixing theorem.

`ZeroRel` is supplied as data and proved to be an equivalence relation. The
paper uses only the quotient and the fact that zero-related representatives
have equal quotient classes.
-/

namespace OmegaCore

universe u v

structure PrimitiveDifference (α : Type u) (β : Type v) where
  δ : α → α → β
  Zero : β → Prop
  zero_refl : ∀ x, Zero (δ x x)
  zero_symm : ∀ x y, Zero (δ x y) → Zero (δ y x)
  zero_trans : ∀ x y z, Zero (δ x y) → Zero (δ y z) → Zero (δ x z)

namespace PrimitiveDifference

variable {α : Type u} {β : Type v}

def ZeroRel (P : PrimitiveDifference α β) (x y : α) : Prop :=
  P.Zero (P.δ x y)

theorem zeroRel_equivalence (P : PrimitiveDifference α β) :
    Equivalence P.ZeroRel where
  refl := P.zero_refl
  symm := P.zero_symm _ _
  trans := P.zero_trans _ _ _

def zeroSetoid (P : PrimitiveDifference α β) : Setoid α where
  r := P.ZeroRel
  iseqv := P.zeroRel_equivalence

def ResidualQuotient (P : PrimitiveDifference α β) : Type u :=
  Quotient P.zeroSetoid

def classOf (P : PrimitiveDifference α β) (x : α) : P.ResidualQuotient :=
  Quotient.mk P.zeroSetoid x

theorem classOf_eq_of_zero
    (P : PrimitiveDifference α β) {x y : α} (h : P.ZeroRel x y) :
    P.classOf x = P.classOf y :=
  Quotient.sound h

end PrimitiveDifference
end OmegaCore

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/scripts/build_deposit_zip.py.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/scripts/build_deposit_zip.py`
- sha256: `184388cc236068098312815ca1c69647d9904edd747b585b206cb9d85df85bd9`
- words: 592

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

    python scripts/build_deposit_zip.py            # -> <package>_2026-09-15.zip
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
ZIP_DATE = (2026, 10, 15, 0, 0, 0)
RELEASE_DATE = "2026-10-15"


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
    current = root_dir
    for part in pure.parts:
        current = current / part
        if current.is_symlink():
            unsafe = True
            break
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
    seen_files_casefold: set[str] = set()
    seen_dirs: dict[str, str] = {}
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
        if key in seen_files_casefold:
            raise ValueError(f"SHA256SUMS lists {relative} more than once")
        if key in seen_dirs:
            raise ValueError(
                f"SHA256SUMS path {relative!r} collides with directory {seen_dirs[key]!r}"
            )
        pure = PurePosixPath(relative)
        for i in range(1, len(pure.parts)):
            dir_parts = pure.parts[:i]
            dir_str = "/".join(dir_parts)
            dir_cf = dir_str.casefold()
            if dir_cf in seen_files_casefold:
                raise ValueError(
                    f"SHA256SUMS directory component {dir_str!r} collides with file path"
                )
            if dir_cf in seen_dirs:
                if seen_dirs[dir_cf] != dir_str:
                    raise ValueError(
                        f"SHA256SUMS directory component case collision: {dir_str!r} vs {seen_dirs[dir_cf]!r}"
                    )
            else:
                seen_dirs[dir_cf] = dir_str
        seen_files_casefold.add(key)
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
        else ROOT / f"{ROOT.name}_{RELEASE_DATE}.zip"
    )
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

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/scripts/build_paper_artifacts.py.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/scripts/build_paper_artifacts.py`
- sha256: `1336b43fde9ffa6ca076b85d8476e20990de3528423c461f5794217012e4b7d0`
- words: 780

```python
"""Build the checked Lean report and the TeX/PDF release forms."""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
STEM = "lggr_ii_organizational_gluing"
MARKDOWN = ROOT / f"{STEM}.md"
PACKAGED_PREAMBLE = ROOT / "scripts" / "obstruction-preamble.tex"
CANONICAL_PREAMBLE_REL = (
    Path("coda_university")
    / "_kits"
    / "obstruction_paper_kit"
    / "obstruction_preamble.tex"
)
CANONICAL_PREAMBLE_SHA256 = (
    "e2a8ac43c7abd8b971916d51e68f126798352d1bc0f2f05e3b2764c8176fb6dd"
)
TEX = ROOT / f"{STEM}.tex"
PDF = ROOT / f"{STEM}.pdf"
LEAN_DIR = ROOT / "lean4"
AXIOM_REPORT = LEAN_DIR / "axiom_report.txt"
LEAN_TARGET = "LGGR2"
EXPECTED_AXIOM_REPORTS = 18
AXIOM_WHITELIST = frozenset({"Quot.sound", "Classical.choice"})
PDFLATEX_RUNS = 2
SOURCE_DATE_EPOCH = "1789473600"


def sha256_of(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def executable(name: str, fallback: Path) -> str:
    found = shutil.which(name)
    if found:
        return found
    if fallback.is_file():
        return str(fallback)
    raise SystemExit(f"BLOCKED: {name} was not found")


def run_capture(
    command: list[str], cwd: Path, env: dict[str, str] | None = None
) -> str:
    completed = subprocess.run(
        command,
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=1800,
    )
    output = (completed.stdout or "") + (completed.stderr or "")
    if completed.returncode:
        raise SystemExit(f"FAILED: {' '.join(command)}\n{output.strip()[-6000:]}")
    return output


def normalized_output(text: str) -> str:
    lines = text.replace("\r\n", "\n").replace("\r", "\n").splitlines()
    return "\n".join(line.rstrip() for line in lines).strip() + "\n"


def locate_canonical_preamble() -> Path | None:
    for base in (ROOT, *ROOT.parents):
        candidate = base / CANONICAL_PREAMBLE_REL
        if candidate.is_file():
            return candidate
    return None


def validated_preamble() -> Path:
    if sha256_of(PACKAGED_PREAMBLE) != CANONICAL_PREAMBLE_SHA256:
        raise SystemExit("BLOCKED: packaged obstruction preamble hash mismatch")
    canonical = locate_canonical_preamble()
    if canonical is None:
        # A released archive is self-contained: its pinned byte-identical copy is
        # the only available shared-kit input.
        return PACKAGED_PREAMBLE
    if sha256_of(canonical) != CANONICAL_PREAMBLE_SHA256:
        raise SystemExit("BLOCKED: live canonical obstruction preamble hash mismatch")
    if canonical.read_bytes() != PACKAGED_PREAMBLE.read_bytes():
        raise SystemExit("BLOCKED: packaged preamble differs from the live canonical kit")
    return canonical


def pandoc_command(pandoc: str, preamble: Path) -> list[str]:
    return [
        pandoc,
        "--from=markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+pipe_tables",
        f"--include-in-header={preamble}",
        "--highlight-style=tango",
        "-V", "colorlinks=true",
        "-V", "linkcolor=oblink",
        "-V", "urlcolor=oblink",
        "-V", "citecolor=oblink",
        "-V", "fontsize=11pt",
        "-s",
        "-o", str(TEX),
        str(MARKDOWN),
    ]


def pdflatex_command(pdflatex: str, output_dir: Path) -> list[str]:
    return [
        pdflatex,
        "-interaction=nonstopmode",
        "-halt-on-error",
        "-file-line-error",
        f"-output-directory={output_dir}",
        TEX.name,
    ]


def render_axiom_report(lean_version: str, census: str) -> str:
    return (
        "Paper II Lean axiom report\n"
        "Date: 2026-10-15\n"
        f"Toolchain: {lean_version.strip()}\n"
        f"Build target: {LEAN_TARGET}\n"
        "Build result: success\n"
        "Census command: lake env lean check_axioms.lean\n\n"
        f"{normalized_output(census)}"
    )


EXPECTED_AXIOM_DECLARATIONS = (
    "PaperAE005.certified_closure_requires_auth",
    "PaperAE005.boundary_owner_not_sufficient",
    "PaperAE005.weak_boundary_sufficiency_does_not_force_factorization",
    "PaperAE005.product_sufficiency_iff_evaluator_factorization",
    "PaperAE005.three_binary_defects_sum_can_leave_binary_range",
    "PaperAE005.organizational_lggr_instance",
    "PaperAE005.orgDelta_range",
    "PaperAE005.orgDelta_is_negative_one_iff",
    "PaperAE005.boundary_carrier_mixing_forces_lggr",
    "PaperAE005.boundary_carrier_mixing_blocks_quotient_factorization",
    "PaperAE005.aligned_validator_collapsing_detector",
    "PaperAE005.aligned_validator_proxy_collapsing_detector",
    "PaperAE005.red_verdict_sound_detection",
    "PaperAE005.green_verdict_unsound_as_certificate",
    "PaperAE005.governance_prerequisites_require_auth",
    "PaperAE005.governancePrerequisitesSatisfied",
    "PaperAE005.zero_defect_does_not_imply_all_pass",
    "PaperAE005.aligned_validator_forces_zero_defect",
)


def validate_axiom_census(census: str) -> None:
    reports = [line.strip() for line in census.splitlines() if "axioms" in line]
    if len(reports) != EXPECTED_AXIOM_REPORTS:
        raise SystemExit(
            f"BLOCKED: expected {EXPECTED_AXIOM_REPORTS} axiom reports, got {len(reports)}"
        )
    seen_declarations: set[str] = set()
    unexpected: list[str] = []
    for line in reports:
        m_decl = re.search(r"'([^']+)'", line)
        if not m_decl:
            raise SystemExit(f"BLOCKED: could not parse declaration from report: {line}")
        decl = m_decl.group(1)
        if decl in seen_declarations:
            raise SystemExit(f"BLOCKED: duplicate axiom report for {decl}")
        seen_declarations.add(decl)
        if "does not depend on any axioms" in line:
            continue
        _, _, tail = line.partition("depends on axioms: ")
        names = [name.strip(" []") for name in re.split(r"[,\s]+", tail) if name.strip(" []")]
        unexpected.extend(name for name in names if name not in AXIOM_WHITELIST)
    missing = set(EXPECTED_AXIOM_DECLARATIONS) - seen_declarations
    if missing:
        raise SystemExit(f"BLOCKED: missing expected axiom reports: {sorted(missing)}")
    if unexpected:
        raise SystemExit(f"BLOCKED: axioms outside whitelist: {sorted(set(unexpected))}")


def build_lean_report() -> None:
    for source in LEAN_DIR.glob("*.lean"):
        if re.search(r"\b(?:sorry|admit)\b", source.read_text(encoding="utf-8")):
            raise SystemExit(f"BLOCKED: placeholder proof token in {source.name}")
    with tempfile.TemporaryDirectory(prefix="lggr2-lean-build-") as raw:
        work = Path(raw)
        for source in LEAN_DIR.iterdir():
            if source.is_file() and source.name != AXIOM_REPORT.name:
                shutil.copy2(source, work / source.name)
        lean_version = normalized_output(
            run_capture(["lake", "env", "lean", "--version"], work)
        ).strip()
        lean_version = re.sub(
            r",\s*[a-zA-Z0-9_]+-(?:w64-windows-gnu|unknown-linux-gnu|apple-darwin)[^,]*,",
            ",",
            lean_version,
        )
        run_capture(["lake", "build", LEAN_TARGET], work)
        census = run_capture(["lake", "env", "lean", "check_axioms.lean"], work)
    validate_axiom_census(census)
    AXIOM_REPORT.write_text(
        render_axiom_report(lean_version, census), encoding="utf-8", newline="\n"
    )


def build_tex() -> None:
    local = Path(os.environ.get("LOCALAPPDATA", ""))
    pandoc = executable("pandoc", local / "Pandoc" / "pandoc.exe")
    run_capture(pandoc_command(pandoc, validated_preamble()), ROOT)
    text = TEX.read_text(encoding="utf-8").replace("\r\n", "\n").replace("\r", "\n")
    lines = text.splitlines()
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
    # MiKTeX otherwise seeds /ID afresh even under SOURCE_DATE_EPOCH. Omitting
    # that non-semantic trailer field makes two identical pdfLaTeX runs byte-equal.
    lines.insert(documentclass_end + 1, "\\pdftrailerid{}")
    TEX.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


def build_pdf() -> None:
    local = Path(os.environ.get("LOCALAPPDATA", ""))
    pdflatex = executable(
        "pdflatex",
        local / "Programs" / "MiKTeX" / "miktex" / "bin" / "x64" / "pdflatex.exe",
    )
    env = dict(os.environ)
    env.update({"SOURCE_DATE_EPOCH": SOURCE_DATE_EPOCH, "FORCE_SOURCE_DATE": "1"})
    with tempfile.TemporaryDirectory(prefix="lggr2-paper-") as raw:
        work = Path(raw)
        shutil.copy2(TEX, work / TEX.name)
        shutil.copytree(ROOT / "public_export", work / "public_export")
        for _ in range(PDFLATEX_RUNS):
            run_capture(pdflatex_command(pdflatex, work), work, env)
        shutil.copy2(work / PDF.name, PDF)


def main() -> None:
    build_lean_report()
    build_tex()
    build_pdf()
    print(f"built {AXIOM_REPORT.relative_to(ROOT)}, {TEX.name}, and {PDF.name}")


if __name__ == "__main__":
    main()

```

## `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/100_lggr/020_lggr_ii_organizational_gluing/scripts/regen_sha256sums.py`
- sha256: `ebc130d64220351edaebdea63071c1252a0f7ad9c31c48d830f0f32fed6a1603`
- words: 416

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify the deposit checksum manifest.

A hash match certifies byte identity, not a mathematical claim.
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
    # Repository review records are not part of the public deposit payload.
    "_support",
}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".tmp", ".zip"}
EXCLUDED_NAMES = {
    ".coverage",
    MANIFEST_NAME,
    SUMS_NAME,
    "DEPOSIT_CHECKLIST.md",
    "0_lggr_ii_organizational_gluing.pdf",
}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    out: list[Path] = []
    for p in root.rglob("*"):
        if not p.is_file() or p.is_symlink():
            continue
        rel = p.relative_to(root)
        if any(part in EXCLUDED_DIRS or part.endswith(".egg-info") for part in rel.parts):
            continue
        if p.suffix in EXCLUDED_SUFFIXES:
            continue
        if p.name in EXCLUDED_NAMES or p.name.startswith(".coverage"):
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
        # Check the distribution manifest against the same complete file set.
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
