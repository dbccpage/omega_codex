"""
--- yaml
title: sovereign_inversion
file_name: sovereign_inversion.py
file_location: ~/anomalon/anomalon_kernel/.security/
status: Crystallized
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python / Git-Hook
---
"""

from __future__ import annotations

import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Final, Sequence

from anomalon_kernel.domain.metadata.interfaces import ILogger
from anomalon_kernel.infrastructure.audit_middleware import Meta9Auditor

# ---------------------------------------------------------------------------
# Domain: Value Objects (frozen, immutable)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RuleViolation:
    """A single violation detected by the Sovereign Inversion scan."""

    rule_id: str
    sub_code: str
    file_path: str
    line_number: int
    detail: str

    def format_for_seq(self) -> str:
        """Structured error string optimized for Seq indexing."""
        return (
            f"RULE_{self.rule_id}_VIOLATION: {self.sub_code} "
            f"in {self.file_path} at line {self.line_number}: {self.detail}"
        )

    @classmethod
    def from_meta9(cls, v: Any, file_path: Path) -> RuleViolation:
        """Adapter for Meta-9 Audit violations."""
        return cls(
            rule_id=v.rule_id,
            sub_code=v.sub_code,
            file_path=str(file_path),
            line_number=v.line,
            detail=v.detail,
        )


@dataclass(frozen=True)
class InversionResult:
    """Outcome of a full Sovereign Inversion scan."""

    violations: tuple[RuleViolation, ...] = ()
    files_scanned: int = 0
    files_passed: int = 0

    @property
    def passed(self) -> bool:
        return len(self.violations) == 0


@dataclass(frozen=True)
class ManifestInvariant:
    """A single JSON-L invariant parsed from the sovereign manifest."""

    header: str
    diamond_hardness: int = 0
    tier: str = "NONE"
    verification: str = ""
    status: str = ""
    extra: dict[str, object] = field(default_factory=dict)


# ---------------------------------------------------------------------------
# RULE 002: Python Header Validation
# ---------------------------------------------------------------------------

# Canonical regex from rules_registry.md and python_file_standards.md
RULE_002_PATTERN: Final[str] = (
    r'^"""\n'
    r"--- yaml\n"
    r"title: \S+\n"
    r"file_name: \S+\n"
    r"file_location: \S+\n"
    r"status: (Goo|Mature|Crystallized)\n"
    r"invariance_level: Tier (1[0-9]|[0-9])\n"
    r"logic_system: .+\n"
    r"substrate: .+\n"
    r"(?:.*\n)*?"
    r"---\n"
    r'"""'
)

_COMPILED_RULE_002: Final[re.Pattern[str]] = re.compile(
    RULE_002_PATTERN, re.MULTILINE,
)


def verify_rule_002(file_path: Path) -> list[RuleViolation]:
    """Validate a Python file against RULE 002 (Sovereign Header).

    Returns a list of violations (empty means the file passes).
    Reads the file, normalizes line endings, and applies the canonical
    regex from the rules registry.
    """
    violations: list[RuleViolation] = []

    try:
        raw_content = file_path.read_text(encoding="utf-8")
    except FileNotFoundError:
        violations.append(RuleViolation(
            rule_id="002",
            sub_code="FILE_NOT_FOUND",
            file_path=str(file_path),
            line_number=0,
            detail=f"File does not exist: {file_path}",
        ))
        return violations
    except UnicodeDecodeError as enc_err:
        violations.append(RuleViolation(
            rule_id="002",
            sub_code="ENCODING_ERROR",
            file_path=str(file_path),
            line_number=0,
            detail=f"File is not valid UTF-8: {enc_err}",
        ))
        return violations

    content = _normalize_line_endings(raw_content)

    if not content.startswith('"""'):
        violations.append(RuleViolation(
            rule_id="002",
            sub_code="MISSING_HEADER",
            file_path=str(file_path),
            line_number=1,
            detail="File does not begin with triple-quoted YAML header block",
        ))
        return violations

    if not _COMPILED_RULE_002.match(content):
        violations.append(RuleViolation(
            rule_id="002",
            sub_code="MALFORMED_HEADER",
            file_path=str(file_path),
            line_number=1,
            detail="Triple-quoted YAML header does not match RULE 002 pattern",
        ))

        # Provide specific sub-diagnostics
        violations.extend(_diagnose_rule_002_fields(content, file_path))

    return violations


def _diagnose_rule_002_fields(
    content: str,
    file_path: Path,
) -> list[RuleViolation]:
    """Produce fine-grained diagnostics for a failing RULE 002 header."""
    diags: list[RuleViolation] = []
    path_str = str(file_path)

    required_fields: Final[tuple[tuple[str, str, int], ...]] = (
        ("title", r"title: \S+", 3),
        ("file_name", r"file_name: \S+", 4),
        ("file_location", r"file_location: \S+", 5),
        ("status", r"status: (Goo|Mature|Crystallized)", 6),
        ("invariance_level", r"invariance_level: Tier (1[0-9]|[0-9])", 7),
        ("logic_system", r"logic_system: .+", 8),
        ("substrate", r"substrate: .+", 9),
    )

    for field_name, pattern, approx_line in required_fields:
        if not re.search(pattern, content):
            diags.append(RuleViolation(
                rule_id="002",
                sub_code=f"MISSING_FIELD_{field_name.upper()}",
                file_path=path_str,
                line_number=approx_line,
                detail=f"Required field '{field_name}' is missing or malformed",
            ))

    return diags


# ---------------------------------------------------------------------------
# RULE 003: Markdown Block Formalism (S=142 Adjunction Format)
# ---------------------------------------------------------------------------

# Sub-Rule 003-A: YAML Frontmatter at file start
RULE_003A_FRONTMATTER_PATTERN: Final[str] = (
    r"^--- yaml\n"
    r"title: \S+\n"
    r"file_name: \S+\.md\n"
    r"file_location: \S+\n"
    r"status: (Goo|Mature|Crystallized)\n"
    r"invariance_level: Tier (1[0-9]|[0-9])\n"
    r"logic_system: .+\n"
    r"substrate: .+\n"
    r"(?:.*\n)*?"
    r"---\n"
)

_COMPILED_RULE_003A: Final[re.Pattern[str]] = re.compile(
    RULE_003A_FRONTMATTER_PATTERN, re.MULTILINE,
)

# Sub-Rule 003-B: S=142 adjunction blocks
ALLOWED_TYPE_CODES: Final[frozenset[str]] = frozenset({
    "yaml", "jsonl", "python", "sql",
    "text", "toml", "json", "markdown",
})

RULE_003B_BLOCK_PATTERN: Final[str] = (
    r"```(\w+)\n"
    r"(.*?)"
    r"\n```"
)

_COMPILED_RULE_003B: Final[re.Pattern[str]] = re.compile(
    RULE_003B_BLOCK_PATTERN, re.DOTALL,
)

# Sub-Rule 003-C: JSON-L invariant blocks after H2 headers
RULE_003C_H2_PATTERN: Final[str] = r"^## .+"

_COMPILED_H2: Final[re.Pattern[str]] = re.compile(
    RULE_003C_H2_PATTERN, re.MULTILINE,
)

REQUIRED_JSONL_FIELDS: Final[frozenset[str]] = frozenset({
    "header",
    "diamond_hardness",
    "tier",
})


def verify_rule_003(file_path: Path) -> list[RuleViolation]:
    """Validate a Markdown file against RULE 003 (S=142 Adjunction Format).

    Applies the three-layer validation sequence:
      Layer 1: Byte normalization (line endings)
      Layer 2: Structural parsing (regex extraction)
      Layer 3: Semantic validation (field checks, orphan detection)

    Returns a list of violations (empty means the file passes).
    """
    violations: list[RuleViolation] = []

    try:
        raw_content = file_path.read_text(encoding="utf-8")
    except FileNotFoundError:
        violations.append(RuleViolation(
            rule_id="003",
            sub_code="FILE_NOT_FOUND",
            file_path=str(file_path),
            line_number=0,
            detail=f"File does not exist: {file_path}",
        ))
        return violations
    except UnicodeDecodeError as enc_err:
        violations.append(RuleViolation(
            rule_id="003",
            sub_code="ENCODING_ERROR",
            file_path=str(file_path),
            line_number=0,
            detail=f"File is not valid UTF-8: {enc_err}",
        ))
        return violations

    # Layer 1: Normalize
    content = _normalize_line_endings(raw_content)
    path_str = str(file_path)

    # Layer 2: Structural — Sub-Rule 003-A (frontmatter)
    violations.extend(_validate_003a_frontmatter(content, path_str))

    # Layer 2: Structural — Sub-Rule 003-B (code blocks)
    violations.extend(_validate_003b_blocks(content, path_str))

    # Layer 3: Semantic — Sub-Rule 003-C (H2 → JSON-L)
    is_crystallized = _extract_status(content) == "Crystallized"
    violations.extend(
        _validate_003c_h2_invariants(content, path_str, strict=is_crystallized),
    )

    return violations


def _validate_003a_frontmatter(
    content: str,
    path_str: str,
) -> list[RuleViolation]:
    """Sub-Rule 003-A: YAML frontmatter at file start."""
    violations: list[RuleViolation] = []

    if not content.startswith("--- yaml\n"):
        violations.append(RuleViolation(
            rule_id="003",
            sub_code="R003-A1",
            file_path=path_str,
            line_number=1,
            detail="File does not begin with YAML frontmatter (expected '--- yaml')",
        ))
        return violations

    if not _COMPILED_RULE_003A.match(content):
        violations.append(RuleViolation(
            rule_id="003",
            sub_code="R003-A2",
            file_path=path_str,
            line_number=1,
            detail="YAML frontmatter does not match required structure",
        ))

        # Check for specific missing fields
        required: Final[tuple[tuple[str, str], ...]] = (
            ("title", r"title: \S+"),
            ("file_name", r"file_name: \S+\.md"),
            ("file_location", r"file_location: \S+"),
            ("status", r"status: (Goo|Mature|Crystallized)"),
            ("invariance_level", r"invariance_level: Tier (1[0-9]|[0-9])"),
            ("logic_system", r"logic_system: .+"),
            ("substrate", r"substrate: .+"),
        )

        for field_name, pattern in required:
            if not re.search(pattern, content):
                violations.append(RuleViolation(
                    rule_id="003",
                    sub_code="R003-A3",
                    file_path=path_str,
                    line_number=1,
                    detail=f"Missing required frontmatter field: {field_name}",
                ))

    return violations


def _validate_003b_blocks(
    content: str,
    path_str: str,
) -> list[RuleViolation]:
    """Sub-Rule 003-B: All code blocks must have valid type codes."""
    violations: list[RuleViolation] = []

    for match in _COMPILED_RULE_003B.finditer(content):
        type_code = match.group(1)
        block_content = match.group(2)
        line_number = content[:match.start()].count("\n") + 1

        if type_code not in ALLOWED_TYPE_CODES:
            violations.append(RuleViolation(
                rule_id="003",
                sub_code="R003-B2",
                file_path=path_str,
                line_number=line_number,
                detail=f"Unknown type code '{type_code}' (allowed: {sorted(ALLOWED_TYPE_CODES)})",
            ))

        # Type-specific content validation
        content_error = _validate_block_content(type_code, block_content)
        if content_error is not None:
            violations.append(RuleViolation(
                rule_id="003",
                sub_code="R003-B4",
                file_path=path_str,
                line_number=line_number,
                detail=f"Invalid {type_code} content: {content_error}",
            ))

    return violations


def _validate_003c_h2_invariants(
    content: str,
    path_str: str,
    *,
    strict: bool,
) -> list[RuleViolation]:
    """Sub-Rule 003-C: H2 headers must be followed by JSON-L invariant blocks.

    In strict mode (Crystallized files), orphan H2 headers are errors.
    In non-strict mode (Goo/Mature files), they are permitted (not yet hardened).
    """
    violations: list[RuleViolation] = []
    lines = content.split("\n")

    for i, line in enumerate(lines):
        if not line.startswith("## "):
            continue

        line_number = i + 1
        header_text = line[3:].strip()

        # Look ahead: expect blank line + ```jsonl within 3 lines
        has_jsonl = False
        for offset in range(1, 4):
            if i + offset < len(lines) and lines[i + offset].startswith("```jsonl"):
                has_jsonl = True
                # Validate the JSON-L content
                jsonl_violations = _validate_jsonl_block_fields(
                    lines, i + offset, path_str, header_text,
                )
                violations.extend(jsonl_violations)
                break

        if not has_jsonl and strict:
            violations.append(RuleViolation(
                rule_id="003",
                sub_code="R003-C1",
                file_path=path_str,
                line_number=line_number,
                detail=f"Orphan H2 header '{header_text}' — no JSON-L invariant block",
            ))

    return violations


def _validate_jsonl_block_fields(
    lines: list[str],
    jsonl_start: int,
    path_str: str,
    header_text: str,
) -> list[RuleViolation]:
    """Validate individual JSON-L lines for required fields and hardness range."""
    violations: list[RuleViolation] = []

    for j in range(jsonl_start + 1, len(lines)):
        json_line = lines[j].strip()
        if json_line == "```":
            break
        if not json_line:
            continue

        line_number = j + 1

        try:
            obj = json.loads(json_line)
        except json.JSONDecodeError as json_err:
            violations.append(RuleViolation(
                rule_id="003",
                sub_code="R003-C2",
                file_path=path_str,
                line_number=line_number,
                detail=f"Invalid JSON in invariant block for '{header_text}': {json_err}",
            ))
            continue

        for required_field in REQUIRED_JSONL_FIELDS:
            if required_field not in obj:
                violations.append(RuleViolation(
                    rule_id="003",
                    sub_code="R003-C2",
                    file_path=path_str,
                    line_number=line_number,
                    detail=(
                        f"Missing required field '{required_field}' in "
                        f"JSON-L block for '{header_text}'"
                    ),
                ))

        hardness = obj.get("diamond_hardness")
        if isinstance(hardness, int) and not (0 <= hardness <= 10):
            violations.append(RuleViolation(
                rule_id="003",
                sub_code="R003-C3",
                file_path=path_str,
                line_number=line_number,
                detail=(
                    f"diamond_hardness={hardness} out of range [0, 10] "
                    f"in block for '{header_text}'"
                ),
            ))

    return violations


# ---------------------------------------------------------------------------
# Manifest Parser
# ---------------------------------------------------------------------------

def parse_manifest_invariants(manifest_path: Path) -> list[ManifestInvariant]:
    """Extract all JSON-L invariants from the sovereign manifest.

    Reads the manifest file, finds all ```jsonl blocks, parses each line
    as JSON, and returns a list of ManifestInvariant value objects.
    """
    invariants: list[ManifestInvariant] = []

    try:
        raw_content = manifest_path.read_text(encoding="utf-8")
    except FileNotFoundError:
        return invariants

    content = _normalize_line_endings(raw_content)
    blocks = re.findall(r"```jsonl\n(.*?)\n```", content, re.DOTALL)

    for block in blocks:
        for line in block.splitlines():
            stripped = line.strip()
            if not stripped:
                continue
            try:
                obj = json.loads(stripped)
            except json.JSONDecodeError:
                continue

            header = obj.pop("header", "unknown")
            hardness = obj.pop("diamond_hardness", 0)
            tier = str(obj.pop("tier", "NONE"))
            verification = obj.pop("verification", "")
            status = obj.pop("status", "")

            invariants.append(ManifestInvariant(
                header=header,
                diamond_hardness=int(hardness) if isinstance(hardness, (int, float)) else 0,
                tier=tier,
                verification=verification,
                status=status,
                extra=obj,
            ))

    return invariants


# ---------------------------------------------------------------------------
# Shared Utilities
# ---------------------------------------------------------------------------

def _normalize_line_endings(content: str) -> str:
    """Normalize all line endings to LF (\\n).

    This is Layer 1 of the validation sequence: the Physical Layer (UROS-1).
    All subsequent regex patterns assume LF-only line endings.
    """
    return content.replace("\r\n", "\n").replace("\r", "\n")


def _extract_status(content: str) -> str:
    """Extract the status field from YAML frontmatter."""
    match = re.search(r"status: (Goo|Mature|Crystallized)", content)
    if match:
        return match.group(1)
    return "Goo"


def _validate_block_content(type_code: str, content: str) -> str | None:
    """Type-specific content validation. Returns error message or None."""
    if type_code == "jsonl":
        return _validate_jsonl_content(content)
    if type_code == "python":
        return _validate_python_content(content)
    # yaml, sql, text, toml, json, markdown: no strict validation yet
    return None


def _validate_jsonl_content(content: str) -> str | None:
    """Validate that every non-empty line is valid JSON."""
    for i, line in enumerate(content.splitlines(), start=1):
        stripped = line.strip()
        if not stripped:
            continue
        try:
            json.loads(stripped)
        except json.JSONDecodeError as err:
            return f"Line {i}: {err}"
    return None


def _validate_python_content(content: str) -> str | None:
    """Validate that the content is parseable Python (via compile())."""
    try:
        compile(content, "<s142-block>", "exec")
    except SyntaxError as err:
        return f"SyntaxError at line {err.lineno}: {err.msg}"
    return None


# ---------------------------------------------------------------------------
# TEST LATCH: Jester's Latch — Anti-Mockery Law
# ---------------------------------------------------------------------------

ANTI_MOCKERY_PATTERN: Final[str] = (
    r"from unittest\.mock import|"
    r"from unittest import mock|"
    r"@patch\(|"
    r"MagicMock\(|"
    r"Mock\("
)

_COMPILED_ANTI_MOCKERY: Final[re.Pattern[str]] = re.compile(ANTI_MOCKERY_PATTERN)

_TIER_EXTRACTION_PATTERN: Final[re.Pattern[str]] = re.compile(
    r"invariance_level:\s*Tier\s+(\d+)"
)

# Files in these directories are considered Tier 0-5 by location
_TIER_0_5_DIRECTORIES: Final[frozenset[str]] = frozenset({
    "invariant", "gates", "engines",
})

# Exempt test patterns — these are NOT tensor/latency tests
_ANTI_MOCKERY_EXEMPT_PATTERNS: Final[frozenset[str]] = frozenset({
    "conftest.py",
})


def _extract_invariance_tier(source_path: Path) -> int | None:
    """Extract the invariance_level tier from a source file's header.

    Returns the tier number (0-10) or None if not found.
    """
    try:
        # Optimized: read only the first 512 bytes
        with source_path.open(encoding="utf-8") as f:
            raw = f.read(512)
    except (FileNotFoundError, UnicodeDecodeError):
        return None

    match = _TIER_EXTRACTION_PATTERN.search(raw)
    if match:
        return int(match.group(1))
    return None


def _is_tier_0_5_by_location(file_path: Path) -> bool:
    """Heuristic: check if a file is in a Tier 0-5 directory."""
    parts = file_path.parts
    return any(d in parts for d in _TIER_0_5_DIRECTORIES)


def verify_anti_mockery(
    test_file: Path,
    source_root: Path,
) -> list[RuleViolation]:
    """Jester's Latch: detect unittest.mock usage in Tier 0-5 test files.

    Parameters
    ----------
    test_file : path to the test file being checked
    source_root : root of the anomalon_kernel source tree

    Returns a list of violations (empty means the test passes).
    """
    violations: list[RuleViolation] = []

    if test_file.name in _ANTI_MOCKERY_EXEMPT_PATTERNS:
        return violations

    try:
        content = test_file.read_text(encoding="utf-8")
    except (FileNotFoundError, UnicodeDecodeError):
        return violations

    # No mock usage at all — fast path
    if not _COMPILED_ANTI_MOCKERY.search(content):
        return violations

    # Mock usage detected — determine if this is a Tier 0-5 component
    # Strategy 1: Try to find the corresponding source file and read its header
    source_file = _derive_source_from_test(test_file, source_root)
    tier: int | None = None

    if source_file is not None and source_file.exists():
        tier = _extract_invariance_tier(source_file)

    # Strategy 2: Heuristic by directory location
    if tier is None and _is_tier_0_5_by_location(test_file):
        tier = 5  # assume Tier 5 (worst-case within the ban range)

    if tier is not None and tier <= 5:
        # Find specific lines with mock usage for precise reporting
        for line_num, line in enumerate(content.splitlines(), start=1):
            if _COMPILED_ANTI_MOCKERY.search(line):
                violations.append(RuleViolation(
                    rule_id="JESTER",
                    sub_code="ANTI_MOCKERY",
                    file_path=str(test_file),
                    line_number=line_num,
                    detail=(
                        f"unittest.mock usage in Tier {tier} test — "
                        "use real objects or Hardened Bedrock Mocks"
                    ),
                ))

    return violations


def _derive_source_from_test(
    test_file: Path,
    source_root: Path,
) -> Path | None:
    """Derive the likely source file path from a test file path.

    test_file: tests/invariant/test_cosmology.py
    returns:   source_root/invariant/cosmology.py
    """
    name = test_file.name
    if not name.startswith("test_"):
        return None

    source_name = name[5:]  # strip "test_" prefix

    # Walk up from the test file to find the tests/ root
    try:
        # Find the 'tests' directory in the path
        parts = list(test_file.parts)
        tests_idx = None
        for i, part in enumerate(parts):
            if part == "tests":
                tests_idx = i
                break

        if tests_idx is None:
            return None

        # Reconstruct relative path after 'tests/'
        relative_parts = parts[tests_idx + 1:-1]  # subdirs after tests/
        if relative_parts:
            return source_root / Path(*relative_parts) / source_name
        return source_root / source_name
    except (ValueError, IndexError):
        return None


# ---------------------------------------------------------------------------
# TEST LATCH: Monkey's Latch — Chaos Invariant
# ---------------------------------------------------------------------------

CHAOS_TEST_PATTERN: Final[str] = r"def test_homotopy_perturbation_\w+"

_COMPILED_CHAOS: Final[re.Pattern[str]] = re.compile(CHAOS_TEST_PATTERN)

# Directories containing engine code that requires homotopy tests
_ENGINE_TEST_DIRS: Final[frozenset[str]] = frozenset({
    "engines",
})

# Engine test files exempt from the chaos invariant
_CHAOS_EXEMPT_FILES: Final[frozenset[str]] = frozenset({
    "test_ast_templates.py",
    "test_code_generator.py",
    "test_safety_gate.py",
    "test_e2e_crystallization.py",
})


def verify_chaos_invariant(
    test_file: Path,
) -> list[RuleViolation]:
    """Monkey's Latch: verify SovereignEngine test suites include homotopy tests.

    Checks that test files in the engines/ test directory contain at least
    one ``test_homotopy_perturbation_*`` function.

    Returns a list of violations (empty means the test passes).
    """
    violations: list[RuleViolation] = []

    if test_file.name in _CHAOS_EXEMPT_FILES:
        return violations

    # Only applies to test files in engine-related directories
    if not any(d in test_file.parts for d in _ENGINE_TEST_DIRS):
        return violations

    # Only applies to test files (not conftest, __init__, etc.)
    if not test_file.name.startswith("test_"):
        return violations

    try:
        content = test_file.read_text(encoding="utf-8")
    except (FileNotFoundError, UnicodeDecodeError):
        return violations

    if not _COMPILED_CHAOS.search(content):
        violations.append(RuleViolation(
            rule_id="MONKEY",
            sub_code="MISSING_HOMOTOPY_TEST",
            file_path=str(test_file),
            line_number=0,
            detail=(
                f"SovereignEngine test '{test_file.name}' missing "
                "test_homotopy_perturbation_* function (Chaos Invariant)"
            ),
        ))

    return violations


# ---------------------------------------------------------------------------
# TEST LATCH: Cartographer's Latch — Map-Territory Parity
# ---------------------------------------------------------------------------

# Files exempt from the Map-Territory Parity check
_MAP_TERRITORY_EXEMPT_NAMES: Final[frozenset[str]] = frozenset({
    "__init__.py",
    "conftest.py",
})

# Directory patterns exempt from Map-Territory Parity
_MAP_TERRITORY_EXEMPT_DIRS: Final[frozenset[str]] = frozenset({
    ".rules", ".canon", ".security", ".prompts",
    "__pycache__",
})


def verify_map_territory_parity(
    code_file: Path,
    source_root: Path,
    tests_root: Path,
) -> list[RuleViolation]:
    """Cartographer's Latch: verify a test file exists for every code file.

    Parameters
    ----------
    code_file : the source code file to check
    source_root : root of the anomalon_kernel source tree
    tests_root : root of the tests/ directory

    Returns a list of violations (empty means the file has coverage).
    """
    violations: list[RuleViolation] = []

    # Exempt files
    if code_file.name in _MAP_TERRITORY_EXEMPT_NAMES:
        return violations

    if code_file.suffix != ".py":
        return violations

    # Exempt directories
    if any(d in code_file.parts for d in _MAP_TERRITORY_EXEMPT_DIRS):
        return violations

    # Derive expected test path
    try:
        relative = code_file.relative_to(source_root)
    except ValueError:
        return violations

    # Structural Alignment: The 'tests' directory is flat (tests/invariant),
    # but source is nested (anomalon_kernel/invariant). We must project the morphism.
    if len(relative.parts) > 1 and relative.parts[0] == "anomalon_kernel":
        relative = Path(*relative.parts[1:])

    test_file = tests_root / relative.parent / f"test_{relative.name}"

    if not test_file.exists():
        # Determine enforcement level from file status
        status = _extract_file_status(code_file)

        violations.append(RuleViolation(
            rule_id="CARTOGRAPHER",
            sub_code="MISSING_TEST",
            file_path=str(code_file),
            line_number=0,
            detail=(
                f"No corresponding test at {test_file} "
                f"(status: {status}, enforcement: "
                f"{'Meta-10 Reset' if status == 'Crystallized' else 'warning'})"
            ),
        ))

    return violations


def _extract_file_status(file_path: Path) -> str:
    """Extract the status field from a Python file's Sovereign Header.
    
    Defaults to 'Crystallized' if missing to fail-safe into strict enforcement.
    """
    try:
        with file_path.open(encoding="utf-8") as f:
            raw = f.read(512)
    except (FileNotFoundError, UnicodeDecodeError):
        return "Crystallized"

    match = re.search(r"status:\s*(Goo|Mature|Crystallized)", raw)
    if match:
        return match.group(1)
    # Fail-safe: missing status is treated as Crystallized
    return "Crystallized"


# ---------------------------------------------------------------------------
# Orchestrator: Full Commit Scan
# ---------------------------------------------------------------------------

class SovereignInversion:
    """The Sovereign Inversion scanner.

    Performs Subobject Classification on every file in a commit,
    enforcing RULE 001 (universal header), RULE 002 (Python header),
    and RULE 003 (Markdown formalism).

    Dependencies are injected via constructor (no singletons, no globals).
    """

    def __init__(
        self,
        manifest_path: Path,
        logger: ILogger,
        *,
        source_root: Path | None = None,
        tests_root: Path | None = None,
        min_hardness_threshold: float = 7.0,
    ) -> None:
        self._manifest_path = manifest_path
        self._logger = logger
        self._min_hardness_threshold = min_hardness_threshold
        self._invariants = parse_manifest_invariants(manifest_path)
        self._meta9 = Meta9Auditor()

        # Resolve source and test roots for latch enforcement
        kernel_root = manifest_path.parent.parent  # .canon/ -> anomalon_kernel/
        repo_root = kernel_root.parent
        self._source_root = source_root or repo_root
        self._tests_root = tests_root or (repo_root / "tests")

    def verify_commit(self, changed_files: Sequence[str]) -> InversionResult:
        """Run the full Sovereign Inversion scan on a set of changed files.

        Applies in order:
          1. [Cartographer] Map-Territory Parity (test file existence)
          2. [Jester] Anti-Mockery Law (no unittest.mock in Tier 0-5)
          3. [Monkey] Chaos Invariant (homotopy tests for engines)
          4. [RULE 002/003] Header and Markdown formalism
          5. [Hardness] Diamond hardness threshold

        Returns:
            InversionResult with all violations found. If any violations
            exist, the commit should be blocked.
        """
        all_violations: list[RuleViolation] = []
        files_passed = 0

        for file_str in changed_files:
            file_path = Path(file_str).resolve()

            # Boundary Safety: Ensure file is within the trust boundary
            if self._source_root and not file_path.is_relative_to(self._source_root.resolve()):
                continue

            file_violations: list[RuleViolation] = []

            # --- Structural rules (RULE 002 / RULE 003) ---
            if file_path.suffix == ".py":
                file_violations.extend(verify_rule_002(file_path))
                # --- Meta-9 Audit (Rules 023, 025, 036, 037) ---
                for v in self._meta9.audit_file(file_path):
                    file_violations.append(RuleViolation.from_meta9(v, file_path))
            elif file_path.suffix == ".md":
                file_violations.extend(verify_rule_003(file_path))

            # --- Test latches (on test files only) ---
            if file_path.suffix == ".py" and file_path.name.startswith("test_"):
                # Latch 1: Jester — Anti-Mockery
                file_violations.extend(
                    verify_anti_mockery(file_path, self._source_root),
                )

                # Latch 2: Monkey — Chaos Invariant
                file_violations.extend(
                    verify_chaos_invariant(file_path),
                )

            # --- Latch 3: Cartographer — Map-Territory Parity (on source files) ---
            if (
                file_path.suffix == ".py"
                and not file_path.name.startswith("test_")
            ):
                file_violations.extend(
                    verify_map_territory_parity(
                        file_path, self._source_root, self._tests_root,
                    ),
                )

            # --- Hardness check against manifest ---
            file_violations.extend(
                self._check_hardness(file_path),
            )

            if file_violations:
                for violation in file_violations:
                    self._logger.warning(
                        "sovereign_inversion_violation",
                        rule_id=violation.rule_id,
                        sub_code=violation.sub_code,
                        file_path=violation.file_path,
                        line_number=violation.line_number,
                        detail=violation.detail,
                    )
                all_violations.extend(file_violations)
            else:
                files_passed += 1

        result = InversionResult(
            violations=tuple(all_violations),
            files_scanned=len(changed_files),
            files_passed=files_passed,
        )

        if not result.passed:
            self._logger.error(
                "sovereign_inversion_failed",
                total_violations=len(result.violations),
                files_scanned=result.files_scanned,
                files_passed=result.files_passed,
            )

        return result

    def _check_hardness(self, file_path: Path) -> list[RuleViolation]:
        """Check if a file's hardness meets the minimum threshold."""
        violations: list[RuleViolation] = []
        file_str = str(file_path)

        for inv in self._invariants:
            # Match invariant to file: exact stem match to prevent partial hits
            if inv.header == file_path.stem:
                if inv.diamond_hardness < self._min_hardness_threshold:
                    violations.append(RuleViolation(
                        rule_id="HARDNESS",
                        sub_code="BELOW_THRESHOLD",
                        file_path=file_str,
                        line_number=0,
                        detail=(
                            f"Diamond hardness {inv.diamond_hardness} "
                            f"below threshold {self._min_hardness_threshold}"
                        ),
                    ))
                break

        return violations


# ---------------------------------------------------------------------------
# CLI Entry Point (for pre-commit hook)
# ---------------------------------------------------------------------------

def _create_cli_logger() -> ILogger:
    """Create a minimal logger for CLI usage.

    In production, this is replaced by the StructLogService via DI.
    This adapter exists solely for the pre-commit hook entry point.
    """
    import structlog

    _log = structlog.get_logger("sovereign_inversion")

    class _CliLogger(ILogger):
        def info(self, event: str, **kwargs: object) -> None:
            _log.info(event, **kwargs)

        def warning(self, event: str, **kwargs: object) -> None:
            _log.warning(event, **kwargs)

        def error(
            self,
            event: str,
            error: Exception | None = None,
            **kwargs: object,
        ) -> None:
            _log.error(event, error=error, **kwargs)

    return _CliLogger()


if __name__ == "__main__":
    # Robust path resolution for CLI usage
    SCRIPT_PATH = Path(__file__).resolve()
    # manifest is at ../.canon/sovereign_manifest.md
    MANIFEST_PATH: Final[Path] = SCRIPT_PATH.parent.parent / ".canon" / "sovereign_manifest.md"

    # repo_root is at ../../
    REPO_ROOT = SCRIPT_PATH.parent.parent.parent

    logger = _create_cli_logger()
    if not MANIFEST_PATH.exists():
        logger.error(f"Manifest not found at {MANIFEST_PATH}")
        sys.exit(1)

    inverter = SovereignInversion(MANIFEST_PATH, logger=logger, source_root=REPO_ROOT)
    result = inverter.verify_commit(sys.argv[1:])

    if not result.passed:
        for v in result.violations:
            logger.error(
                "commit_blocked",
                formatted=v.format_for_seq(),
            )
        sys.exit(1)
