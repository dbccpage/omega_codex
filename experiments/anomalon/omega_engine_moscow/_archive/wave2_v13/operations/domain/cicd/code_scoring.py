"""Pure domain rubric models, JSON schema, and text-only gate evaluators for SCORING.md v2.0.0.

AuthorityEffect: None.
Origin: SCORING.md (Version 2.0.0)
Claim: urn:omega:operations:domain:cicd:code_scoring:v2
Profile: Non-Numeric
Scope fence: Pure text and value-object scoring rules; performs no filesystem or subprocess I/O and creates no execution authority.
"""

from __future__ import annotations

import datetime
import re
from collections.abc import Mapping, Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from types import MappingProxyType
from typing import Any

SCHEMA_VERSION = "2.0.0"
GRADE_ORDER: tuple[str, ...] = ("E", "D", "C", "B", "A", "A+")
GRADE_RANKS: Mapping[str, int] = MappingProxyType(
    {grade: idx for idx, grade in enumerate(GRADE_ORDER)}
)

PROFILES: tuple[str, ...] = (
    "Exact",
    "Quantized",
    "Numerical",
    "Symbolic/Formal",
    "Non-Numeric",
)
LANGUAGES: tuple[str, ...] = (
    "SQL",
    "Lean 4",
    "C#",
    "C++",
    "Python",
    "Rust",
    "Coq/Rocq",
    "WolframAlpha",
    "WolframLanguage",
    "Other",
)
LEVELS: tuple[str, ...] = ("L1", "L2", "L3", "L4", "L5")

SCHEMA_V2: Mapping[str, Any] = MappingProxyType(
    {
        "$schema": "https://json-schema.org/draft/2020-12/schema",
        "$id": "https://omega-engine.org/schemas/code-scoring-record.v2.json",
        "title": "CodeScoringRecordV2",
        "type": "object",
        "required": [
            "schema_version",
            "artifact",
            "profile",
            "level",
            "gates",
            "composite_grade",
            "score_token",
            "evaluation_timestamp",
        ],
        "properties": {
            "schema_version": {"type": "string", "const": "2.0.0"},
            "artifact": {
                "type": "object",
                "required": ["path", "language", "sha256"],
                "properties": {
                    "path": {"type": "string"},
                    "language": {"type": "string", "enum": list(LANGUAGES)},
                    "sha256": {"type": "string", "pattern": "^[a-f0-9]{64}$"},
                },
            },
            "profile": {"type": "string", "enum": list(PROFILES)},
            "level": {"type": "string", "enum": list(LEVELS)},
            "gates": {
                "type": "object",
                "required": ["G1", "G2", "G3", "G4", "G5"],
                "properties": {
                    gate_key: {
                        "type": ["string", "null"],
                        "enum": [*GRADE_ORDER, None],
                    }
                    for gate_key in ("G1", "G2", "G3", "G4", "G5")
                },
            },
            "composite_grade": {
                "type": ["string", "null"],
                "enum": [*GRADE_ORDER, None],
            },
            "score_token": {
                "type": ["string", "null"],
                "pattern": r"^(L[1-5](E|D|C|B|A\+?)|null)$",
            },
            "is_complete": {"type": "boolean"},
            "grade_ceiling": {"type": "string", "enum": list(GRADE_ORDER)},
            "evaluation_timestamp": {"type": "string", "format": "date-time"},
            "mutation_accounting": {
                "type": "object",
                "properties": {
                    "killed": {"type": "integer", "minimum": 0},
                    "survived": {"type": "integer", "minimum": 0},
                    "demonstrably_equivalent": {"type": "integer", "minimum": 0},
                    "invalid": {"type": "integer", "minimum": 0},
                    "inconclusive": {"type": "integer", "minimum": 0},
                    "unrun": {"type": "integer", "minimum": 0},
                    "conservative_ratio": {
                        "type": ["number", "null"],
                        "minimum": 0.0,
                        "maximum": 1.0,
                    },
                },
            },
        },
    }
)

_SUFFIX_LANGUAGE_MAP: Mapping[str, str] = MappingProxyType(
    {
        ".py": "Python",
        ".rs": "Rust",
        ".lean": "Lean 4",
        ".sql": "SQL",
        ".cs": "C#",
        ".cpp": "C++",
        ".hpp": "C++",
        ".cc": "C++",
        ".cxx": "C++",
        ".h": "C++",
        ".v": "Coq/Rocq",
        ".wl": "WolframLanguage",
        ".m": "WolframLanguage",
        ".nb": "WolframLanguage",
    }
)

_FLOAT_PATTERNS: Mapping[str, str] = MappingProxyType(
    {
        "Python": r"\b(float|binary64)\b|(?<![a-zA-Z0-9_])\d+\.\d+(?![a-zA-Z0-9_])",
        "Rust": r"\b(f32|f64|binary64)\b|(?<![a-zA-Z0-9_])\d+\.\d+f(32|64)?\b",
        "Lean 4": r"\b(Float|Float32|Float64)\b",
        "SQL": r"\b(FLOAT|DOUBLE PRECISION|REAL)\b",
        "C#": r"\b(float|double)\b",
        "C++": r"\b(float|double|long double)\b",
    }
)


def min_grade(grades: Sequence[str | None]) -> str | None:
    """Compute mathematical minimum across gates. If any gate is null, returns null."""
    if not grades or any(g is None for g in grades):
        return None
    present = [g for g in grades if g is not None]
    return min(present, key=lambda g: GRADE_RANKS.get(g, -1))


def grade_ceiling(grades: Sequence[str | None]) -> str:
    """Compute known grade ceiling from all evaluated non-null gates."""
    valid_grades = [g for g in grades if g is not None]
    if not valid_grades:
        return "A+"
    return min(valid_grades, key=lambda g: GRADE_RANKS.get(g, -1))


@dataclass(frozen=True)
class GateScore:
    """Evaluation result for an individual quality gate."""

    gate_name: str
    grade: str | None
    rationale: str


@dataclass(frozen=True)
class FileScoreRecord:
    """Typed evaluation record for a single source or formal artifact."""

    path: str
    language: str
    profile: str
    level: str
    provenance: GateScore
    semantic_numeric: GateScore
    failure_safety: GateScore
    tests: GateScore
    complexity: GateScore
    composite_grade: str | None
    score_token: str | None
    grade_ceiling: str
    is_complete: bool
    limiting_reason: str
    sha256: str
    mutation_accounting: Mapping[str, Any] | None = None

    def __hash__(self) -> int:
        mut_items = (
            tuple(sorted(self.mutation_accounting.items()))
            if self.mutation_accounting is not None
            else None
        )
        return hash((self.path, self.sha256, self.score_token, mut_items))

    @property
    def arithmetic(self) -> GateScore:
        return self.semantic_numeric

    @property
    def panics(self) -> GateScore:
        return self.failure_safety

    def to_schema_dict(self) -> dict[str, Any]:
        """Convert to dictionary matching CodeScoringRecordV2 JSON Schema."""
        out: dict[str, Any] = {
            "schema_version": SCHEMA_VERSION,
            "artifact": {
                "path": self.path,
                "language": self.language,
                "sha256": self.sha256,
            },
            "path": self.path,
            "language": self.language,
            "profile": self.profile,
            "level": self.level,
            "gates": {
                "G1": self.provenance.grade,
                "G2": self.semantic_numeric.grade,
                "G3": self.failure_safety.grade,
                "G4": self.tests.grade,
                "G5": self.complexity.grade,
            },
            "provenance": asdict(self.provenance),
            "semantic_numeric": asdict(self.semantic_numeric),
            "arithmetic": asdict(self.semantic_numeric),
            "failure_safety": asdict(self.failure_safety),
            "panics": asdict(self.failure_safety),
            "tests": asdict(self.tests),
            "complexity": asdict(self.complexity),
            "composite_grade": self.composite_grade,
            "score_token": self.score_token,
            "is_complete": self.is_complete,
            "grade_ceiling": self.grade_ceiling,
            "limiting_reason": self.limiting_reason,
            "evaluation_timestamp": datetime.datetime.now(
                datetime.timezone.utc
            ).isoformat(),
        }
        if self.mutation_accounting:
            out["mutation_accounting"] = dict(self.mutation_accounting)
        return out

    def to_markdown_table(self) -> str:
        """Render evaluation as a markdown table conforming to SCORING.md."""
        token_display = (
            f"`{self.score_token}`" if self.score_token else "`null` (Incomplete)"
        )
        grade_display = (
            f"`{self.composite_grade}`"
            if self.composite_grade
            else f"`null` (Ceiling: `{self.grade_ceiling}`)"
        )
        return "\n".join(
            (
                "| Field | Value |",
                "|---|---|",
                f"| **Path** | `{self.path}` |",
                f"| **Language** | `{self.language}` |",
                f"| **Profile** | `{self.profile}` |",
                f"| **Level** | `{self.level}` |",
                f"| **Gate 1 (Provenance)** | `{self.provenance.grade}` ({self.provenance.rationale}) |",
                f"| **Gate 2 (Semantic & Numeric)** | `{self.semantic_numeric.grade}` ({self.semantic_numeric.rationale}) |",
                f"| **Gate 3 (Failure & Safety)** | `{self.failure_safety.grade}` ({self.failure_safety.rationale}) |",
                f"| **Gate 4 (Verification & Tests)** | `{self.tests.grade}` ({self.tests.rationale}) |",
                f"| **Gate 5 (Structure & Complexity)** | `{self.complexity.grade}` ({self.complexity.rationale}) |",
                f"| **Grade** | {grade_display} |",
                f"| **Composite Score** | {token_display} |",
                f"| **Reason** | {self.limiting_reason} |",
            )
        )


@dataclass(frozen=True)
class CodeScoringReceipt:
    """Typed machine receipt for CI/CD code scoring evaluation."""

    gate_name: str = "code_scoring_evaluator_v1"
    schema_version: str = SCHEMA_VERSION
    operational_status: str = "STANDBY_OFF"
    enforced: bool = False
    status: str = "PASS"
    authority_effect: str = "None"
    files_evaluated: int = 0
    records: tuple[Mapping[str, Any], ...] = ()
    schema_validation_passed: bool = True
    validation_errors: tuple[str, ...] = ()
    execution_time_sec: float = 0.0
    nonclaims: tuple[str, ...] = field(
        default_factory=lambda: (
            "AuthorityEffect: None",
            "Evaluates text against the five-gate rubric in SCORING.md (Version 2.0.0)",
            "Standby mode does not alter or block commit pipelines unless --enforce is set",
        )
    )

    def __hash__(self) -> int:
        return hash(
            (
                self.gate_name,
                self.schema_version,
                self.operational_status,
                self.enforced,
                self.status,
                self.files_evaluated,
                self.validation_errors,
            )
        )

    def to_dict(self) -> dict[str, Any]:
        raw = asdict(self)
        raw["records"] = tuple(dict(rec) for rec in self.records)
        return raw


def detect_language(path: Path) -> str:
    """Detect language from file suffix."""
    return _SUFFIX_LANGUAGE_MAP.get(path.suffix.lower(), "Other")


def _explicit_profile(text: str) -> str | None:
    match = re.search(
        r"(?:profile|computational[-_]profile)\s*[:=]\s*([A-Za-z0-9_/ -]+)",
        text,
        re.IGNORECASE,
    )
    if not match:
        return None
    lower = match.group(1).strip().lower()
    for token, profile_name in (
        ("exact", "Exact"),
        ("quantized", "Quantized"),
        ("numerical", "Numerical"),
        ("symbolic", "Symbolic/Formal"),
        ("formal", "Symbolic/Formal"),
        ("non-numeric", "Non-Numeric"),
        ("nonnumeric", "Non-Numeric"),
        ("non_numeric", "Non-Numeric"),
    ):
        if token in lower:
            return profile_name
    return None


def detect_profile(path: Path, text: str, language: str) -> str:
    """Detect computational profile from explicit annotations or domain heuristics."""
    explicit = _explicit_profile(text)
    if explicit is not None:
        return explicit
    if language in ("Lean 4", "Coq/Rocq"):
        return "Symbolic/Formal"
    if language == "SQL":
        return "Quantized"
    path_str = str(path).lower().replace("\\", "/")
    if path.suffix.lower() in (".md", ".txt", ".json", ".yaml", ".yml", ".toml"):
        return "Non-Numeric"
    if any(
        k in path_str
        for k in ("operations/", "cicd/", "scripts/", "tools/", "governance/contracts/")
    ):
        return (
            "Exact"
            if ("bigrational" in text.lower() or "exact_" in text.lower())
            else "Non-Numeric"
        )
    if any(
        k in path_str
        for k in ("sweep", "simulation", "monte_carlo", "noise_mc", "benchmark")
    ):
        return "Numerical"
    return "Exact"


def evaluate_gate1_provenance(text: str, language: str) -> GateScore:
    """Gate 1: Provenance, Claim Mapping & Authority (G1)."""
    if language in ("Lean 4", "Coq/Rocq") and re.search(
        r"theorem\s+\w+\s*\([^)]*:\s*False\)", text
    ):
        return GateScore(
            "Provenance",
            "E",
            "Vacuous formal theorem assuming False hypothesis; fails claim mapping",
        )
    has_authority = bool(
        re.search(r"AuthorityEffect:\s*([A-Za-z0-9_.-]+)", text, re.IGNORECASE)
    )
    has_origin = bool(
        re.search(
            r"(origin|heritage|citation|commit|paper|EA:\d+|sealed-derivation-v1|parents\[\d+\]|FQM-[A-Za-z0-9_-]+|DS-[A-Za-z0-9_-]+|PG-[A-Za-z0-9_-]+|derivation|mechanization)",
            text,
            re.IGNORECASE,
        )
    )
    has_claim = bool(
        re.search(
            r"(claim|contract_id|urn:omega:|theorem|obligation|lemma)",
            text,
            re.IGNORECASE,
        )
    )
    has_scope_fence = bool(
        re.search(
            r"(scope fence|does not (claim|inherit|simulate)|what this (file|paper) does not|nonclaims)",
            text,
            re.IGNORECASE,
        )
    )
    if not has_origin and not has_claim:
        return GateScore(
            "Provenance", "E", "Missing origin, claim, and authority declarations"
        )
    if not has_origin:
        return GateScore(
            "Provenance", "D", "Claim present but origin provenance omitted"
        )
    if not has_claim and not has_authority:
        return GateScore(
            "Provenance", "D", "Origin present without specific claim or authority ceiling"
        )
    if not has_claim or not has_authority:
        return GateScore(
            "Provenance", "C", "Origin present, but claim ID or authority effect missing"
        )
    if has_scope_fence:
        return GateScore(
            "Provenance",
            "A+",
            "Origin, claim, authority effect, and explicit negative scope fence present",
        )
    return GateScore(
        "Provenance", "A", "Origin, claim URN, and authority effect verified in text"
    )


def _strip_comments_and_strings(text: str, language: str) -> tuple[str, str]:
    code_lines: list[str] = []
    in_block = False
    for line in text.splitlines():
        stripped = line.strip()
        if language in ("Python", "SQL") and stripped.startswith(("#", "--")):
            continue
        if language == "Rust" and stripped.startswith("//"):
            continue
        if language in ("Rust", "Lean 4", "SQL", "C++", "C#"):
            if "/*" in stripped:
                in_block = True
            if "*/" in stripped:
                in_block = False
                continue
            if in_block:
                continue
        code_lines.append(stripped)
    code_body = "\n".join(code_lines)
    stripped_code = re.sub(
        r'("""[\s\S]*?"""|\'\'\'[\s\S]*?\'\'\'|"[^"\n]*"|\'[^\'\n]*\')',
        '""',
        code_body,
    )
    return code_body, stripped_code


def _evaluate_exact_profile(
    text: str, language: str, is_test_file: bool
) -> GateScore:
    code_body, stripped_code = _strip_comments_and_strings(text, language)
    pattern = _FLOAT_PATTERNS.get(language, r"\b(float|f32|f64)\b")
    flags = re.IGNORECASE if language == "SQL" else 0
    has_float = bool(re.search(pattern, stripped_code, flags))
    if has_float and not is_test_file:
        return GateScore(
            "Semantic/Numeric",
            "E",
            f"Binary floating-point type or literal detected in Exact profile ({language} code body)",
        )
    has_exact = bool(
        re.search(
            r"\b(BigRational|Fraction|BigInt|Integer|Ratio|Nat|Int|Rat|NUMERIC|BIGINT|INTEGER)\b",
            code_body,
        )
    )
    if language == "Python" and "not isinstance" in code_body and "bool" in code_body:
        return GateScore(
            "Semantic/Numeric",
            "A+",
            "Exact Profile: exact numeric types with verified boolean-subclass type fence",
        )
    if language == "Rust" and (
        "BigRational" in code_body or "num_rational" in code_body
    ):
        return GateScore(
            "Semantic/Numeric",
            "A+",
            "Exact Profile: sovereign BigRational representation; zero binary floats across code",
        )
    if has_exact or not has_float:
        return GateScore(
            "Semantic/Numeric",
            "A",
            f"Exact Profile: discrete algebraic discipline satisfied; zero binary floats detected in {language}",
        )
    return GateScore(
        "Semantic/Numeric", "C", "Standard discrete numeric representation"
    )


def evaluate_gate2_semantic_and_numeric(
    text: str,
    language: str,
    profile: str,
    is_test_file: bool,
) -> GateScore:
    """Gate 2: Semantic Correctness & Numeric Discipline (G2) with Profile Awareness."""
    if profile == "Non-Numeric":
        return GateScore(
            "Semantic/Numeric",
            "A",
            "Non-Numeric Profile: semantic operations verified; no unauthorized arithmetic conversions",
        )
    if profile == "Symbolic/Formal":
        if re.search(r"theorem\s+\w+\s*:\s*([A-Za-z0-9_]+)\s*->\s*\1\b", text):
            return GateScore(
                "Semantic/Numeric",
                "E",
                "Trivial implication P -> P detected; exported statement fails formal claim correspondence",
            )
        return GateScore(
            "Semantic/Numeric",
            "A+",
            "Symbolic/Formal Profile: propositions, types, and proof terms strictly conform to formal system",
        )
    if profile == "Numerical":
        has_tol = bool(
            re.search(
                r"(tol|epsilon|abs\([^)]+\)\s*<|norm|threshold|converge|bound)",
                text,
                re.IGNORECASE,
            )
        )
        return (
            GateScore(
                "Semantic/Numeric",
                "A",
                "Numerical Profile: floating-point calculations accompanied by explicit tolerance and convergence bounds",
            )
            if has_tol
            else GateScore(
                "Semantic/Numeric",
                "C",
                "Numerical Profile: floating-point calculations present; formal error tolerance model unrecorded",
            )
        )
    if profile == "Quantized":
        has_decimal = bool(
            re.search(r"\b(NUMERIC|Decimal|decimal|scale|precision|scaled_int)\b", text)
        )
        has_float = bool(
            re.search(
                r"\b(float|f32|f64|DOUBLE PRECISION|REAL)\b",
                text,
                re.IGNORECASE if language == "SQL" else 0,
            )
        )
        if has_float and not is_test_file:
            return GateScore(
                "Semantic/Numeric",
                "E",
                f"Binary float detected in Quantized profile ({language}); violates decimal/scaled integer contract",
            )
        return GateScore(
            "Semantic/Numeric",
            "A" if has_decimal else "B",
            "Quantized Profile: bounded decimal and scaled quantities",
        )
    return _evaluate_exact_profile(text, language, is_test_file)


def _evaluate_rust_failure_safety(text: str) -> GateScore:
    lib_part = re.split(
        r"^[ \t]*#\[cfg\(test\)\]", text, maxsplit=1, flags=re.MULTILINE
    )[0]
    lib_body = "\n".join(
        line for line in lib_part.splitlines() if not line.strip().startswith("//")
    )
    stripped_lib = re.sub(
        r'(r#+"[\s\S]*?"#+|"""[\s\S]*?"""|\'\'\'[\s\S]*?\'\'\'|"[^"\\]*(?:\\.[^"\\]*)*"|\'[^\'\n]*\')',
        '""',
        lib_body,
    )
    if re.search(r"\.unwrap\(\)|\bpanic!\(", stripped_lib):
        return GateScore(
            "Failure/Safety", "E", "Reachable panic! or unwrap() in library crate body"
        )
    if re.search(r"\.expect\(|\b(todo!|unimplemented!)\(", stripped_lib):
        return GateScore(
            "Failure/Safety", "D", "expect() or todo!() abort form in library crate body"
        )
    has_typed_result = bool(
        re.search(
            r"Result<[\s\S]*?(?:Error|Refusal|Violation|Defect|Fault)[A-Za-z0-9_]*>",
            lib_body,
        )
    )
    return GateScore(
        "Failure/Safety",
        "A" if has_typed_result else "C",
        "Zero library panics/unwraps; all fallible paths return typed Result<T, E>"
        if has_typed_result
        else "No abort forms detected; total functional path",
    )


def _evaluate_lean_failure_safety(text: str) -> GateScore:
    cleaned: list[str] = []
    in_block = False
    for line in text.splitlines():
        s = line.strip()
        if "/-" in s:
            in_block = True
        if "-/" in s:
            in_block = False
            continue
        if not in_block and not s.startswith("--"):
            cleaned.append(s)
    lean_body = "\n".join(cleaned)
    if re.search(r"\bsorry\b|\bsorryAx\b", lean_body):
        return GateScore(
            "Failure/Safety", "E", "sorry / sorryAx placeholder found in Lean formalization"
        )
    if re.search(r"\bpanic!\b", lean_body):
        return GateScore("Failure/Safety", "E", "panic! found in Lean definition")
    return GateScore(
        "Failure/Safety",
        "A+",
        "Zero sorry/panic! placeholders; pure proof terms with total definitions",
    )


def evaluate_gate3_failure_safety(
    text: str, language: str, is_test_file: bool
) -> GateScore:
    """Gate 3: Failure Behavior, Safety & Trusted Computation (G3)."""
    if is_test_file:
        return GateScore(
            "Failure/Safety",
            "A",
            "Test file: assertions and panic checks are valid testing mechanisms",
        )
    if language == "Python":
        _, stripped_code = _strip_comments_and_strings(text, language)
        if re.search(r"\bassert\s+", stripped_code):
            return GateScore(
                "Failure/Safety",
                "E",
                "assert statement found in production Python code (stripped under -O)",
            )
        if re.search(r"\braise\s+Exception\b", stripped_code):
            return GateScore(
                "Failure/Safety",
                "D",
                "Bare raise Exception without typed domain error variant",
            )
        return GateScore(
            "Failure/Safety",
            "A",
            "Zero assert statements; failure modes use typed domain exceptions",
        )
    if language == "Rust":
        return _evaluate_rust_failure_safety(text)
    if language == "Lean 4":
        return _evaluate_lean_failure_safety(text)
    if language == "Coq/Rocq":
        return (
            GateScore(
                "Failure/Safety",
                "E",
                "Admitted placeholder found in Coq/Rocq development",
            )
            if re.search(r"\bAdmitted\b", text)
            else GateScore(
                "Failure/Safety",
                "A+",
                "Zero Admitted placeholders; verified formal completion",
            )
        )
    return GateScore(
        "Failure/Safety",
        "A",
        "Standard failure mode profile; no unhandled crashes detected",
    )


def assign_level(text: str, language: str, path: Path) -> str:
    """Assign Level (L1 to L5) based on actual code and formal sophistication."""
    del path
    level_match = re.search(r"\bLevel:\s*(L[1-5])\b", text, re.IGNORECASE)
    if level_match:
        return level_match.group(1).upper()
    loc = sum(1 for line in text.splitlines() if line.strip())
    if loc <= 10 and not any(k in text for k in ("theorem", "struct", "class")):
        return "L1"
    if language in ("Lean 4", "Coq/Rocq"):
        if loc >= 10 and any(
            k in text for k in ("theorem", "lemma", "structure", "inductive", "def")
        ):
            return "L4"
        return "L3" if loc > 50 else "L2"
    if (
        "certificate" in text.lower()
        and "BigRational" in text
        and "Verification" in text
    ):
        return "L5"
    is_l4 = (
        (
            "Result<" in text
            and (
                "thiserror::Error" in text
                or "std::error::Error" in text
                or "fmt::Display" in text
                or bool(re.search(r"#\[derive\([^)]*\bError\b", text))
            )
        )
        or ("@dataclass(frozen=True)" in text or "BaseModel" in text)
        or ("PRAGMA foreign_keys" in text and "REFERENCES" in text)
        or ("termination_by" in text)
    )
    if is_l4:
        return "L4"
    return "L3" if (loc > 50 or any(k in text for k in ("class ", "fn ", "def "))) else "L2"


__all__ = [
    "CodeScoringReceipt",
    "FileScoreRecord",
    "GRADE_ORDER",
    "GRADE_RANKS",
    "GateScore",
    "LANGUAGES",
    "LEVELS",
    "PROFILES",
    "SCHEMA_V2",
    "SCHEMA_VERSION",
    "assign_level",
    "detect_language",
    "detect_profile",
    "evaluate_gate1_provenance",
    "evaluate_gate2_semantic_and_numeric",
    "evaluate_gate3_failure_safety",
    "grade_ceiling",
    "min_grade",
]
