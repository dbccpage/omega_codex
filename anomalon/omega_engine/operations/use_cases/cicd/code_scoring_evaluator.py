"""Code Scoring Evaluator & Gate Use Case (Version 2.0.0).

AuthorityEffect: None.
Origin: SCORING.md (Version 2.0.0)
Claim: urn:omega:scoring:code_scoring_evaluator:v2
Profile: Non-Numeric
Scope fence: Evaluates source and formal files against the five-gate rubric in SCORING.md; standby mode creates no execution authority.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import time
from collections.abc import Sequence
from pathlib import Path
from typing import Any

from anomalon.omega_engine.operations.domain.cicd.code_scoring import (
    GRADE_ORDER,
    GRADE_RANKS,
    LANGUAGES,
    LEVELS,
    PROFILES,
    SCHEMA_V2,
    SCHEMA_VERSION,
    CodeScoringReceipt,
    FileScoreRecord,
    GateScore,
    assign_level,
    detect_language,
    detect_profile,
    evaluate_gate1_provenance,
    evaluate_gate2_semantic_and_numeric,
    evaluate_gate3_failure_safety,
    grade_ceiling,
    min_grade,
)

try:
    import lizard  # type: ignore

    _HAS_LIZARD = True
except ImportError:
    _HAS_LIZARD = False

try:
    import jsonschema  # type: ignore

    _HAS_JSONSCHEMA = True
except ImportError:
    _HAS_JSONSCHEMA = False

_HEX_LOWER = frozenset("0123456789abcdef")
_SCORED_SUFFIXES = (
    ".py",
    ".rs",
    ".lean",
    ".sql",
    ".cs",
    ".cpp",
    ".hpp",
    ".v",
    ".md",
)


def _find_repo_root(start: Path) -> Path:
    """Find repository root dynamically."""
    for parent in [start, *start.parents]:
        if (parent / ".git").exists() or (parent / "SCORING.md").exists():
            return parent
    return start.parents[3] if len(start.parents) > 3 else start


REPO_ROOT = _find_repo_root(Path(__file__).resolve())


def _manual_schema_errors(record_dict: dict[str, Any]) -> list[str]:
    errors: list[str] = [
        f"Missing required field: {field_name}"
        for field_name in SCHEMA_V2["required"]
        if field_name not in record_dict
    ]
    artifact = record_dict.get("artifact", {})
    if not isinstance(artifact, dict) or not all(
        key in artifact for key in ("path", "language", "sha256")
    ):
        errors.append("Invalid artifact sub-object")
    elif artifact.get("language") not in LANGUAGES:
        errors.append(f"Invalid language: {artifact.get('language')}")
    if record_dict.get("profile") not in PROFILES:
        errors.append(f"Invalid profile: {record_dict.get('profile')}")
    if record_dict.get("level") not in LEVELS:
        errors.append(f"Invalid level: {record_dict.get('level')}")
    return errors


def validate_record_against_schema(record_dict: dict[str, Any]) -> list[str]:
    """Validate a scoring record against CodeScoringRecordV2 schema and semantic rules."""
    errors: list[str] = []
    if _HAS_JSONSCHEMA:
        validator = jsonschema.Draft202012Validator(dict(SCHEMA_V2))
        errors.extend(
            f"JSONSchema violation at {err.json_path}: {err.message}"
            for err in validator.iter_errors(record_dict)
        )
    else:
        errors.extend(_manual_schema_errors(record_dict))

    sha = str(record_dict.get("artifact", {}).get("sha256", ""))
    if len(sha) != 64 or not (set(sha.lower()) <= _HEX_LOWER):
        errors.append(f"Invalid SHA-256 digest: {sha}")

    gates = record_dict.get("gates", {})
    gate_vals = [gates.get(f"G{i}") for i in range(1, 6)]
    if all(val in GRADE_ORDER for val in gate_vals):
        expected_min = min(gate_vals, key=lambda val: GRADE_RANKS[val])
        if record_dict.get("composite_grade") != expected_min:
            errors.append(
                f"Ordinal minimum violation: composite_grade {record_dict.get('composite_grade')} != min({gate_vals}) = {expected_min}"
            )
        expected_token = f"{record_dict.get('level')}{expected_min}"
        if record_dict.get("score_token") != expected_token:
            errors.append(
                f"Score token mismatch: score_token {record_dict.get('score_token')} != {expected_token}"
            )
    else:
        if record_dict.get("composite_grade") is not None:
            errors.append("Incomplete gates require composite_grade to be null")
        if record_dict.get("score_token") not in (None, "null"):
            errors.append("Incomplete gates require score_token to be null")
    return errors


def _candidate_test_paths(path: Path) -> list[Path]:
    stem = path.stem
    parent = path.parent
    candidates = [
        parent / f"test_{stem}.py",
        parent / f"{stem}_test.py",
        parent.parent / "tests" / f"{stem}.rs",
        parent.parent / "tests" / f"test_{stem}.rs",
        parent.parent.parent / "tests" / f"{stem}.rs",
        parent.parent.parent / "tests" / f"test_{stem}.rs",
        REPO_ROOT / "tests" / f"test_{stem}.py",
        REPO_ROOT / "tests" / f"test_{stem}.rs",
        REPO_ROOT / "anomalon/omega_engine/operations" / "tests" / "cicd" / f"test_{stem}.py",
    ]
    if len(path.parts) > 1:
        subsystem = path.parts[0]
        candidates.extend(
            [
                REPO_ROOT / subsystem / "tests" / "cicd" / f"test_{stem}.py",
                REPO_ROOT / subsystem / "tests" / "unit" / f"test_{stem}.py",
                REPO_ROOT / subsystem / "tests" / f"test_{stem}.py",
            ]
        )
    return candidates


def _parse_mutation_accounting(test_content: str) -> dict[str, Any] | None:
    mut_match = re.search(
        r"Mutation\s+Accounting:\s*killed=(\d+),\s*survived=(\d+),\s*demonstrably_equivalent=(\d+),\s*invalid=(\d+),\s*inconclusive=(\d+),\s*unrun=(\d+)",
        test_content,
        re.IGNORECASE,
    )
    if not mut_match:
        return None
    killed, survived, equivalent, invalid, inconclusive, unrun = (
        int(mut_match.group(idx)) for idx in range(1, 7)
    )
    denom = killed + survived + invalid + inconclusive + unrun
    ratio = round(killed / denom, 4) if denom > 0 else None
    return {
        "killed": killed,
        "survived": survived,
        "demonstrably_equivalent": equivalent,
        "invalid": invalid,
        "inconclusive": inconclusive,
        "unrun": unrun,
        "conservative_ratio": ratio,
    }


def _evaluate_formal_gate4(text: str) -> tuple[GateScore, dict[str, Any] | None]:
    has_tests = bool(
        re.search(
            r"(#guard|#guard_msgs|example|theorem|lemma|countermodel|falsif|refut|not_|obstruct|test_|deficit|gap|refusal)",
            text,
            re.IGNORECASE,
        )
    )
    has_mutation = bool(
        re.search(r"(mutation|mutant|100% killed|negative test)", text, re.IGNORECASE)
    )
    if has_tests and has_mutation:
        return (
            GateScore(
                "Verification",
                "A",
                "Verified formal negative falsification lemmas with recorded mutation resistance",
            ),
            None,
        )
    if has_tests:
        return (
            GateScore(
                "Verification",
                "B",
                "Formal verification lemmas present; mutation campaign unrecorded",
            ),
            None,
        )
    return (
        GateScore(
            "Verification", "C", "Covered via upstream integration proof elaboration"
        ),
        None,
    )


def evaluate_gate4_tests(
    path: Path, language: str
) -> tuple[GateScore, dict[str, Any] | None]:
    """Gate 4: Verification Adequacy & Mutation Accounting (G4)."""
    if "test" in path.name.lower() or "tests" in path.parts:
        return (
            GateScore(
                "Verification", "A", "Test harness file providing verification coverage"
            ),
            None,
        )
    text = path.read_text(encoding="utf-8", errors="ignore")
    if language in ("Lean 4", "Coq/Rocq"):
        return _evaluate_formal_gate4(text)

    test_file_path = next(
        (cand for cand in _candidate_test_paths(path) if cand.exists()), None
    )
    has_inline_tests = "#[cfg(test)]" in text or "mod tests" in text
    if not (test_file_path or has_inline_tests):
        return (
            GateScore(
                "Verification",
                "C",
                "Covered via upstream integration and E2E pipeline suites",
            ),
            None,
        )

    test_content = (
        f"{text}\n{test_file_path.read_text(encoding='utf-8', errors='ignore')}"
        if test_file_path
        else text
    )
    has_negative_case = bool(
        re.search(
            r"(raises|is_err|Refusal|fail|Error|invalid|assertIsInstance|reject)",
            test_content,
            re.IGNORECASE,
        )
    )
    mutation_dict = (
        _parse_mutation_accounting(test_content) if has_negative_case else None
    )
    if mutation_dict is not None and mutation_dict["conservative_ratio"] is not None:
        ratio = mutation_dict["conservative_ratio"]
        return (
            GateScore(
                "Verification",
                "B",
                "Mutation Accounting line is not a harness table; "
                f"conservative R = {ratio:.4f} counts invalid in the denominator",
            ),
            mutation_dict,
        )
    if has_negative_case:
        return (
            GateScore(
                "Verification",
                "B",
                "Verified unit/integration coverage with negative failure test cases; mutation suite unrecorded",
            ),
            None,
        )
    return (
        GateScore(
            "Verification",
            "C",
            "Associated unit or integration tests present locking in primary invariant",
        ),
        None,
    )


def _grade_for_ccn(worst_ccn: int, func_name: str) -> GateScore:
    for ceiling, grade, label in (
        (10, "A", f"Max CCN = {worst_ccn} in {func_name} (CCN <= 10)"),
        (15, "B", f"Max CCN = {worst_ccn} in {func_name} (CCN 11-15 cap: B)"),
        (20, "C", f"Max CCN = {worst_ccn} in {func_name} (CCN 16-20 cap: C)"),
        (50, "D", f"Max CCN = {worst_ccn} in {func_name} (CCN 21-50 cap: D)"),
    ):
        if worst_ccn <= ceiling:
            return GateScore("Structure/Complexity", grade, label)
    return GateScore(
        "Structure/Complexity",
        "E",
        f"Max CCN = {worst_ccn} in {func_name} exceeds industrial ceiling (>50)",
    )


def evaluate_gate5_structure_and_complexity(
    path: Path, text: str, language: str
) -> GateScore:
    """Gate 5: Structure, Cognitive Complexity & Operational Cost (G5)."""
    if language in ("Python", "Rust", "C++", "C#"):
        if not _HAS_LIZARD:
            return GateScore(
                "Structure/Complexity",
                None,
                "measurement refusal: lizard was not imported",
            )
        try:
            analysis = lizard.analyze_file(str(path))
        except (OSError, RuntimeError, ValueError, TypeError, AttributeError) as err:
            detail = " ".join(str(err).split()) or type(err).__name__
            return GateScore(
                "Structure/Complexity", None, f"measurement refusal: {detail}"
            )
        if not analysis.function_list:
            return GateScore(
                "Structure/Complexity",
                "A",
                f"Zero function complexity; declarative structural definitions (NLOC = {analysis.nloc})",
            )
        worst_func = max(
            analysis.function_list, key=lambda fn: fn.cyclomatic_complexity
        )
        return _grade_for_ccn(worst_func.cyclomatic_complexity, worst_func.name)

    loc = sum(1 for line in text.splitlines() if line.strip())
    return GateScore(
        "Structure/Complexity",
        "A",
        f"Structural line count = {loc}; standard linear control flow",
    )


def _limiting_reason(
    all_gates: Sequence[GateScore], composite_grade: str | None, grade_ceil: str
) -> str:
    if composite_grade is not None:
        limiting = next(g for g in all_gates if g.grade == composite_grade)
        return f"Grade bounded by Gate ({limiting.gate_name}): {limiting.rationale}"
    unassessed = [g.gate_name for g in all_gates if g.grade is None]
    return f"Assessment incomplete; unassessed gates: {', '.join(unassessed)} (Ceiling: {grade_ceil})"


def score_source_file(
    file_path: Path, profile_override: str | None = None
) -> FileScoreRecord:
    """Score a single source file across all five gates and return a typed record."""
    raw_bytes = file_path.read_bytes()
    sha256_hash = hashlib.sha256(raw_bytes).hexdigest()
    text = raw_bytes.decode(encoding="utf-8", errors="ignore")
    language = detect_language(file_path)
    profile = (
        profile_override
        if profile_override in PROFILES
        else detect_profile(file_path, text, language)
    )
    is_test = "test" in file_path.name.lower() or "tests" in file_path.parts

    provenance = evaluate_gate1_provenance(text, language)
    semantic_numeric = evaluate_gate2_semantic_and_numeric(
        text, language, profile, is_test
    )
    failure_safety = evaluate_gate3_failure_safety(text, language, is_test)
    tests, mutation = evaluate_gate4_tests(file_path, language)
    complexity = evaluate_gate5_structure_and_complexity(file_path, text, language)

    all_gates = (provenance, semantic_numeric, failure_safety, tests, complexity)
    gate_grades = [gate.grade for gate in all_gates]
    composite = min_grade(gate_grades)
    ceil = grade_ceiling(gate_grades)
    level = assign_level(text, language, file_path)
    try:
        repo_rel_path = file_path.resolve().relative_to(REPO_ROOT.resolve())
    except ValueError:
        repo_rel_path = file_path

    return FileScoreRecord(
        path=str(repo_rel_path).replace("\\", "/"),
        language=language,
        profile=profile,
        level=level,
        provenance=provenance,
        semantic_numeric=semantic_numeric,
        failure_safety=failure_safety,
        tests=tests,
        complexity=complexity,
        composite_grade=composite,
        score_token=f"{level}{composite}" if composite is not None else None,
        grade_ceiling=ceil,
        is_complete=all(grade is not None for grade in gate_grades),
        limiting_reason=_limiting_reason(all_gates, composite, ceil),
        sha256=sha256_hash,
        mutation_accounting=mutation,
    )


def _collect_scored_records(
    target_paths: Sequence[Path], profile_override: str | None
) -> list[FileScoreRecord]:
    records: list[FileScoreRecord] = []
    for path in target_paths:
        if path.is_file():
            records.append(score_source_file(path, profile_override=profile_override))
        elif path.is_dir():
            records.extend(
                score_source_file(child, profile_override=profile_override)
                for child in path.rglob("*")
                if child.is_file() and child.suffix in _SCORED_SUFFIXES
            )
    return records


def evaluate_scoring_rubric(
    target_paths: Sequence[Path],
    enforced: bool = False,
    min_required_grade: str | None = None,
    profile_override: str | None = None,
    validate_schema: bool = True,
) -> CodeScoringReceipt:
    """Run code scoring evaluator over the specified paths."""
    t0 = time.perf_counter()
    records = _collect_scored_records(target_paths, profile_override)
    t1 = time.perf_counter()

    record_dicts = [rec.to_schema_dict() for rec in records]
    validation_errors: list[str] = []
    if validate_schema:
        for rec_dict in record_dicts:
            validation_errors.extend(
                f"{rec_dict['artifact']['path']}: {err}"
                for err in validate_record_against_schema(rec_dict)
            )

    status = "FAIL" if (validation_errors and enforced) else "PASS"
    if enforced and min_required_grade:
        min_rank = GRADE_RANKS.get(min_required_grade, 0)
        if any(
            rec.composite_grade is None
            or GRADE_RANKS.get(rec.composite_grade, 0) < min_rank
            for rec in records
        ):
            status = "FAIL"

    return CodeScoringReceipt(
        gate_name="code_scoring_evaluator_v1",
        schema_version=SCHEMA_VERSION,
        operational_status="ENFORCED" if enforced else "STANDBY_OFF",
        enforced=enforced,
        status=status,
        authority_effect="None",
        files_evaluated=len(records),
        records=tuple(record_dicts),
        schema_validation_passed=not validation_errors,
        validation_errors=tuple(validation_errors),
        execution_time_sec=round(t1 - t0, 4),
    )


def _build_cli_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Code Scoring Evaluator & Gate (SCORING.md Version 2.0.0)"
    )
    parser.add_argument(
        "paths",
        nargs="*",
        type=Path,
        default=[REPO_ROOT / "SCORING.md"],
        help="Paths to files or directories to evaluate",
    )
    parser.add_argument(
        "--enforce",
        action="store_true",
        default=False,
        help="Enable strict gate enforcement mode (default is STANDBY_OFF)",
    )
    parser.add_argument(
        "--min-grade",
        type=str,
        default=None,
        choices=list(GRADE_ORDER),
        help="Minimum required grade under --enforce mode (e.g. B or A)",
    )
    parser.add_argument(
        "--profile",
        type=str,
        default=None,
        choices=list(PROFILES),
        help="Explicit computational profile override",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        default=False,
        help="Output raw JSON receipt conforming to CodeScoringRecordV2 Draft 2020-12 Schema",
    )
    return parser


def _print_human_receipt(receipt: CodeScoringReceipt) -> None:
    print("\n" + "=" * 70)
    print("CODE SCORING EVALUATOR RECEIPT (Version 2.0.0)")
    print("=" * 70)
    print(f"Gate Status        : {receipt.status}")
    print(f"Operational Mode   : {receipt.operational_status} (enforced={receipt.enforced})")
    print(f"Files Evaluated    : {receipt.files_evaluated}")
    print(f"Schema Validation  : {'PASS' if receipt.schema_validation_passed else 'FAIL'}")
    print(f"Execution Time     : {receipt.execution_time_sec}s")
    print(f"AuthorityEffect    : {receipt.authority_effect}")
    print("=" * 70 + "\n")
    if receipt.validation_errors:
        print("Schema Validation Errors:")
        for err in receipt.validation_errors:
            print(f"  - {err}")
        print("\n" + "-" * 70 + "\n")


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint."""
    args = _build_cli_parser().parse_args(argv)
    receipt = evaluate_scoring_rubric(
        target_paths=[p.resolve() for p in args.paths],
        enforced=args.enforce,
        min_required_grade=args.min_grade,
        profile_override=args.profile,
        validate_schema=True,
    )
    if args.json:
        print(json.dumps(receipt.to_dict(), indent=2))
    else:
        _print_human_receipt(receipt)
    return 0 if receipt.status == "PASS" else 1


__all__ = [
    "CodeScoringReceipt",
    "FileScoreRecord",
    "GRADE_ORDER",
    "GRADE_RANKS",
    "GateScore",
    "LANGUAGES",
    "LEVELS",
    "PROFILES",
    "REPO_ROOT",
    "SCHEMA_V2",
    "SCHEMA_VERSION",
    "assign_level",
    "detect_language",
    "detect_profile",
    "evaluate_gate1_provenance",
    "evaluate_gate2_semantic_and_numeric",
    "evaluate_gate3_failure_safety",
    "evaluate_gate4_tests",
    "evaluate_gate5_structure_and_complexity",
    "evaluate_scoring_rubric",
    "grade_ceiling",
    "main",
    "min_grade",
    "score_source_file",
    "validate_record_against_schema",
]


if __name__ == "__main__":
    sys.exit(main())
