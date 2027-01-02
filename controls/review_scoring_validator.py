"""Deterministic fail-closed validator for ReviewScoringRecordV0.

Loads the canonical Draft 2020-12 JSON Schema directly from ``REVIEWING.md`` so
the validator cannot silently drift from the specification, then applies the
semantic invariants from Section 15.2 of ``REVIEWING.md``.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from jsonschema import Draft202012Validator, FormatChecker

GRADE_ORDER: dict[str, int] = {
    "E": 0,
    "D": 1,
    "C": 2,
    "B": 3,
    "A": 4,
    "A+": 5,
}
ORDER_TO_GRADE: dict[int, str] = {rank: grade for grade, rank in GRADE_ORDER.items()}
SUBJECT_KEYS: tuple[str, ...] = (
    "implementation_assessment",
    "verification_system_assessment",
    "review_assessment",
)
GATE_KEYS: tuple[str, ...] = ("G1", "G2", "G3", "G4", "G5")


@dataclass(frozen=True)
class ValidationReport:
    """Deterministic validation outcome for a single ReviewScoringRecordV0."""

    status: str
    errors: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "error_count": len(self.errors),
            "errors": list(self.errors),
        }


def _is_strict_int(value: Any) -> bool:
    return type(value) is int


def extract_review_schema_from_markdown(reviewing_md_path: Path) -> dict[str, Any]:
    """Extract the canonical Draft 2020-12 ReviewScoringRecordV0 schema from REVIEWING.md."""
    text = reviewing_md_path.read_text(encoding="utf-8")
    blocks = re.findall(r"```json\s*\n(.*?)\n```", text, re.S)
    for block in blocks:
        candidate = json.loads(block)
        if isinstance(candidate, dict) and candidate.get("title") == "ReviewScoringRecordV0":
            Draft202012Validator.check_schema(candidate)
            return candidate
    raise ValueError(f"ReviewScoringRecordV0 JSON Schema not found in {reviewing_md_path}")


def _validate_subject_assessment(key: str, assessment: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    gates = assessment["gates"]
    gate_values = [gates[g] for g in GATE_KEYS]
    non_null = [g for g in gate_values if g is not None]
    has_null = any(g is None for g in gate_values) or assessment["capability_level"] is None
    has_e = any(g == "E" for g in non_null)
    expected_ceiling = ORDER_TO_GRADE[min(GRADE_ORDER[g] for g in non_null)] if non_null else None

    if has_e:
        if assessment["grade_ceiling"] != "E":
            errors.append(
                f"{key}: established E gate requires grade_ceiling == 'E', "
                f"got {assessment['grade_ceiling']!r}"
            )
        if assessment["established_failure_ceiling"] != "E":
            errors.append(
                f"{key}: established E gate requires established_failure_ceiling == 'E', "
                f"got {assessment['established_failure_ceiling']!r}"
            )
    elif assessment["established_failure_ceiling"] is not None:
        errors.append(
            f"{key}: no assessed E gate, so established_failure_ceiling must be null, "
            f"got {assessment['established_failure_ceiling']!r}"
        )

    if has_null:
        if assessment["is_complete"]:
            errors.append(f"{key}: incomplete gates or null capability_level requires is_complete == false")
        if assessment["composite_grade"] is not None:
            errors.append(
                f"{key}: incomplete assessment must have composite_grade == null, "
                f"got {assessment['composite_grade']!r}"
            )
        if assessment["score_token"] is not None:
            errors.append(
                f"{key}: incomplete assessment must have score_token == null, "
                f"got {assessment['score_token']!r}"
            )
    else:
        if not assessment["is_complete"]:
            errors.append(f"{key}: all gates and capability_level present requires is_complete == true")
        if assessment["composite_grade"] != expected_ceiling:
            errors.append(
                f"{key}: composite_grade {assessment['composite_grade']!r} != "
                f"min(gates) {expected_ceiling!r}"
            )
        if assessment["grade_ceiling"] != expected_ceiling:
            errors.append(
                f"{key}: grade_ceiling {assessment['grade_ceiling']!r} != "
                f"min(gates) {expected_ceiling!r}"
            )
        expected_token = f"{assessment['capability_level']}{expected_ceiling}"
        if assessment["score_token"] != expected_token:
            errors.append(
                f"{key}: score_token {assessment['score_token']!r} != {expected_token!r}"
            )

    return errors


def _validate_test_accounting(test_accounting: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    for field_name, value in test_accounting.items():
        if not _is_strict_int(value):
            errors.append(f"test_accounting.{field_name}: must be strict int (not bool)")
            return errors

    executed = test_accounting["executed"]
    passed = test_accounting["passed"]
    failed = test_accounting["failed"]
    inconclusive = test_accounting["inconclusive"]
    discovered = test_accounting["discovered"]
    skipped = test_accounting["skipped"]
    reproduced = test_accounting["independently_reproduced"]

    if executed != passed + failed + inconclusive:
        errors.append(
            f"test_accounting: executed ({executed}) != "
            f"passed + failed + inconclusive ({passed + failed + inconclusive})"
        )
    if discovered < executed + skipped:
        errors.append(
            f"test_accounting: discovered ({discovered}) < "
            f"executed + skipped ({executed + skipped})"
        )
    if reproduced > executed:
        errors.append(
            f"test_accounting: independently_reproduced ({reproduced}) > executed ({executed})"
        )
    return errors


def _validate_mutation_accounting(
    mutation_accounting: dict[str, Any],
    verification_assessment: dict[str, Any],
) -> list[str]:
    errors: list[str] = []
    int_fields = (
        "generated",
        "killed",
        "survived",
        "demonstrably_equivalent",
        "invalid",
        "inconclusive",
        "unrun",
        "critical_mutants_survived",
        "critical_mutants_unresolved",
    )
    for field_name in int_fields:
        if not _is_strict_int(mutation_accounting[field_name]):
            errors.append(f"mutation_accounting.{field_name}: must be strict int (not bool)")
            return errors

    ratio = mutation_accounting["conservative_ratio"]
    if type(ratio) is bool:
        errors.append("mutation_accounting.conservative_ratio: must be number or null (not bool)")
        return errors

    sum_outcomes = (
        mutation_accounting["killed"]
        + mutation_accounting["survived"]
        + mutation_accounting["demonstrably_equivalent"]
        + mutation_accounting["invalid"]
        + mutation_accounting["inconclusive"]
        + mutation_accounting["unrun"]
    )
    if mutation_accounting["generated"] != sum_outcomes:
        errors.append(
            f"mutation_accounting: generated ({mutation_accounting['generated']}) != "
            f"sum of outcomes ({sum_outcomes})"
        )

    denom = (
        mutation_accounting["killed"]
        + mutation_accounting["survived"]
        + mutation_accounting["inconclusive"]
        + mutation_accounting["unrun"]
    )
    if denom == 0:
        if ratio is not None:
            errors.append(
                f"mutation_accounting: empty eligible denominator requires conservative_ratio == null, "
                f"got {ratio!r}"
            )
    else:
        expected_ratio = mutation_accounting["killed"] / denom
        if ratio is None or abs(ratio - expected_ratio) > 1e-12:
            errors.append(
                f"mutation_accounting: conservative_ratio ({ratio!r}) != "
                f"killed / denom ({expected_ratio:.12g})"
            )

    if mutation_accounting["critical_mutants_survived"] > 0:
        g4 = verification_assessment["gates"]["G4"]
        if g4 not in ("E", None):
            errors.append(
                "mutation_accounting: critical_mutants_survived > 0 requires "
                f"verification_system_assessment.gates.G4 in ('E', null), got {g4!r}"
            )
    return errors


def _validate_unique_ids(items: list[dict[str, Any]], id_key: str, label: str) -> list[str]:
    seen: set[str] = set()
    errors: list[str] = []
    for item in items:
        item_id = item[id_key]
        if item_id in seen:
            errors.append(f"{label}: duplicate {id_key} {item_id!r}")
        seen.add(item_id)
    return errors


def _validate_evidence_files(record: dict[str, Any], repo_root: Path) -> list[str]:
    errors: list[str] = []
    for ref in record["evidence_references"]:
        path_or_uri = ref["path_or_uri"]
        if "://" in path_or_uri:
            continue
        full_path = repo_root / path_or_uri
        if not full_path.is_file():
            errors.append(f"evidence_references[{ref['ref_id']}]: missing file {path_or_uri!r}")
            continue
        expected_sha = ref["sha256"]
        if expected_sha is not None:
            actual_sha = hashlib.sha256(full_path.read_bytes()).hexdigest()
            if actual_sha != expected_sha:
                errors.append(
                    f"evidence_references[{ref['ref_id']}]: sha256 mismatch for {path_or_uri!r} "
                    f"(expected {expected_sha}, got {actual_sha})"
                )
    return errors


def validate_record(
    record: Any,
    schema: dict[str, Any],
    *,
    repo_root: Path | None = None,
) -> ValidationReport:
    """Validate a ReviewScoringRecordV0 against schema and Section 15.2 semantics."""
    validator = Draft202012Validator(schema, format_checker=FormatChecker())
    schema_errors = sorted(
        (
            f"schema:{'/'.join(str(p) for p in err.absolute_path) or '<root>'}: {err.message}"
            for err in validator.iter_errors(record)
        )
    )
    if schema_errors:
        return ValidationReport(status="FAIL", errors=tuple(schema_errors))

    errors: list[str] = []
    for key in SUBJECT_KEYS:
        errors.extend(_validate_subject_assessment(key, record[key]))

    if record["review_capability_level"] != record["review_assessment"]["capability_level"]:
        errors.append(
            "review_capability_level mismatch: "
            f"{record['review_capability_level']!r} != "
            f"review_assessment.capability_level {record['review_assessment']['capability_level']!r}"
        )

    errors.extend(_validate_test_accounting(record["test_accounting"]))
    errors.extend(
        _validate_mutation_accounting(
            record["mutation_accounting"],
            record["verification_system_assessment"],
        )
    )
    errors.extend(_validate_unique_ids(record["findings"], "finding_id", "findings"))
    errors.extend(_validate_unique_ids(record["evidence_references"], "ref_id", "evidence_references"))
    errors.extend(
        _validate_unique_ids(record["tool_execution_receipts"], "receipt_id", "tool_execution_receipts")
    )

    all_complete = all(record[key]["is_complete"] for key in SUBJECT_KEYS)
    if record["certification_complete"] and not all_complete:
        errors.append(
            "certification_complete cannot be true while any subject assessment is incomplete"
        )

    if repo_root is not None:
        errors.extend(_validate_evidence_files(record, repo_root))

    if errors:
        return ValidationReport(status="FAIL", errors=tuple(sorted(errors)))
    return ValidationReport(status="PASS", errors=())


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic fail-closed validator for ReviewScoringRecordV0 JSON files."
    )
    parser.add_argument("record", type=Path, help="Path to ReviewScoringRecordV0 JSON file.")
    parser.add_argument(
        "--reviewing-md",
        type=Path,
        default=Path("REVIEWING.md"),
        help="Path to REVIEWING.md containing the canonical JSON Schema (default: REVIEWING.md).",
    )
    parser.add_argument(
        "--check-evidence-root",
        type=Path,
        default=None,
        help="Optional root directory to verify local evidence_references file existence and SHA-256.",
    )
    args = parser.parse_args(argv)

    try:
        schema = extract_review_schema_from_markdown(args.reviewing_md)
        record = json.loads(args.record.read_text(encoding="utf-8"))
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        report = ValidationReport(status="FAIL", errors=(f"load_error: {exc}",))
        print(json.dumps(report.to_dict(), indent=2, sort_keys=True))
        return 1

    report = validate_record(record, schema, repo_root=args.check_evidence_root)
    print(json.dumps(report.to_dict(), indent=2, sort_keys=True))
    return 0 if report.status == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
