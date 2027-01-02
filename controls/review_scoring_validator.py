"""Deterministic fail-closed validator for ReviewScoringRecordV0.

Loads the canonical Draft 2020-12 JSON Schema directly from ``REVIEWING.md`` so
the validator cannot silently drift from the specification, then applies the
semantic invariants from Section 15.2 of ``REVIEWING.md``.

Corrective pass (PR #2046 post-merge): enforces the grade-ceiling invariant
for incomplete as well as complete assessments (P0-001); requires
verification G4 == "E" when a critical mutant survived (P0-002, stricter
than REVIEWING.md Section 15.2 rule 6, which also permits null -- the
divergence is deliberate and recorded in the corrective PR); rejects
non-finite numbers at JSON decode time and in ``validate_record``
(P0-003); enforces critical-mutant subset accounting (P0-004); reports
schema / semantic / evidence-existence / evidence-integrity check status
separately, with unperformed checks reported as unassessed (P0-005);
rejects duplicate JSON object keys (REV-006); confines evidence paths to
the supplied evidence root (REV-007); reports URI evidence references as
unassessed rather than silently skipping them (REV-008); enforces the
Section 9.1 reviewer-independence grade cap for complete review
assessments (REV-009); checks that ``EV-...`` evidence identifiers cited
in finding evidence text resolve to declared evidence references
(REV-010); records the schema title and digest in every report
(REV-011); converts evidence read failures into structured errors
(REV-012); and refuses an ambiguous schema when REVIEWING.md carries
multiple distinct ReviewScoringRecordV0 schema blocks (REV-013).

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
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

# REVIEWING.md Section 9.1: maximum eligible review G4/G5 grade per
# declared independence_level.
INDEPENDENCE_GRADE_CAPS: dict[str, str] = {
    "SELF_REVIEW": "C",
    "SINGLE_AGENT_ROLE_SEPARATED": "B",
    "INDEPENDENT_DUAL": "A",
    "INDEPENDENT_EXTERNAL_REPLAY": "A+",
}

# Evidence identifiers cited in free text use the EV-... ref_id form
# (e.g. EV-EXAMPLE-001). Only tokens of exactly this shape are treated as
# evidence references by the REV-010 referential-integrity check.
EVIDENCE_ID_PATTERN = re.compile(r"\bEV-[A-Z0-9]+(?:-[A-Z0-9]+)*\b")

CHECK_NAMES: tuple[str, ...] = (
    "schema_validation",
    "semantic_validation",
    "evidence_existence",
    "evidence_integrity",
    "evidence_remote_references",
)


@dataclass(frozen=True)
class ValidationReport:
    """Deterministic validation outcome for a single ReviewScoringRecordV0."""

    status: str
    errors: tuple[str, ...]
    checks: tuple[tuple[str, str], ...] = ()
    schema_title: str | None = None
    schema_sha256: str | None = None

    def to_dict(self) -> dict[str, Any]:
        result: dict[str, Any] = {
            "status": self.status,
            "error_count": len(self.errors),
            "errors": list(self.errors),
            "checks": dict(self.checks),
        }
        if self.schema_sha256 is not None:
            result["schema"] = {
                "title": self.schema_title,
                "sha256": self.schema_sha256,
            }
        return result


def _is_strict_int(value: Any) -> bool:
    return type(value) is int


def _schema_digest(schema: dict[str, Any]) -> str:
    canonical = json.dumps(schema, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def _reject_json_constant(name: str) -> Any:
    raise ValueError(f"non-finite JSON constant {name!r} is not permitted")


def _object_pairs_without_duplicates(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON object key {key!r}")
        obj[key] = value
    return obj


def strict_json_loads(text: str) -> Any:
    """Parse JSON fail-closed: no NaN/Infinity constants, no duplicate keys."""
    return json.loads(
        text,
        parse_constant=_reject_json_constant,
        object_pairs_hook=_object_pairs_without_duplicates,
    )


def extract_review_schema_from_markdown(reviewing_md_path: Path) -> dict[str, Any]:
    """Extract the canonical Draft 2020-12 ReviewScoringRecordV0 schema from REVIEWING.md.

    REV-013: if the document carries multiple ReviewScoringRecordV0 schema
    blocks, they must be identical; distinct candidates are ambiguous and
    are refused rather than silently selecting the first.
    """
    text = reviewing_md_path.read_text(encoding="utf-8")
    blocks = re.findall(r"```json\s*\n(.*?)\n```", text, re.S)
    candidates: list[dict[str, Any]] = []
    for block in blocks:
        candidate = strict_json_loads(block)
        if isinstance(candidate, dict) and candidate.get("title") == "ReviewScoringRecordV0":
            candidates.append(candidate)
    if not candidates:
        raise ValueError(f"ReviewScoringRecordV0 JSON Schema not found in {reviewing_md_path}")
    first = candidates[0]
    for other in candidates[1:]:
        if other != first:
            raise ValueError(
                f"ambiguous ReviewScoringRecordV0 schema in {reviewing_md_path}: "
                f"{len(candidates)} distinct schema blocks found"
            )
    Draft202012Validator.check_schema(first)
    return first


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

    # P0-001: the grade ceiling is the minimum of the assessed (non-null)
    # gates for incomplete as well as complete assessments, and is null
    # exactly when no gate has been assessed.
    if assessment["grade_ceiling"] != expected_ceiling:
        errors.append(
            f"{key}: grade_ceiling {assessment['grade_ceiling']!r} != "
            f"min(assessed gates) {expected_ceiling!r}"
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
        expected_token = f"{assessment['capability_level']}{expected_ceiling}"
        if assessment["score_token"] != expected_token:
            errors.append(
                f"{key}: score_token {assessment['score_token']!r} != {expected_token!r}"
            )

    return errors


def _validate_independence_cap(record: dict[str, Any]) -> list[str]:
    """REV-009: REVIEWING.md Section 9.1 caps review G4/G5 by independence_level.

    Enforced only for complete review assessments: the cap governs the
    maximum eligible *completed* review grade. (The embedded Example 2 in
    REVIEWING.md is SINGLE_AGENT_ROLE_SEPARATED with review G5 == 'A' but
    is incomplete with a null composite; capping incomplete assessments
    would reject that normative example.)
    """
    level = record["independence_level"]
    cap = INDEPENDENCE_GRADE_CAPS.get(level)
    if cap is None:
        return []
    review = record["review_assessment"]
    if not review["is_complete"]:
        return []
    errors: list[str] = []
    for gate in ("G4", "G5"):
        value = review["gates"][gate]
        if value is not None and GRADE_ORDER[value] > GRADE_ORDER[cap]:
            errors.append(
                f"review_assessment: independence_level {level} caps {gate} at "
                f"{cap!r} (REVIEWING.md Section 9.1), got {value!r}"
            )
    return errors


def _nonfinite_number_paths(value: Any, path: str = "record") -> list[str]:
    """P0-003 (programmatic path): locate non-finite floats anywhere in a record."""
    found: list[str] = []
    if isinstance(value, float):
        if not math.isfinite(value):
            found.append(path)
    elif isinstance(value, dict):
        for key, item in value.items():
            found.extend(_nonfinite_number_paths(item, f"{path}.{key}"))
    elif isinstance(value, (list, tuple)):
        for index, item in enumerate(value):
            found.extend(_nonfinite_number_paths(item, f"{path}[{index}]"))
    return found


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
    if type(ratio) is bool or (ratio is not None and not isinstance(ratio, (int, float))):
        errors.append("mutation_accounting.conservative_ratio: must be number or null (not bool)")
        return errors
    # P0-003: a NaN ratio silently satisfies abs(ratio - expected) > 1e-12
    # being False, so finiteness is checked explicitly before any comparison.
    if ratio is not None and not math.isfinite(ratio):
        errors.append(
            f"mutation_accounting.conservative_ratio: must be finite, got {ratio!r}"
        )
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

    # P0-004: critical-mutant counts are subsets of their outcome populations.
    # "Unresolved" is not defined in SCORING.md / REVIEWING.md beyond the
    # field name; the operational definition used here is
    # inconclusive + unrun.
    critical_survived = mutation_accounting["critical_mutants_survived"]
    if not 0 <= critical_survived <= mutation_accounting["survived"]:
        errors.append(
            f"mutation_accounting: critical_mutants_survived ({critical_survived}) must satisfy "
            f"0 <= critical_mutants_survived <= survived ({mutation_accounting['survived']})"
        )
    unresolved_population = mutation_accounting["inconclusive"] + mutation_accounting["unrun"]
    critical_unresolved = mutation_accounting["critical_mutants_unresolved"]
    if not 0 <= critical_unresolved <= unresolved_population:
        errors.append(
            f"mutation_accounting: critical_mutants_unresolved ({critical_unresolved}) must satisfy "
            f"0 <= critical_mutants_unresolved <= inconclusive + unrun ({unresolved_population})"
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

    # P0-002: a surviving critical mutant is established verification
    # failure, not missing evidence: verification G4 must be exactly "E".
    # (Stricter than REVIEWING.md Section 15.2 rule 6, which also permits
    # null; the divergence is deliberate, per the PR #2046 corrective
    # commission, and recorded in the corrective PR body.)
    if mutation_accounting["critical_mutants_survived"] > 0:
        g4 = verification_assessment["gates"]["G4"]
        if g4 != "E":
            errors.append(
                "mutation_accounting: critical_mutants_survived > 0 requires "
                f"verification_system_assessment.gates.G4 == 'E', got {g4!r}"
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


def _validate_evidence_reference_integrity(record: dict[str, Any]) -> list[str]:
    """REV-010: EV-... identifiers cited in finding evidence text must resolve.

    Conservative scope: only the ``counterexample_or_evidence`` free-text
    field of findings is scanned, and only tokens matching the EV-...
    ref_id pattern count as citations. Prose without such a token is
    never flagged.
    """
    declared = {ref["ref_id"] for ref in record["evidence_references"]}
    errors: list[str] = []
    for finding in record["findings"]:
        cited = sorted(set(EVIDENCE_ID_PATTERN.findall(finding["counterexample_or_evidence"])))
        for token in cited:
            if token not in declared:
                errors.append(
                    f"findings[{finding['finding_id']}]: cited evidence reference "
                    f"{token!r} does not resolve to a declared evidence_references ref_id"
                )
    return errors


def _validate_evidence_files(
    record: dict[str, Any], repo_root: Path
) -> tuple[list[str], str, str]:
    """Check local evidence files under ``repo_root``.

    Returns (errors, existence_status, integrity_status). URI references
    are not checked here; the caller reports them as unassessed
    (REV-008). Paths must be confined to the resolved evidence root:
    absolute paths, ``..`` traversal and symlink escapes are refused
    (REV-007). Read failures become structured errors (REV-012).
    """
    errors: list[str] = []
    root = repo_root.resolve()
    integrity_checked = False
    for ref in record["evidence_references"]:
        path_or_uri = ref["path_or_uri"]
        if "://" in path_or_uri:
            continue
        ref_label = f"evidence_references[{ref['ref_id']}]"
        if Path(path_or_uri).is_absolute():
            errors.append(
                f"{ref_label}: evidence path {path_or_uri!r} is absolute; "
                "evidence paths must be relative to the evidence root"
            )
            continue
        resolved = (root / path_or_uri).resolve()
        if resolved != root and root not in resolved.parents:
            errors.append(
                f"{ref_label}: evidence path {path_or_uri!r} escapes the evidence root"
            )
            continue
        try:
            is_file = resolved.is_file()
        except OSError as exc:
            errors.append(f"{ref_label}: evidence file check failed for {path_or_uri!r}: {exc}")
            continue
        if not is_file:
            errors.append(f"{ref_label}: missing file {path_or_uri!r}")
            continue
        expected_sha = ref["sha256"]
        if expected_sha is not None:
            try:
                payload = resolved.read_bytes()
            except OSError as exc:
                errors.append(
                    f"{ref_label}: unreadable evidence file {path_or_uri!r}: {exc}"
                )
                continue
            integrity_checked = True
            actual_sha = hashlib.sha256(payload).hexdigest()
            if actual_sha != expected_sha:
                errors.append(
                    f"{ref_label}: sha256 mismatch for {path_or_uri!r} "
                    f"(expected {expected_sha}, got {actual_sha})"
                )
    integrity_status = "performed" if integrity_checked else "unassessed"
    return errors, "performed", integrity_status


def validate_record(
    record: Any,
    schema: dict[str, Any],
    *,
    repo_root: Path | None = None,
) -> ValidationReport:
    """Validate a ReviewScoringRecordV0 against schema and Section 15.2 semantics."""
    schema_title = schema.get("title") if isinstance(schema, dict) else None
    schema_sha256 = _schema_digest(schema) if isinstance(schema, dict) else None

    def report(status: str, errors: tuple[str, ...], checks: dict[str, str]) -> ValidationReport:
        return ValidationReport(
            status=status,
            errors=errors,
            checks=tuple((name, checks[name]) for name in CHECK_NAMES),
            schema_title=schema_title,
            schema_sha256=schema_sha256,
        )

    validator = Draft202012Validator(schema, format_checker=FormatChecker())
    schema_errors = sorted(
        (
            f"schema:{'/'.join(str(p) for p in err.absolute_path) or '<root>'}: {err.message}"
            for err in validator.iter_errors(record)
        )
    )
    if schema_errors:
        return report(
            "FAIL",
            tuple(schema_errors),
            {
                "schema_validation": "failed",
                "semantic_validation": "unassessed",
                "evidence_existence": "unassessed",
                "evidence_integrity": "unassessed",
                "evidence_remote_references": "unassessed",
            },
        )

    errors: list[str] = []
    for path in _nonfinite_number_paths(record):
        errors.append(f"{path}: non-finite number is not permitted")

    for key in SUBJECT_KEYS:
        errors.extend(_validate_subject_assessment(key, record[key]))

    if record["review_capability_level"] != record["review_assessment"]["capability_level"]:
        errors.append(
            "review_capability_level mismatch: "
            f"{record['review_capability_level']!r} != "
            f"review_assessment.capability_level {record['review_assessment']['capability_level']!r}"
        )

    errors.extend(_validate_independence_cap(record))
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
    errors.extend(_validate_evidence_reference_integrity(record))

    all_complete = all(record[key]["is_complete"] for key in SUBJECT_KEYS)
    if record["certification_complete"] and not all_complete:
        errors.append(
            "certification_complete cannot be true while any subject assessment is incomplete"
        )

    has_remote_refs = any("://" in ref["path_or_uri"] for ref in record["evidence_references"])
    if repo_root is not None:
        evidence_errors, existence_status, integrity_status = _validate_evidence_files(
            record, repo_root
        )
        errors.extend(evidence_errors)
    else:
        existence_status = "unassessed"
        integrity_status = "unassessed"
    checks = {
        "schema_validation": "performed",
        "semantic_validation": "performed",
        "evidence_existence": existence_status,
        "evidence_integrity": integrity_status,
        # REV-008: remote (URI) evidence is never verified by this
        # validator; report it explicitly instead of skipping silently.
        "evidence_remote_references": "unassessed" if has_remote_refs else "performed",
    }

    if errors:
        return report("FAIL", tuple(sorted(errors)), checks)
    return report("PASS", (), checks)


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

    schema: dict[str, Any] | None = None
    try:
        schema = extract_review_schema_from_markdown(args.reviewing_md)
        record = strict_json_loads(args.record.read_text(encoding="utf-8"))
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        report = ValidationReport(
            status="FAIL",
            errors=(f"load_error: {exc}",),
            checks=tuple((name, "unassessed") for name in CHECK_NAMES),
            schema_title=schema.get("title") if isinstance(schema, dict) else None,
            schema_sha256=_schema_digest(schema) if isinstance(schema, dict) else None,
        )
        print(json.dumps(report.to_dict(), indent=2, sort_keys=True))
        return 1

    report = validate_record(record, schema, repo_root=args.check_evidence_root)
    print(json.dumps(report.to_dict(), indent=2, sort_keys=True))
    return 0 if report.status == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
