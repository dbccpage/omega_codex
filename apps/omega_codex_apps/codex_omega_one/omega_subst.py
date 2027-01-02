"""Check substitution along a witnessed renaming on an OmegaOne edge and localize failures."""

import json
import sys

from omegaone import accepts, unique_fields
from omega_paths import compare as compare_paths


ALLOWED_FIELDS = {"sheets", "reading", "left", "right", "renaming"}
REQUIRED_FIELDS = {"sheets", "left", "right", "renaming"}


def is_nat(value):
    return type(value) is int and value >= 0


def is_target_atom(value):
    if type(value) is int:
        return value >= 0
    return type(value) is str and len(value) > 0


def parse_nat_key(key):
    if type(key) is not str or not key.isdigit():
        return None
    if len(key) > 1 and key.startswith("0"):
        return None
    return int(key)


def valid_renaming_table(table):
    if not isinstance(table, dict):
        return None
    parsed = {}
    for raw_key, value in table.items():
        nat_key = parse_nat_key(raw_key)
        if nat_key is None or not is_target_atom(value):
            return None
        parsed[nat_key] = value
    return parsed


def valid_path_atoms(vertices, ends):
    if not isinstance(vertices, list) or not vertices:
        return False
    if any(not is_target_atom(vertex) or vertex not in ends for vertex in vertices):
        return False
    return all(left != right for left, right in zip(vertices, vertices[1:]))


def valid_source_path(vertices, ends):
    if not isinstance(vertices, list) or not vertices:
        return False
    if any(not is_nat(vertex) or vertex not in ends for vertex in vertices):
        return False
    return all(left != right for left, right in zip(vertices, vertices[1:]))


def _refused_result(first_failure, judgments, source_verdict="refused", renamed=None):
    return {
        "verdict": "refused",
        "source_verdict": source_verdict,
        "renamed_verdict": "refused",
        "verdict_preserved": False,
        "first_failed_judgment": first_failure,
        "judgments": judgments,
        "renamed": renamed,
    }


def evaluate_substitution(record):
    if not isinstance(record, dict):
        return _refused_result("malformed_input", {})
    keys = set(record)
    if not REQUIRED_FIELDS.issubset(keys) or keys - ALLOWED_FIELDS:
        return _refused_result("malformed_input", {})

    sheets = record["sheets"]
    source_edge_ok = accepts({"claim": "edge", "sheets": sheets})
    has_reading_key = "reading" in record and record["reading"] is not None
    reading = record.get("reading")

    source_verdict = "refused"
    if has_reading_key:
        source_verdict = compare_paths({
            "sheets": sheets,
            "reading": reading,
            "left": record["left"],
            "right": record["right"],
        })

    if not source_edge_ok:
        return _refused_result(
            "source_edge",
            {"source_edge": "failed"},
            source_verdict=source_verdict,
        )

    ends = sheets[0]["edge"]
    p0, p1 = ends[0], ends[1]

    renaming = record["renaming"]
    if not isinstance(renaming, list) or len(renaming) != 2:
        return _refused_result(
            "malformed_renaming",
            {"source_edge": "passed", "renaming_agreement": "failed"},
            source_verdict=source_verdict,
        )

    left_map = valid_renaming_table(renaming[0])
    right_map = valid_renaming_table(renaming[1])
    if left_map is None or right_map is None:
        return _refused_result(
            "malformed_renaming",
            {"source_edge": "passed", "renaming_agreement": "failed"},
            source_verdict=source_verdict,
        )

    if p0 not in left_map or p1 not in left_map or p0 not in right_map or p1 not in right_map:
        return _refused_result(
            "missing_renaming_entry",
            {"source_edge": "passed", "renaming_agreement": "failed"},
            source_verdict=source_verdict,
        )

    if left_map != right_map:
        return _refused_result(
            "renaming_sheet_mismatch",
            {"source_edge": "passed", "renaming_agreement": "failed"},
            source_verdict=source_verdict,
        )

    sigma = left_map
    renamed_edges = [
        [sigma[sheets[0]["edge"][0]], sigma[sheets[0]["edge"][1]]],
        [sigma[sheets[1]["edge"][0]], sigma[sheets[1]["edge"][1]]],
    ]
    renamed_ends = renamed_edges[0]
    distinct_ok = renamed_ends[0] != renamed_ends[1]

    both_rosters = all("roster" in s for s in sheets)
    renamed_whole_status = "not_applicable"
    renamed_roster_subset_status = "not_applicable"
    renamed_rosters = None
    if both_rosters:
        source_whole_ok = accepts({"claim": "whole", "sheets": sheets})
        all_roster_mapped = all(v in sigma for s in sheets for v in s["roster"])
        if all_roster_mapped:
            renamed_rosters = [[sigma[v] for v in s["roster"]] for s in sheets]
            roster_sets_match = all(set(r) == set(renamed_ends) for r in renamed_rosters)
            renamed_roster_subset_status = "passed" if roster_sets_match else "failed"
            renamed_whole_status = "passed" if (source_whole_ok and distinct_ok and roster_sets_match) else "failed"
        else:
            renamed_roster_subset_status = "failed"
            renamed_whole_status = "failed"

    left_src = record["left"]
    right_src = record["right"]
    left_src_ok = valid_source_path(left_src, ends)
    right_src_ok = valid_source_path(right_src, ends)

    renamed_left = [sigma[v] for v in left_src] if (isinstance(left_src, list) and all(is_nat(v) and v in sigma for v in left_src)) else None
    renamed_right = [sigma[v] for v in right_src] if (isinstance(right_src, list) and all(is_nat(v) and v in sigma for v in right_src)) else None

    left_steps_ok = left_src_ok and renamed_left is not None and valid_path_atoms(renamed_left, renamed_ends)
    right_steps_ok = right_src_ok and renamed_right is not None and valid_path_atoms(renamed_right, renamed_ends)
    parallel_ok = (
        left_steps_ok
        and right_steps_ok
        and left_src[0] == right_src[0]
        and left_src[-1] == right_src[-1]
        and renamed_left[0] == renamed_right[0]
        and renamed_left[-1] == renamed_right[-1]
    )

    reading_valid = reading in ("endpoint", "history")
    judgments = {
        "source_edge": "passed",
        "renaming_agreement": "passed",
        "renamed_mark": "passed",
        "renamed_endpoint_membership": "passed",
        "renamed_endpoint_distinctness": "passed" if distinct_ok else "failed",
        "renamed_exact_roster_subset": renamed_roster_subset_status,
        "renamed_whole": renamed_whole_status,
        "reading_declared": "passed" if reading_valid else "failed",
        "renamed_left_path_steps": "passed" if left_steps_ok else "failed",
        "renamed_right_path_steps": "passed" if right_steps_ok else "failed",
        "renamed_parallel_endpoints": "passed" if parallel_ok else "failed",
    }

    renamed_payload = {
        "edges": renamed_edges,
        "left": renamed_left,
        "right": renamed_right,
    }
    if renamed_rosters is not None:
        renamed_payload["rosters"] = renamed_rosters

    first_failure = None
    if not distinct_ok:
        first_failure = "endpoint_distinctness"
    elif not has_reading_key:
        first_failure = "reading_omitted"
    elif not reading_valid:
        first_failure = "invalid_reading"
    elif not left_steps_ok:
        first_failure = "left_path_steps"
    elif not right_steps_ok:
        first_failure = "right_path_steps"
    elif not parallel_ok:
        first_failure = "path_not_parallel"

    if first_failure is not None:
        return _refused_result(
            first_failure,
            judgments,
            source_verdict=source_verdict,
            renamed=renamed_payload,
        )

    renamed_verdict = "equal" if (reading == "endpoint" or renamed_left == renamed_right) else "different"
    return {
        "verdict": "accepted",
        "source_verdict": source_verdict,
        "renamed_verdict": renamed_verdict,
        "verdict_preserved": source_verdict == renamed_verdict,
        "first_failed_judgment": None,
        "judgments": judgments,
        "renamed": renamed_payload,
    }


def main():
    try:
        receipt = json.load(sys.stdin, object_pairs_hook=unique_fields)
        report = evaluate_substitution(receipt)
    except (ValueError, RecursionError):
        report = _refused_result("malformed_input", {})
    print(json.dumps(report, indent=2))
    return 0 if report["verdict"] == "accepted" else 1


if __name__ == "__main__":
    sys.exit(main())
