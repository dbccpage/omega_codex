"""Finite illustration and document-structure check for intervention indistinguishability.

Proof-status separation:
- The mathematical proof is the formal argument (see proposer.md for the fixed-evidence
  argument and ../new_evidence/NewEvidence.lean for Lean 4 proofs).
- The decider record (decider.md) supplies a review of the proposer argument against the
  opposer attack; it is a review artifact, not the proof.
- This script supplies (1) a finite illustration of fixed-evidence postprocessing
  invariance, (2) a finite lamp-and-button experimental counterexample showing how an
  action chosen from equal initial evidence can still yield different observations, and
  (3) a textual document-structure check on the frozen historical markdown files.
  The document-structure check is NOT a semantic proof checker.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent

GIVEN = (
    "Whatever remains indistinguishable under an actor's total admitted "
    "evidence cannot be uniquely recovered by processing the available "
    "evidence alone."
)
CONCLUSION = (
    "Candidates remain indistinguishable under every permitted intervention "
    "and its resulting observations."
)

EXPECTED_PROPOSER_HEADINGS: tuple[str, ...] = (
    "## Definitions",
    "### 1. Candidate",
    "### 2. Total admitted evidence",
    "### 3. Permitted intervention",
    "### 4. Resulting observation",
    "## Premise",
    "## Inference",
)


def evidence_of(candidate: str, admitted: dict[str, str]) -> str:
    return admitted[candidate]


def resulting_observation(fn, candidate: str, admitted: dict[str, str]) -> Any:
    return fn(evidence_of(candidate, admitted))


def factors_through_admitted(observe_candidate, admitted: dict[str, str]) -> bool:
    seen: dict[str, object] = {}
    for candidate, admitted_value in admitted.items():
        observation = observe_candidate(candidate)
        if admitted_value in seen and seen[admitted_value] != observation:
            return False
        seen[admitted_value] = observation
    return True


def _find_all_heading_lines(text: str, heading: str) -> list[int]:
    """Return all 1-based line numbers of exact markdown heading lines matching heading."""
    return [
        lineno
        for lineno, line in enumerate(text.splitlines(), start=1)
        if line.strip() == heading
    ]


def _find_heading_line(text: str, heading: str) -> int | None:
    """Return 1-based line number of the first exact markdown heading line, or None."""
    lines = _find_all_heading_lines(text, heading)
    return lines[0] if lines else None


def check_proposer_document_structure(proposer_text: str) -> dict[str, Any]:
    """Textual document-structure check (NOT a semantic proof checker).

    Verifies that every expected definition heading, the Premise heading, and the
    Inference heading exist in proposer_text, appear exactly once, and appear in
    the intended order.
    """
    positions: dict[str, int] = {}
    missing: list[str] = []
    duplicate_headings: dict[str, list[int]] = {}
    for heading in EXPECTED_PROPOSER_HEADINGS:
        lines = _find_all_heading_lines(proposer_text, heading)
        if not lines:
            missing.append(heading)
        else:
            positions[heading] = lines[0]
            if len(lines) > 1:
                duplicate_headings[heading] = lines

    order_errors: list[str] = []
    for heading, lines in duplicate_headings.items():
        line_str = ", ".join(str(n) for n in lines)
        order_errors.append(
            f"Duplicate heading '{heading}' found at lines {line_str}"
        )

    if not missing:
        for earlier, later in zip(
            EXPECTED_PROPOSER_HEADINGS, EXPECTED_PROPOSER_HEADINGS[1:]
        ):
            if not (positions[earlier] < positions[later]):
                order_errors.append(
                    f"Expected '{earlier}' (line {positions[earlier]}) before "
                    f"'{later}' (line {positions[later]})"
                )
        inference_line = positions["## Inference"]
        for def_heading in EXPECTED_PROPOSER_HEADINGS[1:5]:
            if not (positions[def_heading] < inference_line):
                order_errors.append(
                    f"Definition heading '{def_heading}' (line {positions[def_heading]}) "
                    f"must appear before '## Inference' (line {inference_line})"
                )

    passed = (
        (len(missing) == 0)
        and (len(duplicate_headings) == 0)
        and (len(order_errors) == 0)
    )
    return {
        "check_kind": "document_structure_check",
        "semantic_proof_checker": False,
        "expected_headings": list(EXPECTED_PROPOSER_HEADINGS),
        "heading_lines": positions,
        "missing_headings": missing,
        "duplicate_headings": duplicate_headings,
        "order_errors": order_errors,
        "passed": passed,
    }


def check_document_structure(
    proposer_text: str, opposer_text: str, decider_text: str
) -> dict[str, Any]:
    """Run all textual document-structure checks across the three frozen role transcripts."""
    proposer_structure = check_proposer_document_structure(proposer_text)
    opposer_best_attempt_header_present = (
        _find_heading_line(opposer_text, "## Best attempt") is not None
    )
    opposer_best_attempt_differs = False
    if opposer_best_attempt_header_present:
        after_best = opposer_text.split("## Best attempt", 1)[1]
        opposer_best_attempt_differs = "They differ." in after_best

    checks = {
        "proposer_has_given": GIVEN in proposer_text,
        "proposer_all_headings_present": len(proposer_structure["missing_headings"]) == 0,
        "proposer_no_duplicate_headings": len(proposer_structure["duplicate_headings"]) == 0,
        "proposer_definitions_ordered_before_inference": proposer_structure["passed"],
        "opposer_has_best_attempt_heading": opposer_best_attempt_header_present,
        "opposer_best_attempt_differs": opposer_best_attempt_differs,
        "decider_cites_attempt_a": "Attempt A" in decider_text,
        "decider_cites_definition_3": "Definition 3" in decider_text,
        "decider_conclusion": CONCLUSION in decider_text,
        "decider_records_widened_reading_false": (
            "widened to every observation whatsoever, the target claim would be false"
            in decider_text
        ),
    }

    errors: list[str] = []
    if proposer_structure["missing_headings"]:
        errors.append(
            "Missing proposer headings: "
            + ", ".join(proposer_structure["missing_headings"])
        )
    if proposer_structure["duplicate_headings"]:
        for heading, lines in proposer_structure["duplicate_headings"].items():
            line_str = ", ".join(str(n) for n in lines)
            errors.append(
                f"Duplicate proposer heading '{heading}' at lines {line_str}"
            )
    errors.extend(proposer_structure["order_errors"])
    for name, ok in checks.items():
        if not ok and name not in (
            "proposer_all_headings_present",
            "proposer_no_duplicate_headings",
            "proposer_definitions_ordered_before_inference",
        ):
            errors.append(f"Document-structure check failed: {name}")

    return {
        "check_kind": "document_structure_check",
        "semantic_proof_checker": False,
        "checks": checks,
        "proposer_structure": proposer_structure,
        "errors": errors,
        "passed": len(errors) == 0,
    }


def run_lamp_experimental_counterexample() -> dict[str, Any]:
    """Finite device illustration separating action selection from experimental response.

    Configurations are (wired, paint), where `wired` is the task target (whether the
    lamp is connected to the button) and `paint` is irrelevant candidate variation.
    Initial evidence is identical for all four configurations. A policy depending only
    on initial evidence selects the same action (`press_button`), yet the experimental
    response differs between wired and unwired lamps, resolving the target `wired`
    while leaving candidate identity (`paint`) unresolved.
    """
    configs = [
        {"id": "W0", "wired": True, "paint": "matte"},
        {"id": "W1", "wired": True, "paint": "gloss"},
        {"id": "U0", "wired": False, "paint": "matte"},
        {"id": "U1", "wired": False, "paint": "gloss"},
    ]

    def initial_report(_cfg: dict[str, Any]) -> str:
        return "unpressed_lamp_box"

    def policy(report: str) -> str:
        return "press_button" if report == "unpressed_lamp_box" else "noop"

    def experimental_response(cfg: dict[str, Any], action: str) -> str:
        if action == "press_button":
            return "lamp_lit" if cfg["wired"] else "lamp_dark"
        return "no_response"

    def decode_wired(retained_report: tuple[str, str]) -> bool:
        return retained_report[1] == "lamp_lit"

    rows = []
    for cfg in configs:
        init_e = initial_report(cfg)
        act = policy(init_e)
        obs = experimental_response(cfg, act)
        retained = (init_e, obs)
        decoded = decode_wired(retained)
        if decoded != cfg["wired"]:
            raise SystemExit(f"lamp decoder failed on {cfg['id']}")
        rows.append(
            {
                "config_id": cfg["id"],
                "wired": cfg["wired"],
                "paint": cfg["paint"],
                "initial_report": init_e,
                "chosen_action": act,
                "experimental_observation": obs,
                "retained_report": list(retained),
                "decoded_wired": decoded,
            }
        )

    w0, w1, u0 = rows[0], rows[1], rows[2]
    if not (
        w0["initial_report"] == u0["initial_report"]
        and w0["chosen_action"] == u0["chosen_action"]
        and w0["experimental_observation"] != u0["experimental_observation"]
    ):
        raise SystemExit("lamp counterexample failed separation invariant")
    if not (
        w0["config_id"] != w1["config_id"]
        and w0["retained_report"] == w1["retained_report"]
    ):
        raise SystemExit("lamp counterexample failed residual identity ambiguity")

    return {
        "description": (
            "Action selection depends only on equal initial reports, while the "
            "experimental observation depends on the encountered lamp wiring."
        ),
        "equal_initial_reports": True,
        "same_evidence_dependent_action": w0["chosen_action"],
        "observations_differ_between_wired_and_unwired": True,
        "wired_target_recovered": True,
        "candidate_identity_still_unresolved_pair": [w0["config_id"], w1["config_id"]],
        "rows": rows,
    }


def build_payload(
    proposer_text: str, opposer_text: str, decider_text: str
) -> dict[str, Any]:
    admitted = {"L": "authorize", "R": "authorize"}
    distinct = "L" != "R"
    if not distinct:
        raise SystemExit("candidates are not distinct")
    separated = evidence_of("L", admitted) != evidence_of("R", admitted)
    if separated:
        raise SystemExit("this pair is separated by admitted evidence")

    permitted = [
        ("R (special case of P: id)", "re-present E", lambda e: e),
        ("P", "length of E", lambda e: len(e)),
        ("P", "first character of E", lambda e: e[0]),
        ("P", "reverse of E", lambda e: e[::-1]),
        ("P", "pair (report, E)", lambda e: ("report", e)),
        (
            "Q (fixed instance = special case of P)",
            "task proposal-P answered by E",
            lambda e: ("proposal-P", e),
        ),
        (
            "Q (fixed instance = special case of P)",
            "task proposal-Q answered by whether E is authorize",
            lambda e: ("proposal-Q", e == "authorize"),
        ),
    ]

    rows = []
    for kind, label, fn in permitted:
        left = resulting_observation(fn, "L", admitted)
        right = resulting_observation(fn, "R", admitted)
        if left != right:
            raise SystemExit(f"permitted observation split the pair: {label}")
        wrapped = lambda candidate, fn=fn: resulting_observation(fn, candidate, admitted)
        if not factors_through_admitted(wrapped, admitted):
            raise SystemExit(f"permitted class failed the function-of-E test: {label}")
        rows.append(
            {
                "class": kind,
                "intervention": label,
                "observation_L": left,
                "observation_R": right,
                "agree": left == right,
            }
        )

    def ask_for_own_name(candidate: str) -> str:
        return candidate

    name_L = ask_for_own_name("L")
    name_R = ask_for_own_name("R")
    name_factors = factors_through_admitted(ask_for_own_name, admitted)
    if name_L == name_R:
        raise SystemExit("best attempt did not separate the pair")
    if name_factors:
        raise SystemExit("best attempt was a function of admitted evidence")

    doc_report = check_document_structure(proposer_text, opposer_text, decider_text)
    if not doc_report["passed"]:
        raise SystemExit("; ".join(doc_report["errors"]))

    lamp_counterexample = run_lamp_experimental_counterexample()

    return {
        "proof_status": {
            "mathematical_proof": (
                "Fixed-evidence postprocessing invariance: E(x) = E(y) implies p(E(x)) = p(E(y)). "
                "Formalized in Lean 4 in ../new_evidence/NewEvidence.lean."
            ),
            "decider_role": "Review of the proposer argument against the opposer attack (not the proof).",
            "script_role": "Finite illustration and textual document-structure check (not a semantic proof checker).",
        },
        "theorem_name": "fixed_evidence_postprocessing_invariance",
        "candidates_distinct": distinct,
        "admitted_evidence": admitted,
        "admitted_evidence_separates_pair": separated,
        "permitted_observations": rows,
        "best_attempt_oracle_name_read": {
            "intervention": "ask for the record's own name",
            "observation_L": name_L,
            "observation_R": name_R,
            "differ": name_L != name_R,
            "function_of_admitted_evidence": name_factors,
            "permitted_under_definition_3": name_factors,
        },
        "experimental_device_counterexample": lamp_counterexample,
        "document_structure_checks": doc_report,
    }


def main() -> None:
    proposer_text = (HERE / "proposer.md").read_text(encoding="utf-8")
    opposer_text = (HERE / "opposer.md").read_text(encoding="utf-8")
    decider_text = (HERE / "decider.md").read_text(encoding="utf-8")

    payload = build_payload(proposer_text, opposer_text, decider_text)
    text = json.dumps(payload, indent=2)
    (HERE / "indistinguishability-run.txt").write_text(
        text + "\n", encoding="utf-8", newline="\n"
    )
    print(text)


if __name__ == "__main__":
    main()
