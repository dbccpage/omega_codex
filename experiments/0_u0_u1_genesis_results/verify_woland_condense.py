"""Check the condensed Woland runs for folders 02 through 08.

The checker replays each embedded finite witness. A mass tagged
VerifierProduced must equal that replay. Letter laws are applied to the
parsed tape, not to the surrounding prose.
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from fractions import Fraction
from pathlib import Path


PROBLEM_IDS = (
    "02_finite-completion",
    "03_glyph-growth",
    "04_read-and-update",
    "05_who-answered",
    "06_woland-receipt",
    "07_mub-leaf",
    "08_frozen-genesis",
)

HEADINGS = (
    "WIR & Obstruction Summary",
    "Resolution or Structure-Building Account",
    "Append-Only DDC Operation Tape (JSON)",
    "Post-Terminal Scope & Unresolved Obligations",
)

LETTERS = {"E", "R", "C", "I", "Λ", "D", "M", "T"}

REFUSAL_REASONS = {
    "REFUSED_INVALID_WITNESS",
    "REFUSED_BUDGET_EXHAUSTED",
    "REFUSED_NON_ZERO_CURL",
    "REFUSED_UNLICENSED_LIFT",
    "REFUSED_LIFT_TRIGGER",
    "REFUSED_MISSING_LOSS_LEDGER",
    "REFUSED_MISSING_RECEIPT",
    "REFUSED_REQUIRES_LIFT",
    "REFUSED_DETECTOR_INADEQUATE",
    "REFUSED_OPEN_OBSTRUCTION",
}

PROVENANCE = {
    "VerifierProduced",
    "ModelProposedUnchecked",
    "FixtureDrivenStructuralDemo",
}

UPLIFT_BITS = (
    "exhaustion_trace",
    "refusal_or_failure_witness",
    "generator_traceability",
    "preservation",
    "conservativity",
    "obstruction_resolution",
    "minimality",
    "replayability",
    "authority_preservation",
)

NONCLAIMS = [
    "No CertifiedAuthority is minted",
    "Agent artifacts have AuthorityEffect::None",
    "Local finite checks do not establish unverified global claims",
]

TERM_KEYS = (
    "carrier_X",
    "report_map_q",
    "demand_map_Q",
    "detector",
    "budgets",
)

LITERATURE = ("literature", "analogy", "analogous", "prior example")

RUN_HEAD = re.compile(r"^# problem_id: (\S+)\s*$", re.M)
SECTION = re.compile(r"^## (.+)\s*$", re.M)
JSON_FENCE = re.compile(r"```json\s*(.*?)\s*```", re.S)
RATIONAL = re.compile(r"^(-?\d+)/(\d+)$")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256_json(payload):
    blob = json.dumps(
        payload, sort_keys=True, ensure_ascii=False, separators=(",", ":")
    ).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


def parse_rational(text, label):
    require(isinstance(text, str), f"{label} is not a string")
    match = RATIONAL.fullmatch(text)
    require(match, f"{label} is not a reduced rational: {text}")
    numer = int(match.group(1))
    denom = int(match.group(2))
    require(denom > 0, f"{label} has a non-positive denominator")
    reduced = Fraction(numer, denom)
    require(
        reduced.denominator == denom and reduced.numerator == numer,
        f"{label} is not in lowest terms: {text}",
    )
    require("." not in text and "e" not in text.lower(), f"{label} uses a float")
    return reduced


def collision_count(items, report_key="report"):
    require(isinstance(items, list) and len(items) >= 2, "finite witness needs two items")
    seen = set()
    count = 0
    for index, left in enumerate(items):
        require(left["id"] not in seen, "duplicate witness id")
        seen.add(left["id"])
        require(isinstance(left[report_key], str) and left[report_key], "empty report")
        require(isinstance(left["demand"], str) and left["demand"], "empty demand")
        for right in items[index + 1 :]:
            if left[report_key] == right[report_key] and left["demand"] != right["demand"]:
                count += 1
    return count


def lifted_items(items, lift_values):
    require(isinstance(lift_values, dict), "lift_values must be an object")
    lifted = []
    for item in items:
        require(item["id"] in lift_values, f"lift misses {item['id']}")
        extra = lift_values[item["id"]]
        require(isinstance(extra, str) and extra, "empty lift coordinate")
        lifted.append({**item, "report": item["report"] + "|" + extra})
    return lifted


def ngrams(letters):
    found = {}
    for width in range(1, 7):
        for start in range(0, len(letters) - width + 1):
            key = " ".join(letters[start : start + width])
            found[key] = found.get(key, 0) + 1
    return found


def split_runs(text):
    matches = list(RUN_HEAD.finditer(text))
    require(matches, "no problem headings")
    runs = []
    for index, match in enumerate(matches):
        end = matches[index + 1].start() if index + 1 < len(matches) else len(text)
        runs.append((match.group(1), text[match.start() : end]))
    return runs


def section_bodies(run_text):
    matches = list(SECTION.finditer(run_text))
    titles = [match.group(1) for match in matches]
    require(titles == list(HEADINGS), f"section headings are {titles}")
    bodies = {}
    for index, match in enumerate(matches):
        end = matches[index + 1].start() if index + 1 < len(matches) else len(run_text)
        bodies[match.group(1)] = run_text[match.end() : end]
    return bodies


def assert_terms_before_masses(summary):
    positions = []
    for key in TERM_KEYS:
        found = summary.find(key)
        require(found >= 0, f"missing declared term {key}")
        positions.append(found)
    require(positions == sorted(positions), "term keys are out of envelope order")
    mass_at = summary.find("phi_1")
    require(mass_at > positions[-1], "a mass appears before the declared terms")
    for word in LITERATURE:
        require(word not in summary.lower(), f"literature marker {word} before the terminal section")


def assert_no_literature(body):
    lowered = body.lower()
    for word in LITERATURE:
        require(word not in lowered, f"literature marker {word} before the terminal section")


def check_step_laws(steps):
    previous = None
    for step in steps:
        require(step["letter"] in LETTERS, f"letter outside the alphabet: {step['letter']}")
        require(step["authority_effect"] == "None", "step authority is not None")
        require(step["outcome"] == "Executed", "step outcome is not Executed")
        phi = parse_rational(step["phi_1"], f"seq {step['seq']} phi_1")
        gamma = parse_rational(step["gamma_2"], f"seq {step['seq']} gamma_2")
        require(phi >= 0 and gamma >= 0, "negative mass")
        core = {key: value for key, value in step.items() if key != "step_hash"}
        require(step["step_hash"] == sha256_json(core), f"seq {step['seq']} step_hash mismatch")
        if previous is None:
            require(step["prev_step_hash"] is None, "first prev_step_hash is set")
            require(step["letter"] == "C", "the tape does not open with C")
        else:
            require(step["prev_step_hash"] == previous["step_hash"], "prev_step_hash break")
            require(step["seq"] == previous["seq"] + 1, "seq gap")
            prev_phi = parse_rational(previous["phi_1"], "prev phi")
            prev_gamma = parse_rational(previous["gamma_2"], "prev gamma")
            letter = step["letter"]
            if letter == "C":
                require(phi >= prev_phi and gamma >= prev_gamma, "C lowered the obstruction")
            if letter in {"I", "R", "M", "T"}:
                require(step["before_state"] == step["after_state"], f"{letter} changed state")
                require(phi == prev_phi and gamma == prev_gamma, f"{letter} changed a mass")
            if letter == "R":
                require(step["before_state"] == previous["after_state"], "R left the carrier")
            if letter == "E":
                require(prev_gamma == 0 and gamma == 0, "E while gamma_2 is positive")
                require(phi == 0, "E without phi_1 = 0")
                require(step["before_state"] == step["after_state"], "E changed the carrier")
                require(step.get("residual") == "0/1", "E without residual 0/1")
            if letter == "T":
                require(gamma == 0, "T while gamma_2 is positive")
            if letter == "D":
                require(phi <= prev_phi and gamma <= prev_gamma, "D increased a mass")
                require(phi < prev_phi or gamma < prev_gamma, "D did not strictly drop")
                ledger = step["loss_ledger"]
                require(isinstance(ledger, list) and len(ledger) > 0, "D lacks a sealed loss ledger")
            else:
                require(step["loss_ledger"] is None, f"{letter} carries a loss ledger")
            if letter == "Λ":
                require(step["before_state"] != step["after_state"], "Λ did not extend the carrier")
                require(phi <= prev_phi and gamma <= prev_gamma, "Λ increased a mass")
                require(phi < prev_phi or gamma < prev_gamma, "Λ did not reduce the obstruction")
                uplift = step["uplift"]
                require(isinstance(uplift, dict), "Λ lacks uplift bits")
                for bit in UPLIFT_BITS:
                    require(uplift.get(bit) is True, f"Λ missing {bit}")
            if letter == "M":
                require(step["refusal_reason"] in REFUSAL_REASONS, "M lacks a closed refusal code")
            else:
                require(step["refusal_reason"] is None, f"{letter} carries a refusal")
        if step["letter"] == "M" and previous is None:
            require(step["refusal_reason"] in REFUSAL_REASONS, "M lacks a closed refusal code")
        if step["letter"] != "M" and previous is None:
            require(step["refusal_reason"] is None, "opening step carries a refusal")
        if step["letter"] != "D" and previous is None:
            require(step["loss_ledger"] is None, "opening step carries a loss ledger")
        previous = step


def check_tape(tape, problem_id):
    require(tape["schema_version"] == "woland.ddc_solver_run.v1", "schema_version")
    require(tape["problem_id"] == problem_id, "problem_id mismatch")
    require(tape["authority_effect"] == "None", "root authority is not None")
    require(tape["evidence_provenance"] in PROVENANCE, "provenance tag")
    require(tape["nonclaims"] == NONCLAIMS, "nonclaims")
    require(isinstance(tape["imports"], list), "imports")
    steps = tape["steps"]
    require(isinstance(steps, list) and steps, "empty tape")
    letters = [step["letter"] for step in steps]
    require(tape["ddc_word"] == " ".join(letters), "ddc_word")
    require(all(letter in LETTERS for letter in letters), "ddc alphabet")
    check_step_laws(steps)
    pre = collision_count(tape["finite_witness"])
    require(pre >= 1, f"{problem_id}: the finite witness has no report/demand collision")
    gamma_cells = tape["cochain_2cell_count"]
    require(type(gamma_cells) is int and gamma_cells >= 0, "cochain_2cell_count")
    gamma = Fraction(gamma_cells, 1)
    status = tape["terminal_status"]
    if tape["imports"]:
        require(status == "OracleNeeded", "imports require OracleNeeded")
        require(letters[-1] == "M", "OracleNeeded does not end on M")
        require("Λ" not in letters and "E" not in letters and "T" not in letters, "oracle tape repairs past the window")
        for step in steps:
            require(parse_rational(step["phi_1"], "phi") == Fraction(pre, 1), "oracle phi mismatch")
            require(parse_rational(step["gamma_2"], "gamma") == gamma, "oracle gamma mismatch")
    else:
        require(status == "Terminalized", "empty imports with a non-terminal status")
        require(letters[-1] == "T", "Terminalized does not end on T")
        require("Λ" in letters, "same-carrier exhaustion never lifted")
        lift_at = letters.index("Λ")
        lifted = lifted_items(tape["finite_witness"], tape["lift_values"])
        post = collision_count(lifted)
        require(post == 0, "lift left a report/demand collision")
        for step in steps:
            expected = Fraction(pre, 1) if steps.index(step) < lift_at else Fraction(post, 1)
            require(parse_rational(step["phi_1"], "phi") == expected, "replayed phi_1 mismatch")
            require(parse_rational(step["gamma_2"], "gamma") == gamma, "replayed gamma_2 mismatch")
    if tape["evidence_provenance"] == "VerifierProduced":
        require(gamma == 0, "VerifierProduced gamma is not the zero 2-cell count")
    require(tape["motifs_ngrams_1_to_6"] == ngrams(letters), "motif counts")
    episodes = tape["episodes"]
    require(len(episodes) == 1, "episode count")
    episode = episodes[0]
    require(episode["ddc_word"] == tape["ddc_word"], "episode word")
    require(episode["initial_phi1"] == steps[0]["phi_1"], "episode initial phi")
    require(episode["terminal_phi1"] == steps[-1]["phi_1"], "episode terminal phi")
    require(episode["initial_gamma2"] == steps[0]["gamma_2"], "episode initial gamma")
    require(episode["terminal_gamma2"] == steps[-1]["gamma_2"], "episode terminal gamma")
    exhibited = tape["exhibited_pair"]
    by_id = {item["id"]: item for item in tape["finite_witness"]}
    left = by_id[exhibited[0]]
    right = by_id[exhibited[1]]
    require(left["id"] != right["id"], "pair is not two items")
    require(left["report"] == right["report"], "exhibited pair reports differ")
    require(left["demand"] != right["demand"], "exhibited pair demands agree")
    return pre


def check_prose(problem_id, bodies, tape):
    summary = bodies[HEADINGS[0]]
    account = bodies[HEADINGS[1]]
    tape_body = bodies[HEADINGS[2]]
    assert_terms_before_masses(summary)
    assert_no_literature(account)
    assert_no_literature(tape_body)
    require("authority_effect" in summary and '"None"' in summary, "prose authority")
    require(tape["evidence_provenance"] in summary, "prose provenance")
    branch = "ClosedResidual" if tape["imports"] or any(s["letter"] == "Λ" for s in tape["steps"]) else "Exact"
    require("ClosedResidual" in summary, "trichotomy branch")
    require(branch, "branch")
    if tape["terminal_status"] == "Terminalized":
        require("Exact" in summary, "post-lift trichotomy")
    if problem_id in {"07_mub-leaf", "08_frozen-genesis"}:
        require("fugu_answer_absent" in tape["imports"], f"{problem_id} import gap")
        joined = summary + account
        require("Fugu answer is absent" in joined, f"{problem_id} does not record the Fugu gap")
        require("not a witness" in joined, f"{problem_id} uses the missing answer as a witness")
    fences = JSON_FENCE.findall(tape_body)
    require(len(fences) == 1, "tape section must contain one JSON object")
    parsed = json.loads(fences[0])
    require(parsed == tape, "embedded JSON does not match the checked tape")


def check_document(text):
    runs = split_runs(text)
    found = [problem_id for problem_id, _body in runs]
    require(found == list(PROBLEM_IDS), f"problem ids are {found}")
    accepted = []
    for problem_id, run_text in runs:
        bodies = section_bodies(run_text)
        fences = JSON_FENCE.findall(bodies[HEADINGS[2]])
        require(len(fences) == 1, f"{problem_id}: JSON fence count")
        tape = json.loads(fences[0])
        check_tape(tape, problem_id)
        check_prose(problem_id, bodies, tape)
        accepted.append(problem_id)
    require(len(accepted) == 7, "accepted count")
    return accepted


def main(argv):
    path = Path(argv[1]) if len(argv) > 1 else Path(__file__).with_name("woland_condensed_02_08.md")
    accepted = check_document(path.read_text(encoding="utf-8"))
    for problem_id in accepted:
        print(f"accepted {problem_id}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main(sys.argv))
    except ValueError as exc:
        print(f"rejected {exc}", file=sys.stderr)
        raise SystemExit(1)
