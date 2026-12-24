"""Retained-record replay on the existing S4b inlet pair.

AuthorityEffect: None. This module does not discharge OWE-10710, OWE-10711,
or OWE-11005. The capstone stays UNRESOLVED.

The participant reads the solver's certified enclosure of the model quantity
2 + 2 Re(z). That enclosure is not a single-shot detector outcome and not an
expectation of a random instrument. The decision policy receives only that
enclosure, or no enclosure. Inlet labels, fixture indexes, brackets, and
solver residuals stay outside the policy.
"""

from __future__ import annotations

import json
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path

_CODE_DIR = Path(__file__).resolve().parent
_REPO = _CODE_DIR.parents[3]
_GR_SRC = _REPO / "atlas" / "archive" / "general_relativity" / "src"
for _path in (_CODE_DIR, _GR_SRC):
    if str(_path) not in sys.path:
        sys.path.insert(0, str(_path))

from gr_l1.domain.regge.s4b_branch_certificate import rational_return_controls
from gr_l1.domain.result import Err
from s4b_coupled_capstone import (
    EDGE,
    Interval,
    edge_table,
    readout_enclosure,
    solve_edge_for_inlet,
)

BASE_COMMIT = "b22e001fd996014edbd541f32450516130f83bb3"
FIXTURE = _CODE_DIR.parents[1] / "evidence" / "s4b_inlet_solve_fixture.json"
INLET_A = Q(349, 10)
INLET_B = Q(166, 5)
WINDOW_A = (Q(19, 200), Q(21, 200))
WINDOW_B = (Q(19, 100), Q(21, 100))
FRAME_COSINE = Q(3, 5)
FRAME_SINE = Q(4, 5)
TASK = "select_published_readout_class"
QUERY_CLASS_0 = "QUERY_CLASS_0"
QUERY_CLASS_1 = "QUERY_CLASS_1"
ABSTAIN = "ABSTAIN"
ACTIONS = (QUERY_CLASS_0, QUERY_CLASS_1, ABSTAIN)
SCORE_RULE = (
    "Score 1 if and only if the action names the published class of this "
    "preparation's own certified readout interval. Score 0 otherwise, "
    "including ABSTAIN."
)
INSTRUMENT_KIND = "CERTIFIED_MODEL_INTERVAL"
CALIBRATION = "sector_wise_short_arc; flat-limit holonomy -1; support 2+2 Re(z)"
_PREPARATION_CLASSES = (0, 1)
_REPLAY_MODES = ("retained", "erased", "exchanged")
_COMPARED_FIELDS = (
    "declared_inlet",
    "bracket",
    "residual_signs",
    "readout_enclosure",
    "sheet",
)
_HIDDEN_FROM_POLICY = (
    "declared_inlet",
    "bracket",
    "residual_signs",
    "endpoint_residuals",
    "endpoint_gravity",
    "endpoint_stress",
    "fixture_index",
)


def _ordered_endpoints(pair: tuple[str, str]) -> tuple[Q, Q]:
    """Parse one interval. A reversed pair is not an interval."""
    if not isinstance(pair, (tuple, list)) or len(pair) != 2:
        raise ValueError("INTERVAL_ENDPOINT_COUNT")
    lo = Q(pair[0])
    hi = Q(pair[1])
    if lo > hi:
        raise ValueError("REVERSED_ENDPOINT")
    return lo, hi


def decision_policy(
    record: tuple[str, str] | None,
    bands: tuple[tuple[str, str], tuple[str, str]],
) -> str:
    """Choose a later query from one ordered instrument interval.

    A missing record, a reversed or unparsable record, or a reversed band abstains.
    """
    if record is None:
        return ABSTAIN
    try:
        record_lo, record_hi = _ordered_endpoints(record)
        parsed_bands = [_ordered_endpoints(band) for band in bands]
    except (TypeError, ValueError, IndexError, ZeroDivisionError):
        return ABSTAIN
    hits = [
        index
        for index, (band_lo, band_hi) in enumerate(parsed_bands)
        if band_lo <= record_lo and record_hi <= band_hi
    ]
    if len(hits) != 1:
        return ABSTAIN
    return ACTIONS[hits[0]]


def label_leaking_policy(record: tuple[str, str] | None, preparation_class: int) -> str:
    """Control: a policy that reads the preparation class scores the exchange as a hit.

    This is not the participant policy.
    """
    del record
    return ACTIONS[preparation_class]


def score_action(action: str, preparation_class: int) -> int:
    """Apply the pre-registered score. The class is the preparation's own readout class."""
    return 1 if action == ACTIONS[preparation_class] else 0


def _ordered_bands(enclosures: tuple[tuple[str, str], ...]) -> tuple[tuple[str, str], tuple[str, str]]:
    if len(enclosures) != 2:
        raise ValueError("BAND_COUNT")
    parsed = [(_ordered_endpoints(item), item) for item in enclosures]
    parsed.sort(key=lambda item: (item[0][0], item[0][1]))
    if not (parsed[0][0][1] < parsed[1][0][0]):
        raise ValueError("BANDS_NOT_DISJOINT")
    return parsed[0][1], parsed[1][1]


def _class_of(enclosure: tuple[str, str], bands: tuple[tuple[str, str], tuple[str, str]]) -> int:
    hits = [index for index, band in enumerate(bands) if enclosure == band]
    if len(hits) != 1:
        raise ValueError("CLASS")
    return hits[0]


def _instrument_record(solved: dict[str, object]) -> dict[str, str]:
    enclosure = solved["readout_enclosure"]
    if not isinstance(enclosure, list) or len(enclosure) != 2:
        raise ValueError("READOUT")
    record = {
        "kind": INSTRUMENT_KIND,
        "calibration": CALIBRATION,
        "readout_lo": str(enclosure[0]),
        "readout_hi": str(enclosure[1]),
    }
    if any(name in record for name in _HIDDEN_FROM_POLICY):
        raise ValueError("HIDDEN_FIELD")
    return record


def _boundary_squares(offset: Q) -> dict[tuple[int, int], Q]:
    return {edge: value for edge, value in edge_table(offset).items() if edge != EDGE}


def _shared_boundary(left: dict[str, object], right: dict[str, object]) -> dict[str, object]:
    left_offset = Q(str(left["bracket"][0]))
    right_offset = Q(str(right["bracket"][0]))
    left_boundary = _boundary_squares(left_offset)
    right_boundary = _boundary_squares(right_offset)
    left_edge = edge_table(left_offset)[EDGE]
    right_edge = edge_table(right_offset)[EDGE]
    return {
        "boundary_edge_count": len(left_boundary),
        "boundary_squares_equal": left_boundary == right_boundary and len(left_boundary) == 64,
        "interior_edge": list(EDGE),
        "interior_squares_differ": left_edge != right_edge,
    }


def _matches_fixture(cases: list[dict[str, object]]) -> None:
    loaded = json.loads(FIXTURE.read_text(encoding="utf-8"))
    saved = loaded.get("cases")
    if loaded.get("existence") is not True or loaded.get("local_uniqueness") != "unresolved":
        raise ValueError("FIXTURE")
    if not isinstance(saved, list) or len(saved) != len(cases):
        raise ValueError("FIXTURE_CASES")
    for previous, fresh in zip(saved, cases, strict=True):
        for field in _COMPARED_FIELDS:
            if previous.get(field) != fresh[field]:
                raise ValueError(f"FIXTURE_{field}")


def _frame_image(enclosure: tuple[str, str]) -> tuple[str, str]:
    """SO(2) frame u = 3/5 + i 4/5 fixes z, because u z u^{-1} = |u|^2 z and |u|^2 = 1."""
    norm = FRAME_COSINE * FRAME_COSINE + FRAME_SINE * FRAME_SINE
    if norm != 1:
        raise ValueError("FRAME_NORM")
    image = Interval.point(norm) * Interval(Q(enclosure[0]), Q(enclosure[1]))
    serial = image.serial()
    return str(serial[0]), str(serial[1])


def _sheet_change(offset: Q) -> dict[str, object]:
    selected = readout_enclosure(offset, offset).serial()
    flipped = readout_enclosure(offset, offset, flip_first_lift=True).serial()
    return {
        "offset": str(offset),
        "selected_sheet": [str(selected[0]), str(selected[1])],
        "flipped_bond": [str(flipped[0]), str(flipped[1])],
        "same_interval": selected == flipped,
    }


def _clock_amplitude(winding: int, bin_index: int) -> tuple[Q, Q]:
    turn = (winding * bin_index) % 4
    real, imag = ((1, 0), (0, 1), (-1, 0), (0, -1))[turn]
    return Q(real, 2), Q(imag, 2)


def _clock_report(winding: int) -> tuple[str, str, str, str]:
    weights = []
    for bin_index in range(4):
        real, imag = _clock_amplitude(winding, bin_index)
        weights.append(str(real * real + imag * imag))
    return weights[0], weights[1], weights[2], weights[3]


def _overlap(left: int, right: int) -> tuple[str, str]:
    real = Q(0)
    imag = Q(0)
    for bin_index in range(4):
        ar, ai = _clock_amplitude(left, bin_index)
        br, bi = _clock_amplitude(right, bin_index)
        real += ar * br + ai * bi
        imag += ar * bi - ai * br
    return str(real), str(imag)


def jt_clock_control() -> dict[str, object]:
    """Finite control modeled on Chandrasekaran arXiv:2611.34924v1, (2.14a-c).

    Four states share one clock histogram and are orthogonal. The phase index
    is not a function of that histogram. This does not use the paper's
    finite-dimensionality claim, and it is not an S4b readout.
    """
    reports = [_clock_report(winding) for winding in range(4)]
    overlaps = [
        {"pair": [left, right], "overlap": list(_overlap(left, right))}
        for left in range(4)
        for right in range(left, 4)
    ]
    states = [0, 1]
    phase_index = [0, 1, 2, 3]
    return {
        "source": "arXiv:2611.34924v1 equation (2.14)",
        "carrier": "finite 4-bin clock, separate from the S4b spin readout",
        "uses_paper_finite_dimensionality_claim": False,
        "clock_reports": [list(report) for report in reports],
        "clock_reports_identical": len(set(reports)) == 1,
        "overlaps": overlaps,
        "phase_index": phase_index,
        "colliding_pair": {
            "states": states,
            "clock_report_equal": reports[states[0]] == reports[states[1]],
            "phase_index_equal": phase_index[states[0]] == phase_index[states[1]],
        },
        "decoder_from_clock_report": "none",
    }


def _public_history(replays: list[dict[str, object]], frame: dict[str, object]) -> dict[str, object]:
    rows = []
    for replay in replays:
        rows.append(
            {
                "preparation_class": replay["preparation_class"],
                "mode": replay["mode"],
                "supplied_record": replay["supplied_record"],
                "action": replay["action"],
                "score": replay["score"],
            }
        )
    return {
        "task": TASK,
        "instrument_kind": INSTRUMENT_KIND,
        "calibration": CALIBRATION,
        "replays": rows,
        "frame_selected_readouts": frame["selected_readouts"],
        "frame_images": frame["frame_images"],
    }


def _dark_copy(history: dict[str, object]) -> dict[str, object]:
    false_stalk = dict(history)
    true_stalk = dict(history)
    false_stalk["stalk"] = False
    true_stalk["stalk"] = True
    public_false = {key: value for key, value in false_stalk.items() if key != "stalk"}
    public_true = {key: value for key, value in true_stalk.items() if key != "stalk"}
    return {
        "comparison": (
            "Same public transcript, two stalk bits. "
            "This repeats the product-projection argument for the present JSON transcript. "
            "It does not supply a typed adapter to "
            "phenomenal_presence_independent_of_public_operational_theory, "
            "and it is not a new Lean proof."
        ),
        "public_histories_equal": public_false == public_true,
        "stalks": [False, True],
        "constitutive_law_proposed": False,
        "defeating_control": (
            "Any map that separates these two extensions reads the stalk bit. "
            "The public transcript, including the retained record and later action, matches."
        ),
    }


def _head_commit() -> str:
    try:
        completed = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=_REPO,
            check=True,
            capture_output=True,
            text=True,
        )
    except (OSError, subprocess.CalledProcessError):
        return "UNKNOWN"
    return completed.stdout.strip()


def run() -> dict[str, object]:
    """Solve the declared pair, then replay the fixed policy. The score rule is already bound."""
    before = FIXTURE.read_bytes()
    solved_cases = [
        solve_edge_for_inlet(INLET_A, *WINDOW_A),
        solve_edge_for_inlet(INLET_B, *WINDOW_B),
    ]
    _matches_fixture(solved_cases)
    if FIXTURE.read_bytes() != before:
        raise ValueError("FIXTURE_REWRITE")

    enclosures = tuple(
        (str(case["readout_enclosure"][0]), str(case["readout_enclosure"][1]))
        for case in solved_cases
    )
    bands = _ordered_bands(enclosures)
    preparations = []
    for solved, enclosure in zip(solved_cases, enclosures, strict=True):
        record = _instrument_record(solved)
        if (record["readout_lo"], record["readout_hi"]) != enclosure:
            raise ValueError("RECORD_TRACE")
        for endpoint in solved["endpoint_readout"]:
            if Q(enclosure[0]) > Q(endpoint[0]) or Q(endpoint[1]) > Q(enclosure[1]):
                raise ValueError("ENDPOINT_OUTSIDE_ENCLOSURE")
        live = readout_enclosure(Q(str(solved["bracket"][0])), Q(str(solved["bracket"][1]))).serial()
        if [str(live[0]), str(live[1])] != list(solved["readout_enclosure"]):
            raise ValueError("READOUT_TRACE")
        preparations.append(
            {
                "declared_inlet": solved["declared_inlet"],
                "bracket": list(solved["bracket"]),
                "sheet": solved["sheet"],
                "class": _class_of(enclosure, bands),
                "detector_outcome": list(enclosure),
                "record": record,
            }
        )

    replays = []
    for index, preparation in enumerate(preparations):
        other = preparations[1 - index]
        supplied = {
            "retained": tuple(preparation["detector_outcome"]),
            "erased": None,
            "exchanged": tuple(other["detector_outcome"]),
        }
        for mode in _REPLAY_MODES:
            record = supplied[mode]
            action = decision_policy(record, bands)
            leaked = label_leaking_policy(record, preparation["class"])
            replays.append(
                {
                    "preparation_inlet": preparation["declared_inlet"],
                    "preparation_class": preparation["class"],
                    "detector_outcome": preparation["detector_outcome"],
                    "mode": mode,
                    "supplied_record": None if record is None else list(record),
                    "action": action,
                    "score": score_action(action, preparation["class"]),
                    "leaking_control_action": leaked,
                    "leaking_control_score": score_action(leaked, preparation["class"]),
                }
            )

    frame_images = [_frame_image(enclosure) for enclosure in enclosures]
    frame_actions = [decision_policy(image, bands) for image in frame_images]
    selected_actions = [decision_policy(enclosure, bands) for enclosure in enclosures]
    sheet = _sheet_change(Q(str(solved_cases[0]["bracket"][0])))
    sheet_action = decision_policy(tuple(sheet["selected_sheet"]), bands)
    flipped_action = decision_policy(tuple(sheet["flipped_bond"]), bands)
    frame_witness = rational_return_controls()
    if isinstance(frame_witness, Err):
        raise ValueError(frame_witness.error.code)
    frame = {
        "implemented_on_readout": (
            "Multiplication of the certified real enclosure by |3/5 + i 4/5|^2. "
            "The factor equals 1, so the enclosure is unchanged."
        ),
        "not_implemented": (
            "Equations (3.59)-(3.60) of arXiv:2611.34924v1 ask for the same smeared "
            "support and polarization and for a covariantly constant Lorentz map between "
            "tetrad frames. S4b does not build that map. flip_first_lift changes the "
            "selected spin factor and is a sheet change. opposite_sheet_readout is a "
            "different functional of the same spin."
        ),
        "rational_return_frame": {
            "carrier": "R(3/5, 4/5)^6 in rational_return_controls, not the inlet spin product",
            "frame_matrix": [["3/5", "-4/5"], ["4/5", "3/5"]],
            "frame_covariance": frame_witness.value["frame_covariance"],
            "conjugated_return_distinguishes_reversal": frame_witness.value[
                "conjugated_return_distinguishes_reversal"
            ],
        },
        "selected_readouts": [list(enclosure) for enclosure in enclosures],
        "frame_images": [list(image) for image in frame_images],
        "actions_agree": frame_actions == selected_actions,
        "actions": frame_actions,
        "inlet_change_disjoints_readouts": Q(enclosures[0][1]) < Q(enclosures[1][0])
        or Q(enclosures[1][1]) < Q(enclosures[0][0]),
        "sheet_change": sheet,
        "sheet_change_actions": {
            "selected": sheet_action,
            "flipped_bond": flipped_action,
            "agree": sheet_action == flipped_action,
        },
    }
    boundary = _shared_boundary(solved_cases[0], solved_cases[1])
    history = _public_history(replays, frame)
    jt = jt_clock_control()
    dark_copy = _dark_copy(history)
    return {
        "authority_effect": "None",
        "discharges_obligation": False,
        "capstone": "UNRESOLVED",
        "base_commit": BASE_COMMIT,
        "head_commit": _head_commit(),
        "instrument_kind": INSTRUMENT_KIND,
        "measurement": (
            "The participant reads readout_enclosure, an outward rational enclosure of "
            "the model quantity 2 + 2 Re(z) on the solved offset bracket. The solver "
            "also stores endpoint phase_readout values from evaluate, and those endpoints "
            "lie in the enclosure. This is a certified model interval. Disjoint intervals "
            "separate the two model quantities. They do not state a single-shot error."
        ),
        "task": TASK,
        "actions": list(ACTIONS),
        "score_rule": SCORE_RULE,
        "bands": [list(band) for band in bands],
        "boundary": boundary,
        "reviewer_only": [
            {
                "declared_inlet": item["declared_inlet"],
                "bracket": item["bracket"],
                "sheet": item["sheet"],
                "class": item["class"],
                "detector_outcome": item["detector_outcome"],
            }
            for item in preparations
        ],
        "replays": replays,
        "frame": frame,
        "jt_clock_control": jt,
        "dark_copy": dark_copy,
        "verdicts": _verdicts(replays, frame, jt, dark_copy, bands=bands),
        "provenance": {
            "existing_s4b": (
                "Shared boundary squares, solved brackets, residual signs, selected sheet, "
                "and disjoint certified readouts come from solve_edge_for_inlet and the "
                "committed fixture. The rational-return conjugation comes from "
                "rational_return_controls."
            ),
            "introduced_here": (
                "The later task, the three actions, the score, the abstention on an empty "
                "record, and the exchange of records are a fixed policy on those intervals. "
                "The finite 4-bin clock is a separate control."
            ),
            "open": (
                "Single-shot outcome law, execution of the selected query, "
                "retained-correction dynamics, residual-derivative enclosure, local uniqueness, "
                "Lorentz frame matching (3.60), a constitutive stalk law, and gates G1-G8 "
                "as one capstone receipt."
            ),
        },
    }


def _replay_grid_complete(replays: list[dict[str, object]]) -> bool:
    """Require one row for each preparation class crossed with each replay mode."""
    seen: dict[tuple[object, object], int] = {}
    for row in replays:
        if not isinstance(row, dict):
            return False
        key = (row.get("preparation_class"), row.get("mode"))
        seen[key] = seen.get(key, 0) + 1
    required = {
        (preparation_class, mode)
        for preparation_class in _PREPARATION_CLASSES
        for mode in _REPLAY_MODES
    }
    return set(seen) == required and all(count == 1 for count in seen.values())


def _g5_behavior(
    replays: list[dict[str, object]],
    bands: tuple[tuple[str, str], tuple[str, str]],
) -> bool:
    """Check the recorded intervention, policy and score for each preparation."""
    try:
        if not _replay_grid_complete(replays):
            return False
        first, second = map(_ordered_endpoints, bands)
        if first[1] >= second[0]:
            return False
        detectors = (first, second)  # Each published band is its class's full enclosure.
        inlets = {
            row["preparation_class"]: Q(row["preparation_inlet"])
            for row in replays
            if row["mode"] == "retained"
        }
        if set(inlets.values()) != {INLET_A, INLET_B}:
            return False

        for row in replays:
            own = row["preparation_class"]
            mode = row["mode"]
            if type(own) is not int or Q(row["preparation_inlet"]) != inlets[own]:
                return False
            if _ordered_endpoints(row["detector_outcome"]) != detectors[own]:
                return False
            record = row["supplied_record"]
            supplied = None if record is None else _ordered_endpoints(record)
            expected_record, expected_action = {
                "retained": (detectors[own], ACTIONS[own]),
                "erased": (None, ABSTAIN),
                "exchanged": (detectors[1 - own], ACTIONS[1 - own]),
            }[mode]
            if supplied != expected_record:
                return False

            action = decision_policy(record, bands)
            control = label_leaking_policy(record, own)
            if not (
                row["action"] == action == expected_action
                and row["score"] == score_action(action, own) == int(mode == "retained")
                and row["leaking_control_action"] == control == ACTIONS[own]
                and row["leaking_control_score"] == score_action(control, own) == 1
            ):
                return False
        return True
    except (KeyError, TypeError, ValueError, IndexError, ZeroDivisionError):
        return False


def _clock_collision_from_states(jt: dict[str, object]) -> bool:
    """Read q(x)=q(y) and a(x)!=a(y) from the selected states, not from summary flags."""
    pair = jt.get("colliding_pair")
    reports = jt.get("clock_reports")
    phases = jt.get("phase_index")
    if not isinstance(pair, dict) or not isinstance(reports, list) or not isinstance(phases, list):
        return False
    states = pair.get("states")
    if (
        not isinstance(states, list)
        or len(states) != 2
        or not all(isinstance(index, int) and not isinstance(index, bool) for index in states)
        or states[0] == states[1]
    ):
        return False
    left, right = states
    if min(left, right) < 0 or left >= len(reports) or right >= len(reports):
        return False
    if left >= len(phases) or right >= len(phases):
        return False
    return reports[left] == reports[right] and phases[left] != phases[right]


def _verdicts(
    replays: list[dict[str, object]],
    frame: dict[str, object],
    jt: dict[str, object],
    dark_copy: dict[str, object],
    *,
    bands: tuple[tuple[str, str], tuple[str, str]],
) -> dict[str, str]:
    g5_ok = _g5_behavior(replays, bands)
    try:
        selected = tuple(map(_ordered_endpoints, frame["selected_readouts"]))
        images = tuple(map(_ordered_endpoints, frame["frame_images"]))
        first_band, second_band = map(_ordered_endpoints, bands)
        g6_frame_ok = (
            len(selected) == 2
            and images == selected
            and first_band[1] < second_band[0]
            and set(selected) == {first_band, second_band}
            and frame["actions"] == [decision_policy(pair, bands) for pair in frame["frame_images"]]
            and frame["actions_agree"] is True
            and frame["inlet_change_disjoints_readouts"] is True
            and frame["sheet_change_actions"]["agree"] is False
        )
    except (KeyError, TypeError, ValueError, IndexError, ZeroDivisionError):
        g6_frame_ok = False
    g6_ok = g6_frame_ok and _clock_collision_from_states(jt)
    return {
        "G5": (
            "SCOPED. The retained certified interval selects the later query. Erasure "
            "abstains and scores 0. On exchange the action is the query of the supplied "
            "record, and the score against the preparation's own class is 0. The retained "
            "certified model record controls a declared query selector. Instrument-generated "
            "outcomes, retained-correction dynamics, and execution of the selected query "
            "remain open."
            if g5_ok
            else "CHECK_FAILED"
        ),
        "G6": (
            "SCOPED. The SO(2) factor |u|^2 = 1 leaves both certified readouts, and "
            "therefore the later query, unchanged. Changing the inlet separates the "
            "readouts. The flipped-bond sheet does not agree with the selected sheet. "
            "The 4-bin clock control is a colliding pair for a clock-only report. "
            "S4b does not implement the Lorentz matching in (3.60)."
            if g6_ok
            else "CHECK_FAILED"
        ),
        "G7": (
            "UNDERDETERMINED ON THE DECLARED CLASS. One public transcript, including "
            "the retained records and later actions, is shared by stalk false and stalk "
            "true. No constitutive law is proposed. A separator of those two extensions "
            "has to read the stalk. OWE-11005 stays open."
            if dark_copy["public_histories_equal"] is True
            and dark_copy["stalks"] == [False, True]
            and dark_copy["constitutive_law_proposed"] is False
            else "CHECK_FAILED"
        ),
    }


def _markdown_table(report: dict[str, object]) -> str:
    lines = [
        "| Preparation | Mode | Supplied record | Action | Score | Leak-control score |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for row in report["replays"]:
        supplied = row["supplied_record"]
        shown = "erased" if supplied is None else f"`[{supplied[0]}, {supplied[1]}]`"
        lines.append(
            "| `{inlet}` | {mode} | {shown} | `{action}` | {score} | {leak} |".format(
                inlet=row["preparation_inlet"],
                mode=row["mode"],
                shown=shown,
                action=row["action"],
                score=row["score"],
                leak=row["leaking_control_score"],
            )
        )
    return "\n".join(lines)


def main() -> None:
    report = run()
    printable = dict(report)
    print(_markdown_table(report))
    print(json.dumps(printable, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
