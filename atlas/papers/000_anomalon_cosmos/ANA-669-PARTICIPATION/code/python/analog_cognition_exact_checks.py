"""Replay six finite illustrations of observation loss in the analog cognition review."""
import argparse
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path

from verify_paper import phase_add, phase_conj, phase_mul, phase_norm_sq


HERE = Path(__file__).resolve()
RECEIPT = HERE.parents[2] / "evidence/analog_cognition_receipts.json"
PHASES = ((1, 0), (0, 1), (-1, 0), (0, -1))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def finite_readout(rows):
    """Record a decoder on the observed image, or a concrete conflicting pair."""
    first = {}
    for history, report, target in rows:
        if report in first:
            other, answer = first[report]
            if answer != target:
                return {"report": report, "histories": [other, history], "targets": [answer, target]}
        else:
            first[report] = (history, target)
    return {"decoder": [{"report": report, "target": value} for report, (_, value) in first.items()]}


def combined_power(a, b):
    return phase_norm_sq(phase_add(a, b))


def interference():
    pairs = list(product(PHASES, repeat=2))
    powers, static, rotated, both = [], [], [], []
    rotations = 0
    for a, b in pairs:
        q = (phase_norm_sq(a), phase_norm_sq(b))
        real, imag = phase_mul(a, phase_conj(b))
        g = combined_power(a, b)
        future = combined_power(a, phase_mul((0, 1), b))
        require((g, future) == (sum(q) + 2*real, sum(q) + 2*imag), "cross terms")
        powers.append(((a, b), q, g))
        static.append(((a, b), q + (real,), g))
        rotated.append(((a, b), q + (real,), future))
        both.append(((a, b), q + (real, imag), (g, future)))
        for turn in PHASES:
            aa, bb = phase_mul(turn, a), phase_mul(turn, b)
            require((phase_norm_sq(aa), phase_norm_sq(bb), phase_mul(aa, phase_conj(bb))) == (*q, (real, imag)), "common phase")
            rotations += 1
    a = (1, 0)
    signed = finite_readout([((a, b), (1, 1), combined_power(a, b)) for b in (a, (-1, 0))])
    later = finite_readout([row for row in rotated if row[0][0] == a and row[0][1][0] == 0])
    require(signed["targets"] == [4, 0] and later["targets"] == [0, 4], "specified collisions")
    base, repaired, extended = map(finite_readout, (powers, static, both))
    require("histories" in base and len(repaired["decoder"]) == 3 and len(extended["decoder"]) == 4, "phase images")
    return {"amplitude_pairs": len(pairs), "common_phase_checks": rotations, "signed_collision": signed,
            "component_powers": base, "real_cross_term": repaired, "quarter_turn_collision": later,
            "two_intervention_decoder": extended}


def context_sums():
    left, right = ((0, 1), (1, 0)), ((3, 2), (2, 3))
    rows = [((c, d), tuple(x+y for x, y in zip(left[c], right[d])), c) for c, d in product(range(2), repeat=2)]
    image = sorted({q for _, q, _ in rows})
    readers = [dict(zip(image, answers)) for answers in product(range(2), repeat=len(image))]
    passing = sum(all(reader[q] == c for _, q, c in rows) for reader in readers)
    require(len(readers) == 8 and passing == 0, "context readers")
    # An independently available bit telling which B was added resolves the ambiguous sum.
    repaired = finite_readout([(h, q+(h[1],), c) for h, q, c in rows])
    require(len(repaired["decoder"]) == 4, "context repair")
    return {"histories": len(rows), "boolean_readers": len(readers), "passing": passing,
            "sum_only": finite_readout(rows), "with_second_context_bit": repaired}


def recurrence():
    path = [(1, 0, 0), (0, 1, 1), (-1, 0, 2), (0, -1, 3), (1, 0, 4)]
    rows = [(t, v[:2], v[2]) for t, v in enumerate(path)]
    difference = tuple(end-start for start, end in zip(path[0], path[-1]))
    require(difference == (0, 0, 4) and path[0][:2] == path[-1][:2], "projected recurrence")
    refined = finite_readout([(t, xy+(int(t == 4),), z) for t, xy, z in rows])
    require(len(refined["decoder"]) == 5, "one-bit recurrence repair")
    return {"path": path, "endpoint_difference": difference, "projection": finite_readout(rows),
            "with_final_visit_bit": refined}


def phase_locking():
    rows = []
    for phase in PHASES:
        trials = (phase,)*4
        x = Fraction(sum(p[0] for p in trials), len(trials))
        y = Fraction(sum(p[1] for p in trials), len(trials))
        plv_squared = x*x + y*y
        require(plv_squared == 1 and x == phase[0], "fixed offset statistics")
        rows.append((phase, int(plv_squared), int(x)))
    repaired = finite_readout([(h, (q, g), g) for h, q, g in rows])
    return {"trials_per_offset": 4, "offset_plv_squared_alignment": rows,
            "plv_only": finite_readout(rows), "with_referenced_cosine": repaired}


def averaging():
    samples = [((1, 1, 1, 1), (1, 1, 1, 1)), ((2, 2, 0, 0), (0, 0, 2, 2))]
    rows = []
    for trials in samples:
        means = tuple(Fraction(sum(col), len(trials)) for col in zip(*trials))
        require(means == (1, 1, 1, 1), "mean trace")
        rows.append((trials, tuple(map(int, means)), all(x > 0 for t in trials for x in t)))
    return {"mean_trace": finite_readout(rows),
            "with_any_zero_bit": finite_readout([(h, q+(any(0 in t for t in h),), g) for h, q, g in rows])}


def fixed_recurrence():
    w = ((0, 1), (1, 0))
    states = [(1, 0)]
    for _ in range(4):
        states.append(tuple(sum(a*b for a, b in zip(row, states[-1])) for row in w))
    require(states == [(1, 0), (0, 1), (1, 0), (0, 1), (1, 0)], "fixed recurrence")
    rows = [(k, w, states[k+1]) for k in range(4)]
    return {"weights": w, "trajectory": states, "weights_only": finite_readout(rows),
            "with_first_state_bit": finite_readout([(k, (w, states[k][0]), v) for k, w, v in rows])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare the replay with the published receipt")
    args = parser.parse_args()
    groups = {f.__name__: f() for f in (interference, context_sums, recurrence, phase_locking, averaging, fixed_recurrence)}
    for group, coarse, refined, size in (
        ("phase_locking", "plv_only", "with_referenced_cosine", 3),
        ("averaging", "mean_trace", "with_any_zero_bit", 2),
        ("fixed_recurrence", "weights_only", "with_first_state_bit", 2),
    ):
        require("histories" in groups[group][coarse], group + " collision")
        require(len(groups[group][refined]["decoder"]) == size, group + " refined image")
    result = {"script_sha256": hashlib.sha256(HERE.read_bytes()).hexdigest(),
              "phase_helpers_sha256": hashlib.sha256(HERE.with_name("verify_paper.py").read_bytes()).hexdigest(),
              "scope": "constructed finite cases; exact arithmetic", "groups": groups}
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.check:
        require(RECEIPT.read_bytes() == data.encode(), "published receipt differs from replay")
        print(f"{len(groups)} finite example groups match the published receipt")
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
