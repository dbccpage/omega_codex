#!/usr/bin/env python3
"""Exact Rule-90 dyadic shortcut, non-additive CA witness, and finite-clock diagonal separation.

Zero floats, zero true division, Python 3.12 standard library only.
Bridges Computation.BinaryTMClock, Computation.DiagonalHalting,
Computation.PolyTimeClasses, and IrreducibilityAndHierarchy.lean.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import sys
from typing import Any

PACKAGE_DIR = Path(__file__).resolve().parents[1].joinpath("from_u0_to_computation")
DEFAULT_OUTPUT_PATH = PACKAGE_DIR.parent.joinpath("docs", "evidence", "irreducibility_receipt.json")

SIM_STEP_MULTIPLIER = 4


def step_eca(rule: int, state: tuple[int, ...], boundary: str) -> tuple[int, ...]:
    width = len(state)
    out: list[int] = []
    for i in range(width):
        if boundary == "periodic":
            left = state[(i - 1) % width]
            center = state[i]
            right = state[(i + 1) % width]
        elif boundary == "zero_padded":
            left = state[i - 1] if i > 0 else 0
            center = state[i]
            right = state[i + 1] if i + 1 < width else 0
        else:
            raise ValueError(f"Unsupported boundary mode: {boundary}")
        hood = (left << 2) | (center << 1) | right
        out.append((rule >> hood) & 1)
    return tuple(out)


def naive_evolve(rule: int, state: tuple[int, ...], steps: int, boundary: str) -> tuple[int, ...]:
    cur = state
    for _ in range(steps):
        cur = step_eca(rule, cur, boundary)
    return cur


def xor_states(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    if len(a) != len(b):
        raise AssertionError
    return tuple(x ^ y for x, y in zip(a, b))


def rule90_dyadic_periodic(state: tuple[int, ...], k: int) -> tuple[int, ...]:
    width = len(state)
    jump = pow(2, k, width)
    return tuple(state[(i - jump) % width] ^ state[(i + jump) % width] for i in range(width))


def rule90_arbitrary_t_periodic(state: tuple[int, ...], steps: int) -> tuple[int, ...]:
    cur = state
    bit = 0
    rem = steps
    while rem > 0:
        if rem & 1:
            cur = rule90_dyadic_periodic(cur, bit)
        rem >>= 1
        bit += 1
    return cur


def make_seed(width: int, mode: str) -> tuple[int, ...]:
    if mode == "center_one":
        return tuple(1 if i == width // 2 else 0 for i in range(width))
    if mode == "alternating":
        return tuple(i & 1 for i in range(width))
    raise ValueError(f"Unknown seed mode: {mode}")


def check_rule90_shortcuts() -> tuple[dict[str, Any], dict[str, Any]]:
    total_comparisons = 0
    periodic_checks: list[dict[str, Any]] = []
    for width in (5, 7, 8, 11, 16):
        seed_a = make_seed(width, "center_one")
        seed_b = make_seed(width, "alternating")
        seed_xor = xor_states(seed_a, seed_b)
        for k in range(5):
            steps = 1 << k
            naive_a = naive_evolve(90, seed_a, steps, "periodic")
            short_a = rule90_dyadic_periodic(seed_a, k)
            if naive_a != short_a:
                raise AssertionError

            naive_b = naive_evolve(90, seed_b, steps, "periodic")
            naive_xor = naive_evolve(90, seed_xor, steps, "periodic")
            if naive_xor != xor_states(naive_a, naive_b):
                raise AssertionError
            total_comparisons += 2
            periodic_checks.append(
                {
                    "additive_xor_matched": True,
                    "dyadic_k": k,
                    "matched": True,
                    "steps": steps,
                    "width": width,
                }
            )

    w5_matched = True
    for mask in range(32):
        state = tuple((mask >> i) & 1 for i in range(5))
        for k in range(5):
            steps = 1 << k
            if naive_evolve(90, state, steps, "periodic") != rule90_dyadic_periodic(state, k):
                w5_matched = False
            total_comparisons += 1
    if not (w5_matched):
        raise AssertionError

    arbitrary_t_checks: list[dict[str, Any]] = []
    for width in (5, 7, 11, 16):
        seed = make_seed(width, "center_one")
        naive_13 = naive_evolve(90, seed, 13, "periodic")
        short_13 = rule90_arbitrary_t_periodic(seed, 13)
        if naive_13 != short_13:
            raise AssertionError
        total_comparisons += 1
        arbitrary_t_checks.append(
            {"matched": True, "steps": 13, "width": width}
        )

    lightcone_checks: list[dict[str, Any]] = []
    w_core = 5
    core_seed = (1, 0, 1, 1, 0)
    for k in range(4):
        steps = 1 << k
        margin = steps
        padded = (0,) * margin + core_seed + (0,) * margin
        evolved = naive_evolve(90, padded, steps, "zero_padded")
        shortcut_center = tuple(
            padded[margin + i - steps] ^ padded[margin + i + steps] for i in range(w_core)
        )
        actual_center = evolved[margin : margin + w_core]
        if actual_center != shortcut_center:
            raise AssertionError
        total_comparisons += 1
        lightcone_checks.append(
            {
                "core_width": w_core,
                "dyadic_k": k,
                "matched": True,
                "steps": steps,
                "total_buffer_width": len(padded),
            }
        )

    bad_seed = (1, 0, 0, 0)
    actual_zp = naive_evolve(90, bad_seed, 2, "zero_padded")
    unreflected = tuple(
        (bad_seed[i - 2] if i >= 2 else 0) ^ (bad_seed[i + 2] if i + 2 < 4 else 0)
        for i in range(4)
    )
    mismatch_indices = [i for i in range(4) if actual_zp[i] != unreflected[i]]
    if actual_zp != (1, 0, 1, 0):
        raise AssertionError
    if unreflected != (0, 0, 1, 0):
        raise AssertionError
    if mismatch_indices != [0]:
        raise AssertionError

    shortcut_summary = {
        "all_matched": True,
        "arbitrary_t_checks": arbitrary_t_checks,
        "exhaustive_w5_all_32_states_passed": w5_matched,
        "lightcone_padded_checks": lightcone_checks,
        "periodic_ring_checks": periodic_checks,
        "total_comparisons": total_comparisons,
    }
    negative_control = {
        "k": 1,
        "mismatch_indices": mismatch_indices,
        "seed": list(bad_seed),
        "steps": 2,
        "unreflected_xor_formula": list(unreflected),
        "width": 4,
        "zero_padded_actual": list(actual_zp),
    }
    return shortcut_summary, negative_control


def check_non_additive_cas() -> dict[str, Any]:
    width = 5
    x = (1, 0, 0, 0, 0)
    y = (0, 1, 0, 0, 0)
    results: dict[str, Any] = {}
    for rule in (30, 110):
        step_x = step_eca(rule, x, "periodic")
        step_y = step_eca(rule, y, "periodic")
        step_sum = step_eca(rule, xor_states(x, y), "periodic")
        xor_steps = xor_states(step_x, step_y)
        if step_sum == xor_steps:
            raise AssertionError
        t2_actual = naive_evolve(rule, x, 2, "periodic")
        t2_rule90_formula = rule90_dyadic_periodic(x, 1)
        if t2_actual == t2_rule90_formula:
            raise AssertionError
        results[f"rule_{rule}"] = {
            "dyadic_t2_actual": list(t2_actual),
            "dyadic_t2_rule90_formula": list(t2_rule90_formula),
            "dyadic_t2_violated": True,
            "linearity_violated_at_t1": True,
            "step_xor_sum": list(step_sum),
            "width": width,
            "x": list(x),
            "xor_of_steps": list(xor_steps),
            "y": list(y),
        }
    return results


@dataclass(frozen=True)
class TM0Program:
    name: str
    num_states: int
    transitions: dict[tuple[int, int | None], tuple[int, str, int | None]]


def encode_tm0(prog: TM0Program) -> str:
    bits: list[str] = ["0" * prog.num_states, "1"]
    for (q, cell), (nq, act, val) in sorted(
        prog.transitions.items(),
        key=lambda item: (item[0][0], -1 if item[0][1] is None else item[0][1]),
    ):
        bits.append("0")
        bits.append("0" * q + "1")
        if cell is None:
            bits.append("00")
        elif cell == 0:
            bits.append("01")
        else:
            bits.append("10")
        bits.append("0" * nq + "1")
        if act == "L":
            bits.append("00")
        elif act == "R":
            bits.append("01")
        elif act == "W":
            if val is None:
                bits.append("100")
            elif val == 0:
                bits.append("101")
            else:
                bits.append("110")
    bits.append("1")
    return "".join(bits)


def decode_tm0(code_bits: str) -> tuple[TM0Program | None, int]:
    n = len(code_bits)
    pos = 0

    def read_unary() -> int | None:
        nonlocal pos
        count = 0
        while pos < n and code_bits[pos] == "0":
            count += 1
            pos += 1
        if pos >= n or code_bits[pos] != "1":
            return None
        pos += 1
        return count

    num_states = read_unary()
    if num_states is None or num_states < 1:
        return None, n

    transitions: dict[tuple[int, int | None], tuple[int, str, int | None]] = {}
    while pos < n:
        if code_bits[pos] == "1":
            return TM0Program(name="decoded", num_states=num_states, transitions=transitions), n
        pos += 1
        q = read_unary()
        if q is None or q >= num_states or pos + 2 > n:
            return None, n
        cell_tag = code_bits[pos : pos + 2]
        pos += 2
        if cell_tag == "00":
            cell: int | None = None
        elif cell_tag == "01":
            cell = 0
        elif cell_tag == "10":
            cell = 1
        else:
            return None, n
        nq = read_unary()
        if nq is None or nq >= num_states or pos + 2 > n:
            return None, n
        act_tag = code_bits[pos : pos + 2]
        pos += 2
        if act_tag == "00":
            act, val = "L", None
        elif act_tag == "01":
            act, val = "R", None
        elif act_tag == "10":
            if pos >= n:
                return None, n
            act = "W"
            val = None if code_bits[pos] == "0" else 0
            pos += 1
        else:
            if pos >= n:
                return None, n
            act = "W"
            val = 1
            pos += 1
        transitions[(q, cell)] = (nq, act, val)
    return None, n


def run_tm0(prog: TM0Program, input_bits: str, max_steps: int) -> tuple[bool, bool, int]:
    """Execute a TM0 program for up to `max_steps` fuel steps.

    Fuel convention: halting is checked at the start of each loop iteration, so a
    transition entering a halting configuration on step `max_steps` requires at
    least `max_steps + 1` fuel to be observed as halted.
    """
    left: list[int | None] = []
    head: int | None = None
    right: list[int | None] = [int(ch) for ch in input_bits]
    state = 0
    steps = 0

    while steps < max_steps:
        key = (state, head)
        if key not in prog.transitions:
            out_bit = head if head is not None else (right[0] if right else None)
            accepted = out_bit == 1
            return True, accepted, steps
        next_q, act, val = prog.transitions[key]
        if act == "W":
            head = val
        elif act == "L":
            right.insert(0, head)
            head = left.pop() if left else None
        elif act == "R":
            left.append(head)
            head = right.pop(0) if right else None
        state = next_q
        steps += 1

    return False, False, steps


def simulate_diagonalizer(
    code_bits: str,
    target_budget: int,
    interpreter_budget: int,
) -> dict[str, Any]:
    decode_cost = len(code_bits)
    if decode_cost > interpreter_budget:
        return {
            "diag_completed": False,
            "diag_steps": interpreter_budget,
            "diag_verdict": False,
            "timed_out_interpreter": True,
        }

    prog, _ = decode_tm0(code_bits)
    if prog is None:
        reject_steps = decode_cost + 1
        if reject_steps > interpreter_budget:
            return {
                "diag_completed": False,
                "diag_steps": interpreter_budget,
                "diag_verdict": False,
                "timed_out_interpreter": True,
            }
        return {
            "diag_completed": True,
            "diag_steps": reject_steps,
            "diag_verdict": False,
            "timed_out_interpreter": False,
        }

    remaining_interp = interpreter_budget - decode_cost
    max_sim_target_steps = remaining_interp // SIM_STEP_MULTIPLIER
    if max_sim_target_steps < target_budget:
        _, _, executed_target = run_tm0(prog, code_bits, max_sim_target_steps)
        if executed_target == max_sim_target_steps:
            return {
                "diag_completed": False,
                "diag_steps": decode_cost + executed_target * SIM_STEP_MULTIPLIER,
                "diag_verdict": False,
                "timed_out_interpreter": True,
            }

    halted, accepted, target_steps = run_tm0(prog, code_bits, target_budget)
    total_steps = decode_cost + target_steps * SIM_STEP_MULTIPLIER + 1
    if total_steps > interpreter_budget:
        return {
            "diag_completed": False,
            "diag_steps": interpreter_budget,
            "diag_verdict": False,
            "timed_out_interpreter": True,
        }
    verdict = (not accepted) if halted else False
    return {
        "diag_completed": True,
        "diag_steps": total_steps,
        "diag_verdict": verdict,
        "timed_out_interpreter": False,
    }


def build_tm0_library() -> tuple[TM0Program, ...]:
    always_accept = TM0Program(
        name="always_accept",
        num_states=2,
        transitions={(0, None): (1, "W", 1)},
    )
    always_reject = TM0Program(
        name="always_reject",
        num_states=2,
        transitions={(0, None): (1, "W", 0)},
    )
    accept_if_first_0 = TM0Program(
        name="accept_if_first_bit_0",
        num_states=3,
        transitions={
            (0, None): (1, "R", None),
            (1, 0): (2, "W", 1),
            (1, 1): (2, "W", 0),
        },
    )
    parity_2step = TM0Program(
        name="flip_first_two_steps",
        num_states=3,
        transitions={
            (0, None): (1, "R", None),
            (1, 0): (2, "W", 1),
            (2, 1): (2, "L", None),
        },
    )
    three_step_writer = TM0Program(
        name="three_step_writer",
        num_states=4,
        transitions={
            (0, None): (1, "R", None),
            (1, 0): (2, "W", 1),
            (2, 1): (3, "W", 0),
        },
    )
    quick_halt_state0 = TM0Program(
        name="immediate_halt_reject",
        num_states=1,
        transitions={},
    )
    infinite_loop_mover = TM0Program(
        name="infinite_loop_mover",
        num_states=1,
        transitions={
            (0, None): (0, "R", None),
            (0, 0): (0, "R", None),
            (0, 1): (0, "R", None),
        },
    )
    # Walks across the input and takes 6 extra steps on trailing blanks (> n + 4) before halting.
    clock_exceeder = TM0Program(
        name="clock_exceeder_chain",
        num_states=8,
        transitions={
            (0, None): (0, "R", None),
            (0, 0): (1, "R", None),
            (0, 1): (1, "R", None),
            (1, 0): (1, "R", None),
            (1, 1): (1, "R", None),
            (1, None): (2, "R", None),
            (2, None): (3, "R", None),
            (3, None): (4, "R", None),
            (4, None): (5, "R", None),
            (5, None): (6, "R", None),
            (6, None): (7, "W", 1),
        },
    )
    return (
        always_accept,
        always_reject,
        accept_if_first_0,
        parity_2step,
        three_step_writer,
        quick_halt_state0,
        infinite_loop_mover,
        clock_exceeder,
    )


def check_diagonal_hierarchy() -> dict[str, Any]:
    library = build_tm0_library()
    results: list[dict[str, Any]] = []
    within_t_total = 0
    within_t_separated = 0

    for prog in library:
        code = encode_tm0(prog)
        decoded, _ = decode_tm0(code)
        if not (decoded is not None and decoded.transitions == prog.transitions):
            raise AssertionError
        n = len(code)
        t_budget = n + 4
        big_t_budget = 6 * n + 24

        target_halted, target_verdict, target_steps = run_tm0(prog, code, t_budget)
        diag_res = simulate_diagonalizer(code, t_budget, big_t_budget)
        if diag_res["diag_completed"] is not True:
            raise AssertionError
        if not (diag_res["diag_steps"] <= big_t_budget):
            raise AssertionError

        separated = False
        if target_halted:
            within_t_total += 1
            separated = diag_res["diag_verdict"] != target_verdict
            if not (separated):
                raise AssertionError
            within_t_separated += 1

        results.append(
            {
                "T_budget": big_t_budget,
                "code_len": n,
                "diag_steps": diag_res["diag_steps"],
                "diag_verdict": diag_res["diag_verdict"],
                "name": prog.name,
                "separated": separated,
                "t_budget": t_budget,
                "target_halted_in_t": target_halted,
                "target_steps": target_steps,
                "target_verdict": target_verdict,
            }
        )

    if not (within_t_total == 6 and within_t_separated == 6):
        raise AssertionError

    # Negative control: running D with insufficient budget T_bad(n) = t(n) fails to complete.
    probe_prog = library[0]
    probe_code = encode_tm0(probe_prog)
    n_probe = len(probe_code)
    t_probe = n_probe + 4
    neg_res = simulate_diagonalizer(probe_code, t_probe, t_probe)
    if neg_res["diag_completed"] is not False:
        raise AssertionError
    if neg_res["timed_out_interpreter"] is not True:
        raise AssertionError

    # Malformed-code budget boundary checks: rejection step must stay within interpreter_budget.
    malformed_eq = simulate_diagonalizer("1", target_budget=4, interpreter_budget=1)
    malformed_plus_one = simulate_diagonalizer("1", target_budget=4, interpreter_budget=2)
    malformed_empty_zero = simulate_diagonalizer("", target_budget=4, interpreter_budget=0)
    if malformed_eq["diag_completed"] is not False or malformed_eq["timed_out_interpreter"] is not True:
        raise AssertionError
    if malformed_eq["diag_steps"] != 1:
        raise AssertionError
    if malformed_plus_one["diag_completed"] is not True or malformed_plus_one["timed_out_interpreter"] is not False:
        raise AssertionError
    if malformed_plus_one["diag_steps"] != 2 or malformed_plus_one["diag_verdict"] is not False:
        raise AssertionError
    if malformed_empty_zero["diag_completed"] is not False or malformed_empty_zero["timed_out_interpreter"] is not True:
        raise AssertionError
    if malformed_empty_zero["diag_steps"] != 0:
        raise AssertionError

    return {
        "fast_budget_formula": "t(n) = n + 4",
        "hierarchy_budget_formula": "T(n) = 6 * n + 24",
        "insufficient_budget_negative_control": {
            "T_bad": t_probe,
            "code_len": n_probe,
            "diag_completed": neg_res["diag_completed"],
            "program_name": probe_prog.name,
            "t_budget": t_probe,
            "timed_out_interpreter": neg_res["timed_out_interpreter"],
        },
        "machine_library_results": results,
        "malformed_code_budget_boundary": {
            "budget_eq_decode_cost": malformed_eq,
            "budget_eq_decode_cost_plus_one": malformed_plus_one,
            "empty_code_zero_budget": malformed_empty_zero,
        },
        "sim_step_multiplier": SIM_STEP_MULTIPLIER,
        "within_t_machines_separated": within_t_separated,
        "within_t_machines_total": within_t_total,
    }


def build_receipt() -> dict[str, Any]:
    rule90_shortcut, rule90_neg = check_rule90_shortcuts()
    non_additive = check_non_additive_cas()
    hierarchy = check_diagonal_hierarchy()

    return {
        "all_checks_passed": True,
        "diagonal_hierarchy_witness": hierarchy,
        "module": "ca_shortcut_and_hierarchy",
        "non_additive_ca_witnesses": non_additive,
        "rule90_boundary_negative_control": rule90_neg,
        "rule90_dyadic_shortcut": rule90_shortcut,
        "schema_version": "1.0.0",
        "scope_fence": {
            "does_not_support": "Asymptotic P vs NP separation or hardness of all non-additive cellular automata.",
            "narrowest_claim": "Checks exact Rule-90 dyadic shortcut equivalence under periodic and lightcone-padded terms, Rule-30/110 F_2-linearity failures, and finite-clock TM0 diagonal separation.",
            "supports": "Finite algebraic shortcut witnesses and explicit step-counted TM0 time-hierarchy separation.",
        },
        "terms": [
            "Rule-90 dyadic shortcut holds on periodic rings (mod W) and zero-padded buffers with lightcone margin >= t.",
            "TM0 diagonal separation holds when simulator budget T(n) exceeds decode cost n + 4*t(n) + 1.",
            "Zero floats and zero true division; exact integer arithmetic only.",
        ],
        "zero_float_mode": True,
    }


def render_json(payload: dict[str, Any]) -> str:
    return json.dumps(payload, indent=2, sort_keys=True) + "\n"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Run Rule-90 shortcut and TM0 hierarchy checks.")
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT_PATH, help="Output JSON receipt path.")
    parser.add_argument("--stdout", action="store_true", help="Print JSON to stdout without writing disk.")
    parser.add_argument("--check", action="store_true", help="Verify --output matches regenerated JSON byte-for-byte.")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    rendered = render_json(build_receipt())
    if args.stdout:
        sys.stdout.buffer.write(rendered.encode("utf-8"))
        sys.stdout.buffer.flush()
        return 0
    out_path: Path = args.output
    if args.check:
        if not out_path.is_file():
            sys.stderr.write(f"Missing receipt for --check: {out_path}\n")
            return 1
        if out_path.read_bytes() != rendered.encode("utf-8"):
            sys.stderr.write(f"Receipt byte mismatch at {out_path}\n")
            return 1
        return 0
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(rendered, encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
