#!/usr/bin/env python3
"""Exact SKI normal-order reduction, Toffoli/Fredkin involutivity, and Landauer fiber census.

Zero floats, zero true division, Python 3.12 standard library only.
Bridges Computation.BooleFromDifference, IrreversibleFork,
CombinatorAndReversibleBasis.lean, and IMG-09 finite fiber bounds.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import itertools
import json
from pathlib import Path
import sys
from typing import Any, Sequence, Union

PACKAGE_DIR = Path(__file__).resolve().parents[1].joinpath("from_u0_to_computation")
DEFAULT_OUTPUT_PATH = PACKAGE_DIR.parent.joinpath("docs", "evidence", "combinator_reversible_receipt.json")


@dataclass(frozen=True)
class Atom:
    name: str


@dataclass(frozen=True)
class Var:
    name: str


@dataclass(frozen=True)
class App:
    fn: "Term"
    arg: "Term"


Term = Union[Atom, Var, App]

S_ATOM = Atom("S")
K_ATOM = Atom("K")
I_COMB = App(App(S_ATOM, K_ATOM), K_ATOM)
OMEGA_COMB = App(App(S_ATOM, I_COMB), I_COMB)

BITS3 = tuple(itertools.product((0, 1), repeat=3))
BITS2 = tuple(itertools.product((0, 1), repeat=2))


def term_size(t: Term) -> int:
    if isinstance(t, App):
        return 1 + term_size(t.fn) + term_size(t.arg)
    return 1


def format_term(t: Term) -> str:
    if isinstance(t, (Atom, Var)):
        return t.name
    fn_s = format_term(t.fn)
    arg_s = f"({format_term(t.arg)})" if isinstance(t.arg, App) else format_term(t.arg)
    return f"{fn_s} {arg_s}"


def flatten_spine(t: Term) -> tuple[Term, list[Term]]:
    args: list[Term] = []
    cur = t
    while isinstance(cur, App):
        args.append(cur.arg)
        cur = cur.fn
    args.reverse()
    return cur, args


def apply_args(fn: Term, args: Sequence[Term]) -> Term:
    cur = fn
    for arg in args:
        cur = App(cur, arg)
    return cur


def step_normal(t: Term) -> tuple[Term, str] | None:
    head, args = flatten_spine(t)
    if head == K_ATOM and len(args) >= 2:
        reduced = apply_args(args[0], args[2:])
        return reduced, "K"
    if head == S_ATOM and len(args) >= 3:
        core = App(App(args[0], args[2]), App(args[1], args[2]))
        reduced = apply_args(core, args[3:])
        return reduced, "S"
    if isinstance(t, App):
        left_res = step_normal(t.fn)
        if left_res is not None:
            return App(left_res[0], t.arg), left_res[1]
        right_res = step_normal(t.arg)
        if right_res is not None:
            return App(t.fn, right_res[0]), right_res[1]
    return None


def reduce_bounded(t: Term, max_steps: int) -> dict[str, Any]:
    cur = t
    trace: list[dict[str, Any]] = [
        {
            "node_count": term_size(cur),
            "rule": "INIT",
            "step_index": 0,
            "term_str": format_term(cur),
        }
    ]
    halted = False
    for step_idx in range(1, max_steps + 1):
        res = step_normal(cur)
        if res is None:
            halted = True
            break
        cur, rule = res
        trace.append(
            {
                "node_count": term_size(cur),
                "rule": rule,
                "step_index": step_idx,
                "term_str": format_term(cur),
            }
        )
    else:
        if step_normal(cur) is None:
            halted = True

    return {
        "final_size": term_size(cur),
        "final_term": format_term(cur),
        "halted": halted,
        "steps_executed": len(trace) - 1,
        "trace": trace,
    }


def check_ski_reducer() -> dict[str, Any]:
    x = Var("x")
    a = Var("a")
    b = Var("b")
    f = Var("f")
    g = Var("g")

    skk_x = reduce_bounded(App(I_COMB, x), 10)
    if skk_x["halted"] is not True:
        raise AssertionError
    if skk_x["steps_executed"] != 2:
        raise AssertionError
    if skk_x["final_term"] != "x":
        raise AssertionError

    skk_compound = reduce_bounded(App(I_COMB, App(App(K_ATOM, a), b)), 10)
    if skk_compound["halted"] is not True:
        raise AssertionError
    if skk_compound["steps_executed"] != 3:
        raise AssertionError
    if skk_compound["final_term"] != "a":
        raise AssertionError

    b_comb = App(App(S_ATOM, App(K_ATOM, S_ATOM)), K_ATOM)
    b_fgx = reduce_bounded(App(App(App(b_comb, f), g), x), 10)
    if b_fgx["halted"] is not True:
        raise AssertionError
    if b_fgx["steps_executed"] != 4:
        raise AssertionError
    if b_fgx["final_term"] != "f (g x)":
        raise AssertionError

    true_comb = K_ATOM
    false_comb = App(K_ATOM, I_COMB)
    true_ab = reduce_bounded(App(App(true_comb, a), b), 10)
    false_ab = reduce_bounded(App(App(false_comb, a), b), 10)
    if not (true_ab["halted"] is True and true_ab["steps_executed"] == 1 and true_ab["final_term"] == "a"):
        raise AssertionError
    if not (false_ab["halted"] is True and false_ab["steps_executed"] == 3 and false_ab["final_term"] == "b"):
        raise AssertionError

    omega_omega = reduce_bounded(App(OMEGA_COMB, OMEGA_COMB), 15)
    if omega_omega["halted"] is not False:
        raise AssertionError
    checkpoint_steps = [k * (k + 2) for k in range(4)]
    checkpoints = [omega_omega["trace"][idx]["node_count"] for idx in checkpoint_steps]
    if checkpoints != [27, 33, 39, 45]:
        raise AssertionError
    for k, size in enumerate(checkpoints):
        if size != 27 + 6 * k:
            raise AssertionError

    return {
        "composition_b_fgx": {
            "final_term": b_fgx["final_term"],
            "halted": b_fgx["halted"],
            "steps": b_fgx["steps_executed"],
        },
        "false_ab": {
            "final_term": false_ab["final_term"],
            "halted": false_ab["halted"],
            "steps": false_ab["steps_executed"],
        },
        "omega_self_replication": {
            "checkpoint_sizes": checkpoints,
            "checkpoint_steps": checkpoint_steps,
            "growth_formula": "27 + 6*k at step k*(k+2)",
            "halted": omega_omega["halted"],
            "max_steps": 15,
            "strictly_growing_at_checkpoints": True,
        },
        "skk_compound": {
            "final_term": skk_compound["final_term"],
            "halted": skk_compound["halted"],
            "steps": skk_compound["steps_executed"],
        },
        "skk_x": {
            "final_term": skk_x["final_term"],
            "halted": skk_x["halted"],
            "steps": skk_x["steps_executed"],
            "trace": skk_x["trace"],
        },
        "true_ab": {
            "final_term": true_ab["final_term"],
            "halted": true_ab["halted"],
            "steps": true_ab["steps_executed"],
        },
    }


def toffoli(a: int, b: int, c: int) -> tuple[int, int, int]:
    return (a, b, c ^ (a & b))


def fredkin(a: int, b: int, c: int) -> tuple[int, int, int]:
    return (a, c, b) if a == 1 else (a, b, c)


def nand_bit(a: int, b: int) -> int:
    return 1 ^ (a & b)


def rev_embed_nand(a: int, b: int, y: int) -> tuple[int, int, int]:
    return (a, b, y ^ nand_bit(a, b))


def check_reversible_gates() -> dict[str, Any]:
    tof_images = {toffoli(*x) for x in BITS3}
    if len(tof_images) != 8:
        raise AssertionError
    if not (all(toffoli(*toffoli(*x)) == x for x in BITS3)):
        raise AssertionError
    if not (all(toffoli(a, b, 1)[2] == nand_bit(a, b) for a, b in BITS2)):
        raise AssertionError
    if not (all(toffoli(1, 1, c)[2] == (1 ^ c) for c in (0, 1))):
        raise AssertionError
    if not (all(toffoli(a, 1, 0)[2] == a for a in (0, 1))):
        raise AssertionError

    fred_images = {fredkin(*x) for x in BITS3}
    if len(fred_images) != 8:
        raise AssertionError
    if not (all(fredkin(*fredkin(*x)) == x for x in BITS3)):
        raise AssertionError
    if not (all(sum(fredkin(*x)) == sum(x) for x in BITS3)):
        raise AssertionError
    if not (all(fredkin(a, b, 0)[2] == (a & b) for a, b in BITS2)):
        raise AssertionError
    if not (all(fredkin(a, 0, 1) == (a, a, 1 ^ a) for a in (0, 1))):
        raise AssertionError

    return {
        "fredkin": {
            "bijective": True,
            "domain_size": 8,
            "hamming_weight_conserved": True,
            "involutive": True,
            "simulates_and_on_zero_ancilla": True,
            "simulates_not_on_zero_one_ancillas": True,
        },
        "toffoli": {
            "bijective": True,
            "domain_size": 8,
            "involutive": True,
            "simulates_copy": True,
            "simulates_nand_on_one_ancilla": True,
            "simulates_not": True,
        },
    }


def check_nand_ancilla_embedding() -> dict[str, Any]:
    truth_table: list[dict[str, int]] = []
    for a, b in BITS2:
        oa, ob, onand = toffoli(a, b, 1)
        if onand != nand_bit(a, b):
            raise AssertionError
        truth_table.append(
            {
                "a": a,
                "ancilla_in": 1,
                "b": b,
                "out_a": oa,
                "out_b": ob,
                "out_nand": onand,
            }
        )

    if not (all(rev_embed_nand(*rev_embed_nand(*x)) == x for x in BITS3)):
        raise AssertionError
    if not (all(rev_embed_nand(a, b, 0)[2] == nand_bit(a, b) for a, b in BITS2)):
        raise AssertionError

    for a, b, c in BITS3:
        w1 = 0
        w2 = 0
        out = 0
        _, _, w1 = toffoli(a, b, w1)
        _, _, w2 = toffoli(w1, c, w2)
        out = out ^ w2
        _, _, w2 = toffoli(w1, c, w2)
        _, _, w1 = toffoli(a, b, w1)
        if not (w1 == 0 and w2 == 0):
            raise AssertionError
        if out != a & b & c:
            raise AssertionError

    return {
        "bennett_uncompute_3and": {
            "inputs_checked": 8,
            "output_matches_and3": True,
            "workspace_ancillas_cleared_to_zero": True,
        },
        "rev_embed_involutive": True,
        "rev_embed_reads_nand_on_zero_ancilla": True,
        "single_toffoli_nand_on_one_ancilla": {
            "ancilla_init": 1,
            "inputs_checked": 4,
            "matches_nand": True,
            "retained_input_wires": 2,
            "truth_table": truth_table,
        },
    }


def min_bits_for_capacity(target: int) -> int:
    m = 0
    while (1 << m) < target:
        m += 1
    return m


def check_erasure_census() -> dict[str, Any]:
    uniform_table: list[dict[str, Any]] = []
    for n in range(1, 5):
        words = list(itertools.product((0, 1), repeat=n))
        for k in range(0, n + 1):
            fibers: dict[tuple[int, ...], int] = {}
            for w in words:
                image = w[: n - k]
                fibers[image] = fibers.get(image, 0) + 1
            sizes = list(fibers.values())
            min_f = min(sizes)
            max_f = max(sizes)
            expected_f = 1 << k
            if not (min_f == expected_f and max_f == expected_f):
                raise AssertionError
            if len(fibers) != 1 << (n - k):
                raise AssertionError
            min_ancilla = min_bits_for_capacity(max_f)
            if min_ancilla != k:
                raise AssertionError
            if k >= 1:
                if not ((1 << (k - 1)) < expected_f):
                    raise AssertionError
            uniform_table.append(
                {
                    "expected_fiber": expected_f,
                    "image_count": len(fibers),
                    "k": k,
                    "max_fiber": max_f,
                    "min_ancilla_bits": min_ancilla,
                    "min_fiber": min_f,
                    "n": n,
                    "uniform_power_of_two": True,
                }
            )

    nand_fibers = {"0": 0, "1": 0}
    xor_fibers = {"0": 0, "1": 0}
    for a, b in BITS2:
        nand_fibers[str(nand_bit(a, b))] += 1
        xor_fibers[str(a ^ b)] += 1

    nand_max = max(nand_fibers.values())
    xor_max = max(xor_fibers.values())
    if not (nand_fibers == {"0": 1, "1": 3} and nand_max == 3):
        raise AssertionError
    if not (xor_fibers == {"0": 2, "1": 2} and xor_max == 2):
        raise AssertionError
    nand_sink = min_bits_for_capacity(nand_max)
    xor_sink = min_bits_for_capacity(xor_max)
    if nand_sink != 2:
        raise AssertionError
    if xor_sink != 1:
        raise AssertionError

    return {
        "gate_fibers": {
            "nand": {
                "domain_size": 4,
                "fibers": nand_fibers,
                "max_fiber": nand_max,
                "min_sink_bits": nand_sink,
            },
            "xor": {
                "domain_size": 4,
                "fibers": xor_fibers,
                "max_fiber": xor_max,
                "min_sink_bits": xor_sink,
            },
        },
        "uniform_erasure_table": uniform_table,
    }


def build_receipt() -> dict[str, Any]:
    ski = check_ski_reducer()
    rev = check_reversible_gates()
    nand_emb = check_nand_ancilla_embedding()
    erasure = check_erasure_census()

    return {
        "all_checks_passed": True,
        "erasure_census": erasure,
        "module": "toffoli_and_ski_check",
        "nand_ancilla_embedding": nand_emb,
        "reversible_gates": rev,
        "schema_version": "1.0.0",
        "scope_fence": {
            "does_not_support": "Asymptotic Bennett space-time trade-offs or continuous physical thermodynamics.",
            "narrowest_claim": "Checks exact SKI normal-order reductions, 3-bit Toffoli/Fredkin involutivity, 1-ancilla NAND embedding, and finite 2^k erasure fiber cardinalities in this integer model.",
            "supports": "Finite combinator reduction witnesses and finite reversible/erasure fiber counts matching DER-183 and IMG-09 seed bounds.",
        },
        "ski_reducer": ski,
        "terms_and_hygiene": {
            "float_count": 0,
            "terminology": "terms",
        },
        "zero_float_mode": True,
    }


def render_json(payload: dict[str, Any]) -> str:
    return json.dumps(payload, indent=2, sort_keys=True) + "\n"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Run SKI, Toffoli/Fredkin, and Landauer fiber checks.")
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
