#!/usr/bin/env python3
"""Exact prefix-free code census, constructive invariance, and incompressibility counting.

Zero floats, zero true division, Python 3.12 standard library only.
Bridges Computation.SourceCoding, Computation.BinaryCoding,
Computation.CircuitCounting, and AlgorithmicComplexity.lean.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from typing import Any, Sequence

PACKAGE_DIR = Path(__file__).resolve().parents[1].joinpath("from_u0_to_computation")
DEFAULT_OUTPUT_PATH = PACKAGE_DIR.parent.joinpath("docs", "evidence", "ait_receipt.json")


def frac_record(q: Fraction) -> dict[str, Any]:
    return {"den": q.denominator, "exact": f"{q.numerator}/{q.denominator}", "num": q.numerator}


def is_prefix_free(codewords: Sequence[str]) -> bool:
    ordered = sorted(codewords)
    for idx in range(len(ordered) - 1):
        if ordered[idx + 1].startswith(ordered[idx]):
            return False
    return True


def is_prefix_free_pairwise(codewords: Sequence[str]) -> bool:
    for i, a in enumerate(codewords):
        for j, b in enumerate(codewords):
            if i != j and b.startswith(a):
                return False
    return True


def kraft_sum_fraction(codewords: Sequence[str]) -> Fraction:
    return sum((Fraction(1, 1 << len(c)) for c in codewords), Fraction(0, 1))


def enumerate_prefix_free_trees(prefix: str, depth_left: int) -> list[tuple[str, ...]]:
    if depth_left == 0:
        return [(), (prefix,)]
    trees: list[tuple[str, ...]] = [(prefix,)]
    left_trees = enumerate_prefix_free_trees(prefix + "0", depth_left - 1)
    right_trees = enumerate_prefix_free_trees(prefix + "1", depth_left - 1)
    for lt in left_trees:
        for rt in right_trees:
            trees.append(lt + rt)
    return trees


def all_binary_strings(length: int) -> list[str]:
    return [format(i, f"0{length}b") for i in range(1 << length)]


def check_depth3_census() -> dict[str, Any]:
    tables = enumerate_prefix_free_trees("", 3)
    if len(tables) != 677:
        raise AssertionError
    if ("",) not in tables:
        raise AssertionError
    if () not in tables:
        raise AssertionError

    all_pf = True
    all_kraft_le_one = True
    kraft_tight_count = 0
    for tbl in tables:
        pf = is_prefix_free(tbl)
        if pf != is_prefix_free_pairwise(tbl):
            raise AssertionError
        if not pf:
            all_pf = False
        ks = kraft_sum_fraction(tbl)
        if ks > Fraction(1, 1):
            all_kraft_le_one = False
        if ks == Fraction(1, 1):
            kraft_tight_count += 1

    if all_pf is not True:
        raise AssertionError
    if all_kraft_le_one is not True:
        raise AssertionError
    if kraft_tight_count != 26:
        raise AssertionError

    pigeonhole_bounds: list[dict[str, Any]] = []
    for m in (1, 2, 3, 4):
        max_short = max(sum(1 for c in tbl if len(c) < m) for tbl in tables)
        cap_strict = 1 << m
        cap_floor = 1 << (m - 1)
        if not (max_short <= cap_floor < cap_strict):
            raise AssertionError
        pigeonhole_bounds.append(
            {
                "bound_holds": True,
                "max_codewords_shorter_than_m": max_short,
                "prefix_kraft_floor": cap_floor,
                "strict_pow2_bound": cap_strict,
                "threshold_m": m,
            }
        )

    return {
        "all_kraft_le_one": all_kraft_le_one,
        "all_prefix_free": all_pf,
        "empty_codeword_singleton_present": ("",) in tables,
        "kraft_tight_count": kraft_tight_count,
        "max_depth": 3,
        "pigeonhole_bounds_checked": pigeonhole_bounds,
        "total_prefix_free_tables": len(tables),
    }


def build_machines() -> dict[str, list[tuple[str, str]]]:
    v_lit: list[tuple[str, str]] = []
    for n in range(1, 7):
        prefix = "0" * (n - 1) + "1"
        for x in all_binary_strings(n):
            v_lit.append((prefix + x, x))

    v_rep: list[tuple[str, str]] = [("0", "000000")]
    for idx, n in enumerate(range(3, 7)):
        len_bits = format(idx, "02b")
        v_rep.append(("10" + len_bits, "1" * n))
        v_rep.append(("11" + len_bits, ("01" * 3)[:n]))

    v_const: list[tuple[str, str]] = [
        ("00", "0"),
        ("01", "1"),
        ("10", "00"),
        ("11", "11"),
    ]

    ref_u: list[tuple[str, str]] = []
    for prog, out in v_rep:
        ref_u.append(("0" + prog, out))
    for prog, out in v_lit:
        ref_u.append(("10" + prog, out))
    for prog, out in v_const:
        ref_u.append(("110" + prog, out))

    return {
        "U": ref_u,
        "V_const": v_const,
        "V_lit": v_lit,
        "V_rep": v_rep,
    }


def min_description_lengths(table: list[tuple[str, str]]) -> dict[str, int]:
    best: dict[str, int] = {}
    for prog, out in table:
        plen = len(prog)
        if out not in best or plen < best[out]:
            best[out] = plen
    return best


def check_invariance_witnesses(machines: dict[str, list[tuple[str, str]]]) -> dict[str, Any]:
    machine_summaries: dict[str, Any] = {}
    for name, pairs in machines.items():
        progs = [p for p, _ in pairs]
        pf = is_prefix_free(progs)
        ks = kraft_sum_fraction(progs)
        if pf is not True:
            raise AssertionError(f"{name} is not prefix-free")
        if not (ks <= Fraction(1, 1)):
            raise AssertionError(f"{name} Kraft sum {ks} > 1")
        machine_summaries[name] = {
            "kraft_sum": frac_record(ks),
            "prefix_free": pf,
            "program_count": len(progs),
        }

    k_u = min_description_lengths(machines["U"])
    tags = {"V_const": "110", "V_lit": "10", "V_rep": "0"}
    translations: dict[str, Any] = {}
    for guest_name, tag in tags.items():
        k_v = min_description_lengths(machines[guest_name])
        c_val = len(tag)
        max_gap: int | None = None
        for out, kv_len in k_v.items():
            ku_len = k_u[out]
            gap = ku_len - kv_len
            if not (gap <= c_val):
                raise AssertionError(f"{guest_name} invariance violated on {out}: {ku_len} > {kv_len} + {c_val}")
            if max_gap is None or gap > max_gap:
                max_gap = gap
        translations[f"{guest_name}_to_U"] = {
            "additive_constant_c": c_val,
            "all_le_c": True,
            "checked_outputs": len(k_v),
            "max_observed_gap": max_gap if max_gap is not None else 0,
            "tag": tag,
        }

    if k_u["000000"] != 2:
        raise AssertionError
    if k_u["111111"] != 5:
        raise AssertionError
    if k_u["010101"] != 5:
        raise AssertionError

    return {
        "machines": machine_summaries,
        "translations": translations,
    }


def build_tight_machine_for_n(n: int) -> list[tuple[str, str]]:
    strings = all_binary_strings(n)
    total = len(strings)
    pairs: list[tuple[str, str]] = []
    if n == 1:
        pairs.append(("0", strings[0]))
        pairs.append(("1", strings[1]))
    elif n == 2:
        pairs.append(("0", strings[0]))
        pairs.append(("10", strings[1]))
        pairs.append(("110", strings[2]))
        pairs.append(("111", strings[3]))
    else:
        short_codes = ["0", "10", "110"]
        for idx, code in enumerate(short_codes):
            pairs.append((code, strings[idx]))
        rem_count = total - len(short_codes)
        extra_bits = (rem_count - 1).bit_length()
        for j in range(rem_count):
            code = "111" + format(j, f"0{extra_bits}b")
            pairs.append((code, strings[len(short_codes) + j]))
    progs = [p for p, _ in pairs]
    if not (is_prefix_free(progs)):
        raise AssertionError
    if not (kraft_sum_fraction(progs) <= Fraction(1, 1)):
        raise AssertionError
    return pairs


def compute_incompressibility_table(
    k_map_by_n: dict[int, dict[str, int]],
) -> dict[str, list[dict[str, Any]]]:
    census: dict[str, list[dict[str, Any]]] = {}
    for n in range(1, 7):
        strings = all_binary_strings(n)
        k_map = k_map_by_n[n]
        rows: list[dict[str, Any]] = []
        for k in range(0, n + 1):
            threshold = n - k
            compressible = [s for s in strings if k_map[s] < threshold]
            incompressible = [s for s in strings if k_map[s] >= threshold]
            strict_bound = 1 << threshold
            prefix_floor = (1 << (threshold - 1)) if threshold >= 1 else 0
            if not (len(compressible) <= prefix_floor < strict_bound):
                raise AssertionError
            if len(incompressible) != (1 << n) - len(compressible):
                raise AssertionError
            if not (len(incompressible) >= 1):
                raise AssertionError
            rows.append(
                {
                    "bound_holds": True,
                    "compressible_count": len(compressible),
                    "incompressible_count": len(incompressible),
                    "k": k,
                    "min_incompressible_witness": incompressible[0],
                    "n": n,
                    "prefix_kraft_floor": prefix_floor,
                    "strict_pow2_bound": strict_bound,
                    "threshold_lt": threshold,
                }
            )
        census[f"n={n}"] = rows
    return census


def check_incompressibility_census(machines: dict[str, list[tuple[str, str]]]) -> dict[str, Any]:
    k_u_all = min_description_lengths(machines["U"])
    u_by_n: dict[int, dict[str, int]] = {}
    tight_by_n: dict[int, dict[str, int]] = {}
    for n in range(1, 7):
        strings = all_binary_strings(n)
        u_by_n[n] = {s: k_u_all[s] for s in strings}
        tight_by_n[n] = min_description_lengths(build_tight_machine_for_n(n))

    return {
        "reference_interpreter_U": compute_incompressibility_table(u_by_n),
        "tight_prefix_machine_M": compute_incompressibility_table(tight_by_n),
    }


def check_negative_controls() -> dict[str, Any]:
    collision = ["0", "01"]
    if is_prefix_free(collision) is not False:
        raise AssertionError

    over_kraft = ["0", "10", "11", "00"]
    ks_over = kraft_sum_fraction(over_kraft)
    if is_prefix_free(over_kraft) is not False:
        raise AssertionError
    if ks_over != Fraction(5, 4):
        raise AssertionError
    if not (ks_over > Fraction(1, 1)):
        raise AssertionError

    return {
        "kraft_sum_gt_one": {
            "codewords": over_kraft,
            "kraft_sum": frac_record(ks_over),
            "prefix_free": False,
        },
        "prefix_collision": {
            "codewords": collision,
            "prefix_free": False,
        },
    }


def build_receipt() -> dict[str, Any]:
    depth3 = check_depth3_census()
    machines = build_machines()
    invariance = check_invariance_witnesses(machines)
    incompressibility = check_incompressibility_census(machines)
    neg_controls = check_negative_controls()

    return {
        "all_checks_passed": True,
        "exhaustive_depth3_prefix_census": depth3,
        "incompressibility_census_n1_to_6": incompressibility,
        "invariance_witnesses": invariance,
        "module": "prefix_complexity_census",
        "negative_controls": neg_controls,
        "schema_version": "1.0.0",
        "scope_fence": {
            "does_not_support": "Exact Kolmogorov complexity computation for arbitrary unbounded strings or uncomputable bounds.",
            "narrowest_claim": "Checks all 677 depth-3 prefix-free code tables, exact Fraction Kraft sums, constructive tagged-interpreter invariance, and exact n=1..6 incompressibility counts.",
            "supports": "Finite prefix-free Kraft bounds, constructive additive-constant invariance witnesses, and pigeonhole incompressibility counting.",
        },
        "terms": [
            "Exhaustive tree census is scoped to max codeword depth 3 (677 tables).",
            "Incompressibility census covers all 126 binary strings of length 1..6 under tagged reference prefix interpreter U and tight prefix machine M.",
            "Zero floats and zero true division; exact integer and Fraction arithmetic only.",
        ],
        "zero_float_mode": True,
    }


def render_json(payload: dict[str, Any]) -> str:
    return json.dumps(payload, indent=2, sort_keys=True) + "\n"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Run exact prefix-free AIT census and invariance checks.")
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
