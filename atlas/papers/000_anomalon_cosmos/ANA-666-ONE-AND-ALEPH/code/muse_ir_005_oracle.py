#!/usr/bin/env python3
"""Jeremy's answer key for MUSE-IR-005. Keep separate until predictions freeze.

    python3 MUSE_IR_005_oracle.py
    python3 MUSE_IR_005_oracle.py --candidate predictions.json --repo /path/to/omega_codex

Python 3.10+ standard library. The optional --repo runs the given trusted
checkout's CP2 solver and independent checker in addition to the standalone
oracle. No writes or network calls. Reference checkout for the CP2 cross-check
was dbccpage/omega_codex at c3e0477ac3a64f4fbc1470731a8cd021aca1bf06.

Input for --candidate is one JSON object with precisely the keys "2" through
"12". Value at key str(n) is a list of n*n integer class labels, element n*x+y
for (x,y), 0 <= x,y < n. Labels may be arbitrary. Equality of fibres is tested.
Example for n=2 only, omitting the other mandatory keys, is {"2":[8,6,1,4]}.

Why this works, independent of enumeration
------------------------------------------
Write F(x,y) = (x*x, y*y), H(x,y) = (x+y, x-y). In any commutative ring
the coarsest H-stable refinement of F has the fibres of

    R(x,y) = (A,B,C) = (x*x, y*y, 2*x*y).

Necessity. Any adequate report must determine both F and F after H. Hence
it determines C = first(F(H(x,y))) - A - B. No division or choice is needed.
Sufficiency. R determines F and the entire updated report by

    R(H(x,y)) = (A+B+C, A+B-C, 2*(A-B)).

Induct on the length of the word in H. This proves the claim in distinctions,
not a lower bound on coordinates or bytes. It is a mathematical argument,
not a Lean replay. Over Z/4Z the ordinary product x*y is too informative.
(1,1) and (1,3) have equal R but unequal products. In Z/5Z (1,1) and (1,4)
agree now and separate after H. These are new finite variants of the integer
mixing example in fm/lean/Aleph/1.1.0.0.161.ShadowPhaseBlindDescent.lean.
No Lean owner is being credited with this modular statement.

The algorithm below computes first separation by following both orbits until
a pair repeats. It uses neither the formula nor a fixed observation horizon.
It then cross-checks the formula, its transition, optional CP2 receipts, and
optional candidate labels. The test covers only the declared finite systems.
"""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import runpy
import sys

MODULI = range(2, 13)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate key {key!r}")
        result[key] = value
    return result


def read_candidate(path):
    raw = path.read_bytes()
    data = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object)
    require(type(data) is dict and set(data) == {str(n) for n in MODULI},
            "expected exactly the modulus keys 2 through 12")
    for n in MODULI:
        labels = data[str(n)]
        require(type(labels) is list and len(labels) == n*n and
                all(type(label) is int for label in labels),
                f"n={n} needs {n*n} integer labels in x-major order")
    print("Candidate SHA-256", hashlib.sha256(raw).hexdigest())
    return data


def first_separation(s, t, obs, step):
    seen = set()
    while (s, t) not in seen:
        if obs[s] != obs[t]:
            return len(seen)
        seen.add((s, t))
        s, t = step[s], step[t]
    return None


def cp2_labels(cp2, states, obs, step):
    solve, check = cp2
    names = {s: f"{s[0]},{s[1]}" for s in states}
    spec = {
        "schema_version": 1, "kind": "finite_system",
        "states": [names[s] for s in states],
        "readouts": {
            tag: {"equality": "exact_json_scalar",
                  "values": {names[s]: obs[s][i] for s in states}}
            for i, tag in enumerate(("a", "b"))},
        "operations": [{"name": "H", "applicability": "total",
                        "refusal_semantics": "none_total",
                        "transitions": {names[s]: names[step[s]] for s in states}}]}
    receipt = solve(spec, 10_000_000)
    result = check(spec, receipt)
    require(result["status"] == "ACCEPTED", f"CP2 rejection {result!r}")
    ids = {name: i for i, block in enumerate(receipt["blocks"]) for name in block}
    return {s: ids[names[s]] for s in states}


def run_case(n, cp2, candidate):
    states = list(itertools.product(range(n), repeat=2))
    obs = {(x, y): (x*x % n, y*y % n) for x, y in states}
    step = {(x, y): ((x+y) % n, (x-y) % n) for x, y in states}
    report = {(x, y): (*obs[x, y], 2*x*y % n) for x, y in states}
    full = {(x, y): (*obs[x, y], x*y % n) for x, y in states}
    cp = cp2_labels(cp2, states, obs, step) if cp2 else None
    for s in states:
        a, b, c = report[s]
        updated = ((a+b+c) % n, (a+b-c) % n, 2*(a-b) % n)
        require(report[step[s]] == updated, f"update mismatch n={n} at {s}")
    count = 0
    first_error = None
    for s, t in itertools.combinations(states, 2):
        k = first_separation(s, t, obs, step)
        same = k is None
        require((report[s] == report[t]) == same, f"formula mismatch {n} {s} {t}")
        if cp is not None:
            require((cp[s] == cp[t]) == same, f"CP2 mismatch {n} {s} {t}")
        if candidate is not None:
            labels = candidate[str(n)]
            predicted = labels[n*s[0]+s[1]] == labels[n*t[0]+t[1]]
            if predicted != same:
                count += 1
                if first_error is None:
                    cause = ("unnecessary split, orbit pair repeats without disagreement"
                             if same else f"false merge, first difference after {k} H steps")
                    first_error = f"n={n} at {s} and {t}: {cause}"
    print(f"{n:>2} {len(states):>6} {len(set(obs.values())):>8} "
          f"{len(set(report.values())):>8} {len(set(full.values())):>9} "
          f"{count if candidate is not None else '-':>12}")
    return first_error


def main():
    parser = argparse.ArgumentParser(description="Compare exact finite Hadamard fibres.")
    parser.add_argument("--candidate", type=Path, help="frozen predictions JSON")
    parser.add_argument("--repo", type=Path, help="also run CP2 in this trusted checkout")
    args = parser.parse_args()
    candidate = read_candidate(args.candidate) if args.candidate else None
    cp2 = None
    if args.repo:
        base = args.repo / "omega_engine_one_aleph_ir/distinctions/cp2"
        cp2 = (runpy.run_path(str(base / "quotient.py"))["solve"],
               runpy.run_path(str(base / "checker.py"))["check_receipt"])
    print(" n states  initial   stable   with_xy  wrong_pairs")
    errors = [error for n in MODULI if (error := run_case(n, cp2, candidate))]
    print("Orbit and update checks passed for all 11 systems.")
    if cp2:
        print("All 11 CP2 receipts accepted and all fibres matched the orbit check.")
    if errors:
        for error in errors:
            print(error, file=sys.stderr)
        return 1
    if candidate is not None:
        print("Candidate matched every pair. This checks outputs, not discovery provenance.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError) as exc:
        print(f"Check failed: {exc}", file=sys.stderr)
        sys.exit(2)
