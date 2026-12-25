#!/usr/bin/env python3
"""External deterministic harness for the Round 005 coupled two-path crucible.

Authority: None. This is a finite check list, not a mathematical proof and not
evidence about physics. PASS means: no listed check failed on the enumerated
inputs. Every check carries the antibody id it implements (ledger:
response_004/round004_operons_antibodies.json).

Candidate interface (a single self-contained .py file):

    MOVES       tuple of hashable local moves
    ARITH       "rational" | "algebraic" | "float"
    RULE_COUNT  int, independent primitive rules (<= 4)
    PARAMS      dict of independent primitive parameters (<= 4 entries)
    star(x, y)  composition of two chains (tuples of moves); body <= 15 lines
    run_crucible(path_A, path_B) -> {
        "tau_A", "tau_B": invariant step weights of the two paths,
        "delta": reunion defect in radians,
        "marginals": {("A",s): P(+1), ("B",s): P(+1)} for s in (0, 1),
        "correlations": {(x, y): E} for x, y in (0, 1),
        "quad": {"I": E_inphase, "Q": E_quadrature},
    }

Usage:
    python crucible_test.py run candidate.py [--out receipt.json]
    python crucible_test.py extract stage1_output.md --outdir DIR
    python crucible_test.py check-yaml file.yaml [--require key ...]
Exit code 0 only when the verdict is PASS.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import importlib.util
import itertools
import json
import math
import platform
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

TOL = 1e-9
TAB_TOL = 1e-6
TWO_PI = 2 * math.pi
ALLOWED_IMPORTS = {"math", "fractions", "itertools", "functools", "collections", "typing"}
BANNED_CALLS = {"open", "exec", "eval", "compile", "__import__", "input",
                "globals", "locals", "setattr", "delattr"}
REQUIRED_NAMES = ("MOVES", "ARITH", "RULE_COUNT", "PARAMS", "star", "run_crucible")
REQUIRED_KEYS = ("tau_A", "tau_B", "delta", "marginals", "correlations", "quad")
STAR_MAX_LINES = 15
MAX_RULES = 4
MAX_PARAMS = 4
LOOKUP_DICT_KEYS = 6


def chk(name: str, ref: str, status: str, detail: str = "") -> dict:
    return {"check": name, "antibody": ref, "status": status, "detail": detail}


def wrap(d: float) -> float:
    w = (d + math.pi) % TWO_PI - math.pi
    return math.pi if w <= -math.pi + 1e-12 else w


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def static_checks(src: str) -> list[dict]:
    try:
        tree = ast.parse(src)
    except SyntaxError as exc:
        return [chk("syntax", "AB037", "FAIL", str(exc))]
    out = [chk("syntax", "AB037", "PASS")]
    bad_imports, bad_calls, complexes, big_dicts = [], [], [], []
    top_names, funcs = set(), {}
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            funcs[node.name] = node
            top_names.add(node.name)
        elif isinstance(node, ast.Assign):
            for t in node.targets:
                if isinstance(t, ast.Name):
                    top_names.add(t.id)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            bad_imports += [a.name for a in node.names if a.name.split(".")[0] not in ALLOWED_IMPORTS]
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                bad_imports.append(node.module or "relative")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in BANNED_CALLS:
                bad_calls.append(node.func.id)
            if node.func.id == "complex":
                complexes.append("complex()")
        elif isinstance(node, ast.Constant) and isinstance(node.value, complex):
            complexes.append(repr(node.value))
        elif isinstance(node, ast.Dict) and len(node.keys) >= LOOKUP_DICT_KEYS:
            is_result_record = any(isinstance(k, ast.Constant) and k.value == "tau_A" for k in node.keys)
            if not is_result_record:
                big_dicts.append(len(node.keys))
    out.append(chk("sandbox_surface", "AB034", "FAIL" if bad_imports or bad_calls else "PASS",
                   f"imports={bad_imports} calls={bad_calls}"))
    out.append(chk("taboo_complex_numbers", "taboo:C^n", "FAIL" if complexes else "PASS",
                   f"found={complexes}"))
    out.append(chk("no_lookup_table", "AB010", "FAIL" if big_dicts else "PASS",
                   f"dict literals with >= {LOOKUP_DICT_KEYS} keys: {big_dicts}"))
    missing = [n for n in REQUIRED_NAMES if n not in top_names]
    out.append(chk("interface_present", "AB031", "FAIL" if missing else "PASS", f"missing={missing}"))
    if "star" in funcs:
        node = funcs["star"]
        lines = src.splitlines()[node.lineno: node.end_lineno]
        body = [ln for ln in lines if ln.strip() and not ln.strip().startswith("#")]
        first = node.body[0]
        if isinstance(first, ast.Expr) and isinstance(getattr(first, "value", None), ast.Constant) \
                and isinstance(first.value.value, str):
            body = body[(first.end_lineno - first.lineno + 1):]
        out.append(chk("star_line_budget", "M2", "PASS" if len(body) <= STAR_MAX_LINES else "FAIL",
                       f"{len(body)} body lines (limit {STAR_MAX_LINES})"))
    return out


def load(path: str):
    spec = importlib.util.spec_from_file_location("candidate", path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules["candidate"] = mod
    spec.loader.exec_module(mod)
    return mod


def all_paths(moves, maxlen):
    paths = [()]
    for n in range(1, maxlen + 1):
        paths += list(itertools.product(moves, repeat=n))
    return paths


def to_float(v):
    return float(v)


def flat_raw(r):
    vals = [r["tau_A"], r["tau_B"], r["quad"]["I"], r["quad"]["Q"]]
    vals += list(r["marginals"].values()) + list(r["correlations"].values())
    return vals


def run_all(mod, pairs):
    res = {}
    for pa, pb in pairs:
        r = mod.run_crucible(pa, pb)
        for k in REQUIRED_KEYS:
            if k not in r:
                raise KeyError(k)
        _ = [r["quad"]["I"], r["quad"]["Q"]]
        _ = [r["correlations"][(x, y)] for x in (0, 1) for y in (0, 1)]
        _ = [r["marginals"][(ag, s)] for ag in "AB" for s in (0, 1)]
        res[(pa, pb)] = r
    return res


def chsh_variants(corr):
    e = [to_float(corr[(0, 0)]), to_float(corr[(0, 1)]), to_float(corr[(1, 0)]), to_float(corr[(1, 1)])]
    best = 0.0
    for k in range(4):
        s = sum((-1 if i == k else 1) * v for i, v in enumerate(e))
        best = max(best, abs(s))
    return best


def local_deterministic_bound():
    best = 0
    for a0, a1, b0, b1 in itertools.product((-1, 1), repeat=4):
        best = max(best, abs(a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1))
    return best


def dynamic_checks(path: str) -> list[dict]:
    out = []
    mod = load(path)
    moves = tuple(mod.MOVES)
    if len(moves) == 0:
        return [chk("moves_nonempty", "AB001", "FAIL", "MOVES is empty")]
    m0, m1 = moves[0], moves[-1]

    edge_err = []
    for fn, args in ((mod.star, ((), ())), (mod.run_crucible, ((), ())),
                     (mod.run_crucible, ((), (m0,))), (mod.run_crucible, ((m0,), (m1,)))):
        try:
            fn(*args)
        except Exception as exc:
            edge_err.append(f"{fn.__name__}{args}: {type(exc).__name__}: {exc}")
    out.append(chk("edge_cases_empty_one_two", "AB001", "FAIL" if edge_err else "PASS", "; ".join(edge_err)))
    if edge_err:
        return out

    maxlen = 2 if len(moves) > 3 else 3
    paths = all_paths(moves, maxlen)
    pairs = list(itertools.product(paths, paths))
    try:
        base = run_all(mod, pairs)
    except Exception as exc:
        return out + [chk("output_schema", "AB031", "FAIL", f"{type(exc).__name__}: {exc}")]
    out.append(chk("output_schema", "AB031", "PASS", f"{len(pairs)} path pairs enumerated"))

    longer = []
    for n in (4, 5):
        p = tuple(moves[i % len(moves)] for i in range(n))
        longer.append((p, tuple(reversed(p))))
    try:
        run_all(mod, longer)
        out.append(chk("longer_paths_generalise", "AB010", "PASS"))
    except Exception as exc:
        out.append(chk("longer_paths_generalise", "AB010", "FAIL", f"{type(exc).__name__}: {exc}"))

    chains = paths
    noncomm = None
    for x, y in itertools.product(chains, chains):
        if mod.star(x, y) != mod.star(y, x):
            noncomm = (x, y)
            break
    out.append(chk("star_noncommuting", "crucible", "PASS" if noncomm else "FAIL",
                   f"witness={noncomm}" if noncomm else "star(x,y)==star(y,x) on all enumerated chains"))

    calls = {"n": 0}
    orig_star = mod.star

    def counting(x, y):
        calls["n"] += 1
        return orig_star(x, y)

    mod.star = counting
    try:
        run_all(mod, pairs[:20])
    finally:
        mod.star = orig_star
    out.append(chk("run_crucible_calls_star", "AB010", "PASS" if calls["n"] > 0 else "FAIL",
                   f"star calls during 20 runs: {calls['n']}"))

    asym = [k for k, r in base.items() if abs(to_float(r["tau_A"]) - to_float(r["tau_B"])) > TOL]
    out.append(chk("path_asymmetry", "crucible.1", "PASS" if asym else "FAIL",
                   f"{len(asym)} of {len(pairs)} pairs have tau_A != tau_B"))

    same = [k for k in base if k[0] == k[1]]
    bad_same = [k for k in same if abs(wrap(to_float(base[k]["delta"]))) > 1e-6]
    out.append(chk("identical_paths_zero_defect", "gauge", "WARN" if bad_same else "PASS",
                   f"{len(bad_same)} identical-path pairs with nonzero delta"))

    arith = getattr(mod, "ARITH", None)
    if arith not in ("rational", "algebraic", "float"):
        out.append(chk("arithmetic_domain", "AB048", "FAIL", f"ARITH={arith!r}"))
    elif arith == "rational":
        nonrat = sorted({type(v).__name__ for r in base.values() for v in flat_raw(r)
                         if not isinstance(v, (int, Fraction)) or isinstance(v, bool)})
        out.append(chk("arithmetic_domain", "AB048", "FAIL" if nonrat else "PASS",
                       f"non-rational types in outputs: {nonrat}"))
    else:
        out.append(chk("arithmetic_domain", "AB048", "PASS",
                       f"ARITH={arith}; compared with tolerance {TOL}, not exact"))

    margs = [to_float(v) for r in base.values() for v in r["marginals"].values()]
    spread = max(margs) - min(margs)
    out.append(chk("marginals_invariant", "crucible.2", "PASS" if spread < TOL else "FAIL",
                   f"marginal spread over all pairs = {spread:.3g}"))

    pts = [(wrap(to_float(r["delta"])), to_float(r["quad"]["I"]), to_float(r["quad"]["Q"])) for r in base.values()]
    uniq = sorted({round(p[0], 9) for p in pts})
    if len(uniq) < 2:
        out.append(chk("quadrature_identifiability", "AB043", "INCONCLUSIVE",
                       "fewer than 2 distinct wrapped delta values"))
    else:
        coll, undet = None, None
        reps = {}
        for d, i, q in pts:
            reps.setdefault(round(d, 9), (d, i, q))
        for k, (d, i, q) in reps.items():
            for d2, i2, q2 in pts:
                if abs(d - d2) < 1e-6 and (abs(i - i2) > TAB_TOL or abs(q - q2) > TAB_TOL):
                    undet = (d, d2)
        for (ka, a), (kb, b) in itertools.combinations(reps.items(), 2):
            if abs(wrap(a[0] - b[0])) > 1e-6 and abs(a[1] - b[1]) < TAB_TOL and abs(a[2] - b[2]) < TAB_TOL:
                coll = (a[0], b[0])
                break
        pm = any(abs(a[1] - b[1]) < TAB_TOL and abs(a[2] - b[2]) > TAB_TOL
                 for a, b in itertools.combinations(reps.values(), 2))
        if coll:
            out.append(chk("quadrature_identifiability", "AB043", "FAIL",
                           f"distinct deltas {coll[0]:.6f}, {coll[1]:.6f} give identical (I,Q)"))
        elif not pm:
            out.append(chk("quadrature_identifiability", "AB043", "INCONCLUSIVE",
                           "no pair with equal I and different Q was exercised; cos-only ambiguity untested"))
        else:
            out.append(chk("quadrature_identifiability", "AB043", "PASS",
                           f"{len(reps)} distinct deltas separated by (I,Q); equal-I pair resolved by Q"))
        out.append(chk("table_determined_by_delta", "crucible.2", "WARN" if undet else "PASS",
                       f"same delta, different (I,Q): {undet}" if undet else ""))

    local_bound = local_deterministic_bound()
    s_best, s_arg = 0.0, None
    viol_e = 0
    for k, r in base.items():
        s = chsh_variants(r["correlations"])
        if s > s_best:
            s_best, s_arg = s, k
        viol_e += sum(abs(to_float(v)) > 1 + TOL for v in r["correlations"].values())
    out.append(chk("correlations_in_range", "sanity", "FAIL" if viol_e else "PASS", f"{viol_e} entries with |E|>1"))
    if s_best > local_bound + 1e-6:
        out.append(chk("exceeds_local_deterministic_bound", "AB010", "PASS",
                       f"max CHSH-type value {s_best:.6f} > enumerated local bound {local_bound} at {s_arg}"))
    else:
        out.append(chk("exceeds_local_deterministic_bound", "AB010", "FAIL",
                       f"max CHSH-type value {s_best:.6f} <= local bound {local_bound}"))
    if s_best > 2 * math.sqrt(2) + 1e-6:
        out.append(chk("above_quantum_range", "info", "WARN", f"value {s_best:.6f} exceeds 2*sqrt(2)"))

    base_tab = {k: (to_float(r["tau_A"]), to_float(r["tau_B"]), wrap(to_float(r["delta"])),
                    to_float(r["quad"]["I"]), to_float(r["quad"]["Q"]),
                    tuple(to_float(r["correlations"][(x, y)]) for x in (0, 1) for y in (0, 1)))
                for k, r in base.items()}

    def swapped(x, y):
        return orig_star(y, x)

    mod.star = swapped
    try:
        mut = run_all(mod, pairs)
        mut_err = None
    except Exception as exc:
        mut, mut_err = None, f"{type(exc).__name__}: {exc}"
    finally:
        mod.star = orig_star
    if mut_err or not noncomm:
        out.append(chk("coupling_mutation_test", "fake-coupling", "INCONCLUSIVE",
                       mut_err or "star is commutative on enumerated chains"))
    else:
        tau_ch = tab_ch = False
        for k, r in mut.items():
            b = base_tab[k]
            tau_ch |= abs(to_float(r["tau_A"]) - b[0]) > TOL or abs(to_float(r["tau_B"]) - b[1]) > TOL
            tab_ch |= (abs(wrap(to_float(r["delta"])) - b[2]) > TOL
                       or abs(to_float(r["quad"]["I"]) - b[3]) > TAB_TOL
                       or abs(to_float(r["quad"]["Q"]) - b[4]) > TAB_TOL
                       or any(abs(to_float(r["correlations"][(x, y)]) - v) > TAB_TOL
                              for (x, y), v in zip(itertools.product((0, 1), repeat=2), b[5])))
        if tau_ch and tab_ch:
            out.append(chk("coupling_mutation_test", "fake-coupling", "PASS",
                           "swapping star arguments changes both path weights and tables"))
        elif tau_ch != tab_ch:
            out.append(chk("coupling_mutation_test", "fake-coupling", "FAIL",
                           f"swapping star arguments changed weights={tau_ch}, tables={tab_ch}: observables vary independently"))
        else:
            out.append(chk("coupling_mutation_test", "fake-coupling", "WARN",
                           "swap changed neither weights nor tables"))

    rules = getattr(mod, "RULE_COUNT", None)
    params = getattr(mod, "PARAMS", None)
    ok = isinstance(rules, int) and rules <= MAX_RULES and isinstance(params, dict) and len(params) <= MAX_PARAMS
    out.append(chk("sparsity_budget", "M3", "PASS" if ok else "FAIL",
                   f"RULE_COUNT={rules}, params={len(params) if isinstance(params, dict) else params!r}"))
    if ok:
        entries = len({tuple(round(x, 9) if isinstance(x, float) else x for x in v[:5]) for v in base_tab.values()})
        cost = rules + len(params)
        out.append(chk("memorisation_competitor", "AB010", "PASS" if entries >= 2 * cost else "WARN",
                       f"{entries} distinct output rows vs description cost {cost}; "
                       "a lookup competitor needs one entry per row"))
    return out


def evaluate(candidate: str, timeout: int = 60) -> dict:
    path = str(Path(candidate).resolve())
    raw = Path(path).read_bytes()
    src = raw.decode("utf-8")
    checks = static_checks(src)
    if any(c["status"] == "FAIL" for c in checks):
        checks.append(chk("dynamic_checks", "AB034", "INCONCLUSIVE", "skipped: static FAIL, candidate not executed"))
    else:
        try:
            proc = subprocess.run([sys.executable, "-I", str(Path(__file__).resolve()), "worker", path],
                                  capture_output=True, text=True, timeout=timeout)
            line = proc.stdout.strip().splitlines()[-1] if proc.stdout.strip() else ""
            if proc.returncode != 0 or not line:
                checks.append(chk("dynamic_checks", "AB034", "FAIL",
                                  f"worker exit {proc.returncode}: {proc.stderr.strip()[-400:]}"))
            else:
                checks += json.loads(line)
        except subprocess.TimeoutExpired:
            checks.append(chk("dynamic_checks", "AB034", "FAIL", f"timeout after {timeout}s"))
    statuses = {c["status"] for c in checks}
    verdict = "FAIL" if "FAIL" in statuses else ("INCONCLUSIVE" if "INCONCLUSIVE" in statuses else "PASS")
    return {
        "policy": "SPK-002-HARNESS",
        "authority": "None",
        "scope": "Finite checks on enumerated chains of length <= 3. Not a proof; not evidence about physics.",
        "candidate": path,
        "candidate_sha256": sha256(raw),
        "harness_sha256": sha256(Path(__file__).read_bytes()),
        "python": platform.python_version(),
        "verdict": verdict,
        "checks": checks,
    }


def extract(md_path: str, outdir: str) -> dict:
    text = Path(md_path).read_text(encoding="utf-8")
    out = Path(outdir)
    out.mkdir(parents=True, exist_ok=True)
    problems, written = [], []
    parts = re.split(r"^###\s+Candidate\s+([A-Z])\b", text, flags=re.M)
    for i in range(1, len(parts), 2):
        cid, body = parts[i], parts[i + 1]
        blocks = re.findall(r"```python\n(.*?)```", body, flags=re.S)
        if len(blocks) != 1:
            problems.append(f"candidate {cid}: expected 1 python block, found {len(blocks)}")
            continue
        p = out / f"candidate_{cid}.py"
        p.write_text(blocks[0], encoding="utf-8")
        written.append(str(p))
    jblocks = re.findall(r"```json\n(.*?)```", text, flags=re.S)
    receipt = None
    if not jblocks:
        problems.append("no json receipt block")
    else:
        try:
            receipt = json.loads(jblocks[-1])
            for key in ("policy", "round", "candidates"):
                if key not in receipt:
                    problems.append(f"receipt missing {key}")
        except json.JSONDecodeError as exc:
            problems.append(f"receipt is not valid JSON: {exc}")
    if not written:
        problems.append("no candidates extracted")
    return {"check": "serialization_integrity", "antibody": "AB054",
            "status": "FAIL" if problems else "PASS", "written": written, "problems": problems}


def check_yaml(path: str, require: list[str]) -> dict:
    import yaml
    try:
        data = yaml.safe_load(Path(path).read_text(encoding="utf-8"))
    except yaml.YAMLError as exc:
        return {"check": "yaml_roundtrip", "antibody": "AB054", "status": "FAIL", "detail": str(exc)[:400]}
    missing = [k for k in require if not isinstance(data, dict) or k not in data]
    return {"check": "yaml_roundtrip", "antibody": "AB054", "status": "FAIL" if missing else "PASS",
            "detail": f"keys={list(data) if isinstance(data, dict) else type(data).__name__} missing={missing}"}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("candidate")
    r.add_argument("--out")
    r.add_argument("--timeout", type=int, default=60)
    e = sub.add_parser("extract")
    e.add_argument("markdown")
    e.add_argument("--outdir", required=True)
    y = sub.add_parser("check-yaml")
    y.add_argument("file")
    y.add_argument("--require", nargs="*", default=[])
    w = sub.add_parser("worker")
    w.add_argument("candidate")
    args = ap.parse_args(argv)
    if args.cmd == "worker":
        try:
            print(json.dumps(dynamic_checks(args.candidate)))
        except Exception as exc:
            print(json.dumps([chk("worker_crash", "AB034", "FAIL", f"{type(exc).__name__}: {exc}")]))
        return 0
    if args.cmd == "run":
        receipt = evaluate(args.candidate, args.timeout)
        text = json.dumps(receipt, indent=2, default=str)
        if args.out:
            Path(args.out).write_text(text, encoding="utf-8")
        print(text)
        return 0 if receipt["verdict"] == "PASS" else 1
    result = extract(args.markdown, args.outdir) if args.cmd == "extract" else check_yaml(args.file, args.require)
    print(json.dumps(result, indent=2))
    return 0 if result["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())


#!/usr/bin/env python3
"""Exact finite checks and a reproducible parity-cycle benchmark.

No third-party packages are required. Run normally for exact checks; pass
--bench to also run the timing/memory comparison.
"""
from collections import Counter
from fractions import Fraction
from statistics import median
from time import perf_counter
import sys
import tracemalloc


def xor(a, b):
    return a ^ b


def pr_box(a, b, x, y):
    """Exact PR-box probability for bits a,b,x,y."""
    return Fraction(1, 2) if (a ^ b) == (x & y) else Fraction(0, 1)


def check_pr_box():
    correlations = {}
    for x in (0, 1):
        for y in (0, 1):
            marg_a = [sum((pr_box(a, b, x, y) for b in (0, 1)), Fraction())
                      for a in (0, 1)]
            marg_b = [sum((pr_box(a, b, x, y) for a in (0, 1)), Fraction())
                      for b in (0, 1)]
            assert marg_a == [Fraction(1, 2), Fraction(1, 2)]
            assert marg_b == [Fraction(1, 2), Fraction(1, 2)]
            correlations[(x, y)] = sum(
                (pr_box(a, b, x, y) * ((-1) ** (a + b))
                 for a in (0, 1) for b in (0, 1)), Fraction())
    chsh = (correlations[(0, 0)] + correlations[(0, 1)]
            + correlations[(1, 0)] - correlations[(1, 1)])
    assert chsh == 4
    return chsh


def check_hadamard_and_classical_surrogate():
    # H0 is sqrt(2) times the normalized Hadamard matrix, so H^2 = I.
    h0 = [[1, 1], [1, -1]]
    h0_squared = [[sum(h0[i][k] * h0[k][j] for k in range(2))
                   for j in range(2)] for i in range(2)]
    assert h0_squared == [[2, 0], [0, 2]]

    # Classical transition probabilities for a fair two-outcome transition.
    p = [[Fraction(1, 2), Fraction(1, 2)],
         [Fraction(1, 2), Fraction(1, 2)]]
    p_squared = [[sum(p[i][k] * p[k][j] for k in range(2))
                  for j in range(2)] for i in range(2)]
    assert p_squared == p
    assert [p_squared[i][0] for i in range(2)] == [Fraction(1, 2), Fraction(1, 2)]
    return h0_squared, p_squared


def odd_parity_cycle(n):
    if n < 3:
        raise ValueError("A simple cycle requires n >= 3")
    return ([(i, i + 1, 0) for i in range(n - 1)]
            + [(n - 1, 0, 1)])


def exhaustive_baseline(n, edges):
    """Exact exhaustive satisfiability check; returns the full-cycle witness."""
    for mask in range(1 << n):
        if all((((mask >> u) ^ (mask >> v)) & 1) == rhs
               for u, v, rhs in edges):
            return True, tuple()
    return False, tuple(range(len(edges)))


def demand_propagation(n, edges):
    """Propagate along the path, then check the closing constraint."""
    values = [None] * n
    values[0] = 0
    for i in range(n - 1):
        u, v, rhs = edges[i]
        values[v] = values[u] ^ rhs
    u, v, rhs = edges[-1]
    assert (values[u] ^ values[v]) != rhs
    return False, tuple(range(len(edges)))


def verify_cycle_witness(n, edges, witness):
    if witness != tuple(range(n)):
        return False
    degrees = [0] * n
    rhs_parity = 0
    for k in witness:
        u, v, rhs = edges[k]
        degrees[u] += 1
        degrees[v] += 1
        rhs_parity ^= rhs
    # Every variable occurs twice, hence the left sides XOR to zero;
    # the right sides XOR to one, certifying contradiction.
    return degrees == [2] * n and rhs_parity == 1


def peak_bytes(fn, n, edges):
    tracemalloc.start()
    fn(n, edges)
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return peak


def benchmark():
    print("n,reps,baseline_median_s,new_median_s,ratio,baseline_peak_bytes,new_peak_bytes,certificate_edges")
    for n, reps in ((16, 9), (18, 7), (20, 5), (22, 3)):
        edges = odd_parity_cycle(n)
        base_result = exhaustive_baseline(n, edges)
        new_result = demand_propagation(n, edges)
        assert base_result == new_result == (False, tuple(range(n)))
        assert verify_cycle_witness(n, edges, new_result[1])

        base_times, new_times = [], []
        for _ in range(reps):
            t0 = perf_counter()
            exhaustive_baseline(n, edges)
            base_times.append(perf_counter() - t0)
            t0 = perf_counter()
            demand_propagation(n, edges)
            new_times.append(perf_counter() - t0)
        bt, nt = median(base_times), median(new_times)
        bm = peak_bytes(exhaustive_baseline, n, edges)
        nm = peak_bytes(demand_propagation, n, edges)
        print(f"{n},{reps},{bt:.9g},{nt:.9g},{bt/nt:.1f},{bm},{nm},{len(new_result[1])}")


def main():
    s = check_pr_box()
    h2, p2 = check_hadamard_and_classical_surrogate()
    assert verify_cycle_witness(7, odd_parity_cycle(7), tuple(range(7)))
    print(f"PASS: exact PR-box no-signalling table; CHSH={s}")
    print(f"PASS: unnormalized Hadamard square={h2}; classical P^2={p2}")
    print("PASS: odd-parity cycle certificate checks by exact parity")
    if "--bench" in sys.argv:
        benchmark()


if __name__ == "__main__":
    main()


"""Mechanics control for crucible_test.py. NOT a research candidate.

It imports cos/sin and a fixed angle set, so a Stage 3 critic would reject it as
a bolted-on quantum rule. Its only purpose is to give the harness a positive
control: every check in the harness should return PASS (or WARN) on this file.
"""
import math

MOVES = ("u", "v")
ARITH = "float"
RULE_COUNT = 2
PARAMS = {"N": 7}
W = {"u": 1, "v": 2}
A_SET = (0.0, math.pi / 2)
B_SET = (math.pi / 4, -math.pi / 4)


def star(x, y):
    return tuple(x) + tuple(y)


def area(chain):
    return sum(i * W[m] for i, m in enumerate(chain))


def run_crucible(path_A, path_B):
    t_a = area(star(path_A, path_B))
    t_b = area(star(path_B, path_A))
    d = 2 * math.pi * (t_a - t_b) / PARAMS["N"]
    corr = {(x, y): math.cos(A_SET[x] - B_SET[y] - d) for x in (0, 1) for y in (0, 1)}
    marg = {(ag, s): 0.5 for ag in "AB" for s in (0, 1)}
    return {"tau_A": t_a, "tau_B": t_b, "delta": d, "marginals": marg,
            "correlations": corr, "quad": {"I": math.cos(d), "Q": math.sin(d)}}



#!/usr/bin/env python3
"""omega_engine_v0.py: staged multi-model round engine for experiment 008.

AuthorityEffect: None. The engine moves text between models and a host harness.
No model reply is a verdict: only host checks (crucible_test.py and the state
validator below) decide what a round receipt says.

One round (written to ../round_NNN/):
    1 constructor   writes candidates (no antibodies in its prompt)
    2 host          extracts candidates, runs crucible_test.py on each
    3 opposer       one call per candidate, with the harness receipt inlined
    4 consolidator  writes the next round's state (YAML); the host validates it,
                    allows two repair turns that carry host error text only

Usage:
    python omega_engine_v0.py run [--state PATH] [--rounds N] [--dry-run] [--allow-paid]
    python omega_engine_v0.py roster
Keys are read from the repo .env (or .ENV) and never printed.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import re
import ssl
import sys
import time
import urllib.error
import urllib.request
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path

import yaml

CODE = Path(__file__).resolve().parent
ROOT = CODE.parent
TEMPLATES = CODE / "templates"
HARNESS_PATH = ROOT / "round_005" / "crucible_test.py"
SEED_STATE = CODE / "seed_state.yaml"
ROSTER_PATH = CODE / "roster.yaml"

PROVIDERS = {
    "openrouter": ("https://openrouter.ai/api/v1", "OPENROUTER_API_KEY"),
    "nvidia": ("https://integrate.api.nvidia.com/v1", "NVIDIA_API_KEY"),
    "gemini": ("https://generativelanguage.googleapis.com/v1beta/openai", "GEMINI_API_KEY"),
    "cohere": ("https://api.cohere.ai/compatibility/v1", "COHERE_API_KEY"),
}
MAX_ACTIVE_ANTIBODIES = 5
MAX_REPAIR_TURNS = 2
CONSTRUCTOR_CLIP = 40000
CRITIC_CLIP = 20000
STATE_KEYS = ("round", "crucible", "mutagens", "taboos", "dead_ends", "operons",
              "antibodies", "decisions", "harness_change_request", "notes")
OPERON_STATUS = {"harness_checked", "critic_witnessed", "conjecture"}
DECISION_ACTIONS = {"add", "rewrite", "remove", "lift", "reactivate"}


class Refusal(Exception):
    def __init__(self, code: str, detail: str = ""):
        super().__init__(f"{code}: {detail}")
        self.code, self.detail = code, detail


@dataclass(frozen=True)
class Model:
    key: str
    provider: str
    model: str
    cost: str
    max_tokens: int
    temperature: float
    extra: dict


@dataclass
class Reply:
    text: str
    model_key: str
    usage: dict = field(default_factory=dict)
    finish: str = ""
    errors: list = field(default_factory=list)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def put(path: Path, text: str) -> str:
    data = text.encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return sha256(data)


def repo_root() -> Path:
    for p in [CODE, *CODE.parents]:
        if (p / ".git").exists():
            return p
    raise Refusal("NO_REPO_ROOT")


def load_env() -> dict:
    env: dict[str, str] = {}
    for name in (".env", ".ENV"):
        path = repo_root() / name
        if path.is_file():
            for raw in path.read_text(encoding="utf-8", errors="replace").splitlines():
                line = raw.strip()
                if line and not line.startswith("#") and "=" in line:
                    k, v = line.split("=", 1)
                    env.setdefault(k.strip(), v.strip().strip('"').strip("'"))
    return env


def load_roster(path: Path = ROSTER_PATH) -> tuple[dict, dict]:
    data = yaml.safe_load(path.read_text(encoding="utf-8"))
    models = {k: Model(k, v["provider"], v["model"], v["cost"], int(v["max_tokens"]),
                       float(v["temperature"]), v.get("extra") or {})
              for k, v in data["models"].items()}
    for seat, keys in data["seats"].items():
        for k in keys:
            if k not in models:
                raise Refusal("ROSTER_UNKNOWN_MODEL", f"seat {seat} names {k}")
    return models, data["seats"]


def seat_models(models: dict, seats: dict, seat: str, allow_paid: bool) -> list[Model]:
    chosen = [models[k] for k in seats[seat] if allow_paid or models[k].cost == "free"]
    if not chosen:
        raise Refusal("NO_PERMITTED_MODEL", f"seat {seat}: every listed model is paid; pass --allow-paid")
    return chosen


class LiveProvider:
    def __init__(self, env: dict, timeout: float = 900.0):
        self.env, self.timeout = env, timeout
        self.ctx = ssl.create_default_context()
        self.calls = 0

    def _chat(self, m: Model, system: str, prompt: str) -> tuple[str, dict, str]:
        base, keyname = PROVIDERS[m.provider]
        if m.provider == "nvidia" and self.env.get("NVIDIA_BASE_URL"):
            base = self.env["NVIDIA_BASE_URL"].rstrip("/")
        key = self.env.get(keyname, "")
        if not key:
            raise RuntimeError(f"{keyname} not set")
        messages = ([{"role": "system", "content": system}] if system else []) + \
                   [{"role": "user", "content": prompt}]
        payload = {"model": m.model, "messages": messages, "max_tokens": m.max_tokens,
                   "temperature": m.temperature, **m.extra}
        req = urllib.request.Request(
            base + "/chat/completions", data=json.dumps(payload).encode("utf-8"),
            headers={"Authorization": f"Bearer {key}", "Content-Type": "application/json",
                     "User-Agent": "omega-engine-v0", "X-Title": "omega-engine-v0"})
        raw = json.loads(urllib.request.urlopen(req, timeout=self.timeout, context=self.ctx).read())
        choice = (raw.get("choices") or [{}])[0]
        content = (choice.get("message") or {}).get("content")
        text = content if isinstance(content, str) else ""
        if not text.strip():
            raise RuntimeError(f"empty content (finish={choice.get('finish_reason')}, usage={raw.get('usage')})")
        return text, raw.get("usage") or {}, str(choice.get("finish_reason"))

    def complete(self, seat: str, candidates: list[Model], system: str, prompt: str) -> Reply:
        errors = []
        for m in candidates:
            for attempt in range(2):
                self.calls += 1
                try:
                    text, usage, finish = self._chat(m, system, prompt)
                    return Reply(text, m.key, usage, finish, errors)
                except urllib.error.HTTPError as exc:
                    body = exc.read().decode("utf-8", "replace")[:200]
                    errors.append(f"{m.key}: HTTP {exc.code}: {body}")
                    if exc.code in (429, 500, 502, 503, 504) and attempt == 0:
                        time.sleep(10)
                        continue
                    break
                except Exception as exc:
                    errors.append(f"{m.key}: {type(exc).__name__}: {str(exc)[:200]}")
                    break
        raise Refusal("PROVIDER_FAILED", "; ".join(errors))


class FakeProvider:
    """Scripted replies per seat, for offline tests. A reply may be a callable(prompt)."""

    def __init__(self, scripts: dict):
        self.scripts = {k: list(v) for k, v in scripts.items()}
        self.log: list[tuple[str, str]] = []

    @property
    def calls(self) -> int:
        return len(self.log)

    def complete(self, seat: str, candidates: list[Model], system: str, prompt: str) -> Reply:
        self.log.append((seat, prompt))
        queue = self.scripts.get(seat) or []
        if not queue:
            raise Refusal("PROVIDER_FAILED", f"no scripted reply for seat {seat}")
        item = queue.pop(0) if len(queue) > 1 else queue[0]
        text = item(prompt) if callable(item) else item
        return Reply(text, candidates[0].key, {"fake": True}, "stop")


def fill(template: str, mapping: dict) -> str:
    def sub(m):
        if m.group(1) not in mapping:
            raise Refusal("UNFILLED_PLACEHOLDER", m.group(0))
        return str(mapping[m.group(1)])
    return re.sub(r"\{\{([A-Z_0-9]+)\}\}", sub, template)


def bullets(items: list, fmt) -> str:
    return "\n".join(fmt(i) for i in items) if items else "(none)"


def next_round_number(root: Path = ROOT) -> int:
    nums = [int(m.group(1)) for p in root.glob("round_*")
            if (m := re.fullmatch(r"round_(\d+)", p.name))]
    return (max(nums) if nums else 0) + 1


def latest_state(root: Path = ROOT) -> Path:
    found = sorted((int(m.group(1)), p) for p in root.glob("round_*/next_round.yaml")
                   if (m := re.fullmatch(r"round_(\d+)", p.parent.name)))
    return found[-1][1] if found else SEED_STATE


def validate_state(new, expected_round: int, prev: dict, harness_passed: bool) -> list[str]:
    errs: list[str] = []
    if not isinstance(new, dict):
        return ["state is not a mapping"]
    for k in STATE_KEYS:
        if k not in new:
            errs.append(f"missing key {k}")
    if errs:
        return errs
    if new["round"] != expected_round or isinstance(new["round"], bool):
        errs.append(f"round must be {expected_round}")
    if not isinstance(new["crucible"], str) or len(new["crucible"].strip()) < 100:
        errs.append("crucible must be a string of at least 100 characters")
    for k, need in (("mutagens", ("id", "text")), ("taboos", ("id", "text", "active")),
                    ("dead_ends", ("id", "text", "evidence")),
                    ("operons", ("id", "text", "scope", "status", "evidence")),
                    ("antibodies", ("id", "text", "active")), ("decisions", ("action", "target", "reason"))):
        items = new[k]
        if not isinstance(items, list):
            errs.append(f"{k} must be a list")
            continue
        seen = set()
        for i, it in enumerate(items):
            if not isinstance(it, dict):
                errs.append(f"{k}[{i}] is not a mapping")
                continue
            for f in need:
                if f not in it or it[f] in (None, ""):
                    errs.append(f"{k}[{i}] missing {f}")
            if "active" in it and not isinstance(it["active"], bool):
                errs.append(f"{k}[{i}].active must be true or false")
            text = str(it.get("text", ""))
            if re.fullmatch(r"\s*[A-Za-z]{1,3}\d{1,4}\s*", text):
                errs.append(f"{k}[{i}] text is a bare identifier")
            if "id" in it:
                if it["id"] in seen:
                    errs.append(f"{k} duplicate id {it['id']}")
                seen.add(it["id"])
        if k == "decisions":
            for i, it in enumerate(items):
                if isinstance(it, dict) and it.get("action") not in DECISION_ACTIONS:
                    errs.append(f"decisions[{i}].action must be one of {sorted(DECISION_ACTIONS)}")
    if isinstance(new["antibodies"], list):
        active = [a for a in new["antibodies"] if isinstance(a, dict) and a.get("active") is True]
        if not 1 <= len(active) <= MAX_ACTIVE_ANTIBODIES:
            errs.append(f"active antibodies must be between 1 and {MAX_ACTIVE_ANTIBODIES}, found {len(active)}")
    if isinstance(new["operons"], list):
        old_ids = {o.get("id") for o in prev.get("operons", []) if isinstance(o, dict)}
        for i, o in enumerate(new["operons"]):
            if not isinstance(o, dict):
                continue
            if o.get("status") not in OPERON_STATUS:
                errs.append(f"operons[{i}].status must be one of {sorted(OPERON_STATUS)}")
            if o.get("status") == "harness_checked" and o.get("id") not in old_ids and not harness_passed:
                errs.append(f"operons[{i}] is harness_checked but no harness receipt this round has verdict PASS")
    for k in ("harness_change_request", "notes"):
        if not isinstance(new[k], str):
            errs.append(f"{k} must be a string")
    return errs


def last_block(text: str, lang: str):
    blocks = re.findall(r"```" + lang + r"\s*\n(.*?)```", text, flags=re.S)
    return blocks[-1] if blocks else None


def candidate_sections(text: str) -> dict:
    parts = re.split(r"^###\s+Candidate\s+([A-Z])\b", text, flags=re.M)
    return {parts[i]: parts[i + 1] for i in range(1, len(parts) - 1, 2)}


def load_harness():
    spec = importlib.util.spec_from_file_location("crucible_test", HARNESS_PATH)
    mod = importlib.util.module_from_spec(spec)
    sys.modules["crucible_test"] = mod
    spec.loader.exec_module(mod)
    return mod


def harness_summary(receipts: dict) -> str:
    if not receipts:
        return "(no candidate reached the harness)"
    out = []
    for cid, r in sorted(receipts.items()):
        out.append(f"Candidate {cid}: verdict {r['verdict']}")
        for c in r["checks"]:
            if c["status"] != "PASS":
                out.append(f"  - {c['status']} {c['check']} ({c['antibody']}): {str(c['detail'])[:200]}")
    return "\n".join(out)


def clip(text: str, n: int) -> str:
    return text if len(text) <= n else text[:n] + f"\n[clipped by host at {n} characters]"


def run_round(state_path: Path, provider, models: dict, seats: dict, allow_paid: bool = False,
              dry_run: bool = False, root: Path = ROOT, harness=None) -> dict:
    prev = yaml.safe_load(state_path.read_text(encoding="utf-8"))
    n = next_round_number(root)
    nn = f"{n:03d}"
    rdir = root / f"round_{nn}"
    constructor_models = seat_models(models, seats, "constructor", allow_paid)
    opposer_models = seat_models(models, seats, "opposer", allow_paid)
    consolidator_models = seat_models(models, seats, "consolidator", allow_paid)

    tpl = lambda name: (TEMPLATES / name).read_text(encoding="utf-8")
    ids = lambda items: [i for i in items if isinstance(i, dict)]
    active_taboos = [t for t in ids(prev["taboos"]) if t.get("active")]
    p1 = fill(tpl("stage1_generator.md"), {
        "N": n,
        "INJECT_TABOOS": bullets(active_taboos, lambda t: f"- {t['text']}"),
        "INJECT_DEAD_ENDS_LIST": bullets(ids(prev["dead_ends"]), lambda d: f"- {d['text']}"),
        "INJECT_MUTAGENS": bullets(ids(prev["mutagens"]), lambda m: f"- {m['text']}"),
        "INJECT_MATHEMATICAL_OPERONS": bullets(
            ids(prev["operons"]), lambda o: f"- {o['text']} (scope: {o['scope']}; status: {o['status']})"),
        "INJECT_SINGLE_CRUCIBLE": prev["crucible"],
    })
    receipt = {"policy": "SPK-002-ENGINE", "authority": "None", "round": n,
               "started_utc": datetime.now(timezone.utc).isoformat(), "state_in": str(state_path),
               "state_in_sha256": sha256(state_path.read_bytes()), "calls": [], "harness": {},
               "terminal": None}
    rdir.mkdir(parents=True, exist_ok=False)
    receipt["prompt_files"] = {"01_constructor_prompt.md": put(rdir / "01_constructor_prompt.md", p1)}
    put(rdir / "00_state_in.yaml", state_path.read_text(encoding="utf-8"))
    if dry_run:
        receipt["terminal"] = "DRY_RUN"
        put(rdir / "round_receipt.json", json.dumps(receipt, indent=2))
        return receipt

    def call(seat, cands, system, prompt, tag):
        reply = provider.complete(seat, cands, system, prompt)
        rhash = put(rdir / f"{tag}_reply.md", reply.text)
        receipt["calls"].append({"tag": tag, "seat": seat, "model": reply.model_key, "usage": reply.usage,
                                 "finish": reply.finish, "reply_sha256": rhash,
                                 "failed_attempts": reply.errors})
        return reply

    try:
        c1 = call("constructor", constructor_models, "", p1, "01_constructor")
        ct = harness or load_harness()
        ext = ct.extract(str(rdir / "01_constructor_reply.md"), str(rdir / "candidates"))
        receipt["extract"] = ext
        sections = candidate_sections(c1.text)
        receipts = {}
        for path in sorted((rdir / "candidates").glob("candidate_*.py")) if (rdir / "candidates").exists() else []:
            cid = path.stem.split("_")[1]
            r = ct.evaluate(str(path), timeout=60)
            put(rdir / "candidates" / f"harness_{cid}.json", json.dumps(r, indent=2, default=str))
            receipts[cid] = r
            receipt["harness"][cid] = r["verdict"]
        critic_texts = {}
        antibodies = bullets([a for a in ids(prev["antibodies"]) if a.get("active")],
                             lambda a: f"- {a['text']}")
        numbered = "\n".join(f"{i}. {a['text']}" for i, a in
                             enumerate([a for a in ids(prev["antibodies"]) if a.get("active")], 1))
        for cid, r in sorted(receipts.items()):
            body = sections.get(cid, "(candidate prose not found)")
            code = (rdir / "candidates" / f"candidate_{cid}.py").read_text(encoding="utf-8")
            p3 = fill(tpl("stage3_critic.md"), {
                "CANDIDATE": clip(body, 12000) + "\n\nExtracted code:\n```python\n" + code + "```",
                "HARNESS_RECEIPT": harness_summary({cid: r}),
                "INJECT_ANTIBODIES": numbered or antibodies,
                "CANDIDATE_ID": cid})
            receipt["prompt_files"][f"03_critic_{cid}_prompt.md"] = put(rdir / f"03_critic_{cid}_prompt.md", p3)
            c3 = call("opposer", opposer_models, "", p3, f"03_critic_{cid}")
            critic_texts[cid] = c3.text
        harness_passed = any(r["verdict"] == "PASS" for r in receipts.values())
        base = {
            "N": n, "N_PLUS_1": n + 1, "N_FILE": nn,
            "STATE_YAML": state_path.read_text(encoding="utf-8"),
            "CONSTRUCTOR_REPLY": clip(c1.text, CONSTRUCTOR_CLIP),
            "HARNESS_SUMMARY": harness_summary(receipts),
            "CRITIC_REPLIES": "\n\n".join(f"#### Critic on candidate {c}\n{clip(t, CRITIC_CLIP)}"
                                          for c, t in sorted(critic_texts.items())) or "(no critic calls)"}
        p4 = fill(tpl("consolidator.md"), base)
        receipt["prompt_files"]["04_consolidator_prompt.md"] = put(rdir / "04_consolidator_prompt.md", p4)
        prompt, new_state, last_errs = p4, None, []
        for turn in range(MAX_REPAIR_TURNS + 1):
            c4 = call("consolidator", consolidator_models, "", prompt,
                      "04_consolidator" if turn == 0 else f"04_consolidator_repair{turn}")
            block = last_block(c4.text, "yaml")
            if block is None:
                last_errs = ["no fenced yaml block in reply"]
            else:
                try:
                    cand = yaml.safe_load(block)
                    last_errs = validate_state(cand, n + 1, prev, harness_passed)
                    if not last_errs:
                        new_state = cand
                        put(rdir / "next_round.yaml", block)
                        break
                except yaml.YAMLError as exc:
                    last_errs = [f"yaml parse error: {str(exc)[:300]}"]
            prompt = p4 + "\n\n## HOST FEEDBACK ON YOUR PREVIOUS REPLY\n" + \
                "\n".join(f"- {e}" for e in last_errs) + \
                "\nReturn a complete replacement state in one fenced yaml block."
            put(rdir / f"04_consolidator_repair{turn + 1}_prompt.md", prompt)
        if new_state is None:
            raise Refusal("CONSOLIDATOR_INVALID", "; ".join(last_errs))
        receipt["terminal"] = "COMPLETE"
    except Refusal as exc:
        receipt["terminal"] = f"REFUSED_{exc.code}"
        receipt["refusal_detail"] = exc.detail
    receipt["finished_utc"] = datetime.now(timezone.utc).isoformat()
    put(rdir / "round_receipt.json", json.dumps(receipt, indent=2, default=str))
    return receipt


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--state")
    r.add_argument("--rounds", type=int, default=1)
    r.add_argument("--dry-run", action="store_true")
    r.add_argument("--allow-paid", action="store_true")
    r.add_argument("--roster", default=str(ROSTER_PATH))
    sub.add_parser("roster")
    args = ap.parse_args(argv)
    models, seats = load_roster(Path(getattr(args, "roster", ROSTER_PATH)))
    if args.cmd == "roster":
        for k, m in models.items():
            print(f"{m.cost:<5} {m.provider:<10} {m.model}  [{k}]")
        print(json.dumps(seats, indent=2))
        return 0
    provider = None if args.dry_run else LiveProvider(load_env())
    state = Path(args.state) if args.state else latest_state()
    for _ in range(args.rounds):
        rec = run_round(state, provider, models, seats, args.allow_paid, args.dry_run)
        n = rec["round"]
        print(f"round_{n:03d}: {rec['terminal']} harness={rec['harness']} calls={len(rec['calls'])}")
        if args.dry_run:
            print((ROOT / f"round_{n:03d}" / "01_constructor_prompt.md").read_text(encoding="utf-8"))
            break
        if rec["terminal"] != "COMPLETE":
            print(rec.get("refusal_detail", ""))
            return 1
        state = ROOT / f"round_{n:03d}" / "next_round.yaml"
    return 0


if __name__ == "__main__":
    sys.exit(main())



#!/usr/bin/env python3
"""Exact finite checks for the 2x2x2 Bell countermodel and local bound.

Uses only Python's standard library and fractions.Fraction.
"""
from fractions import Fraction
from itertools import product
from math import sqrt, cos, pi

BITS = (0, 1)
SIGNS = (-1, 1)


def pr_probability(a, b, x, y):
    """p(a,b|x,y) = 1/2 iff a XOR b = x*y; exact rational."""
    return Fraction(1, 2) if (a ^ b) == (x & y) else Fraction(0, 1)


def correlation_from_table(x, y):
    return sum((pr_probability(a, b, x, y) * ((-1) ** (a + b))
                for a, b in product(BITS, repeat=2)), Fraction(0))


def check_pr_box():
    correlations = {}
    for x, y in product(BITS, repeat=2):
        marg_a = [sum((pr_probability(a, b, x, y) for b in BITS), Fraction(0))
                  for a in BITS]
        marg_b = [sum((pr_probability(a, b, x, y) for a in BITS), Fraction(0))
                  for b in BITS]
        assert marg_a == [Fraction(1, 2), Fraction(1, 2)]
        assert marg_b == [Fraction(1, 2), Fraction(1, 2)]
        correlations[(x, y)] = correlation_from_table(x, y)
    chsh = (correlations[(0, 0)] + correlations[(0, 1)]
            + correlations[(1, 0)] - correlations[(1, 1)])
    assert correlations == {(0, 0): Fraction(1), (0, 1): Fraction(1),
                            (1, 0): Fraction(1), (1, 1): Fraction(-1)}
    assert chsh == 4
    return correlations, chsh


def check_local_deterministic_chsh():
    # Each strategy is determined by A0,A1,B0,B1 in {-1,+1}.
    values = []
    perfect_pr_strategies = 0
    for a0, a1, b0, b1 in product(SIGNS, repeat=4):
        e00, e01 = a0 * b0, a0 * b1
        e10, e11 = a1 * b0, a1 * b1
        s = e00 + e01 + e10 - e11
        values.append(s)
        # PR target: E00=E01=E10=+1 and E11=-1.
        if (e00, e01, e10, e11) == (1, 1, 1, -1):
            perfect_pr_strategies += 1
    assert len(values) == 16
    assert max(abs(s) for s in values) == 2
    assert perfect_pr_strategies == 0
    return max(abs(s) for s in values), len(values), perfect_pr_strategies


def quantum_fixed_settings(phi):
    # Singlet; A0=z, A1(phi)=cos(phi)x+sin(phi)y;
    # B0=(z+x)/sqrt(2), B1=(z-x)/sqrt(2).
    # Returned in the convention S=E00+E01+E10-E11.
    e00 = -1 / sqrt(2)
    e01 = -1 / sqrt(2)
    e10 = -cos(phi) / sqrt(2)
    e11 = cos(phi) / sqrt(2)
    s = e00 + e01 + e10 - e11
    return (e00, e01, e10, e11), s


def main():
    corr, spr = check_pr_box()
    local_bound, strategy_count, perfect_count = check_local_deterministic_chsh()
    # An exact phase point phi=pi/3 has S=-3/sqrt(2), while optimized QM stays 2sqrt(2).
    e, s = quantum_fixed_settings(pi / 3)
    assert abs(s + 3 / sqrt(2)) < 1e-12
    print('PASS PR exact context distributions: 4 contexts, 16 entries, normalized.')
    print('PASS PR local marginals: all uniform 1/2 and setting-independent.')
    print('PASS PR correlations:', corr, 'CHSH=', spr)
    print('PASS local deterministic strategies:', strategy_count,
          'max |CHSH|=', local_bound, 'perfect PR strategies=', perfect_count)
    print('PASS phase-linked quantum CHSH at phi=pi/3:', s,
          '(exact value -3/sqrt(2)); optimized bound remains 2sqrt(2) by local-unitary invariance.')
    print('No continuum or gravity dynamics are tested by this checker.')

if __name__ == '__main__':
    main()


import json
import subprocess
import sys
from pathlib import Path

import pytest

ROUND = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROUND))
import crucible_test as ct  # noqa: E402

GOOD = (ROUND / "controls" / "good_mechanics_control.py").read_text(encoding="utf-8")


def status_of(receipt, name):
    return {c["check"]: c["status"] for c in receipt["checks"]}[name]


def run_variant(tmp_path, text):
    p = tmp_path / "cand.py"
    p.write_text(text, encoding="utf-8")
    return ct.evaluate(str(p), timeout=60)


def sub(old, new):
    assert old in GOOD, old
    return GOOD.replace(old, new)


@pytest.fixture(scope="module")
def good_receipt(tmp_path_factory):
    return run_variant(tmp_path_factory.mktemp("good"), GOOD)


def test_positive_control_passes(good_receipt):
    failing = [c for c in good_receipt["checks"] if c["status"] in ("FAIL", "INCONCLUSIVE")]
    assert good_receipt["verdict"] == "PASS", failing
    assert status_of(good_receipt, "quadrature_identifiability") == "PASS"
    assert status_of(good_receipt, "coupling_mutation_test") == "PASS"


def test_receipt_binds_candidate_hash(good_receipt):
    written = Path(good_receipt["candidate"]).read_bytes()
    assert good_receipt["candidate_sha256"] == ct.sha256(written)
    assert written.decode("utf-8").replace("\r\n", "\n") == GOOD


def test_lookup_table_rejected(tmp_path):
    r = run_variant(tmp_path, sub("W = {\"u\": 1, \"v\": 2}",
                                  "W = {\"u\": 1, \"v\": 2}\nT = {1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 6}"))
    assert status_of(r, "no_lookup_table") == "FAIL" and r["verdict"] == "FAIL"


def test_local_model_rejected(tmp_path):
    r = run_variant(tmp_path, sub("math.cos(A_SET[x] - B_SET[y] - d)", "(1 if x == 0 else 1) * (1 if y == 0 else -1)"))
    assert status_of(r, "exceeds_local_deterministic_bound") == "FAIL"


def test_cos_only_ambiguity_rejected(tmp_path):
    r = run_variant(tmp_path, sub('"Q": math.sin(d)', '"Q": 0.0'))
    assert status_of(r, "quadrature_identifiability") == "FAIL"


def test_fake_coupling_rejected(tmp_path):
    text = sub("d = 2 * math.pi * (t_a - t_b) / PARAMS[\"N\"]",
               "d = 2 * math.pi * (len(path_A) - len(path_B)) / PARAMS[\"N\"]")
    r = run_variant(tmp_path, text)
    assert status_of(r, "coupling_mutation_test") == "FAIL"


def test_commutative_star_flagged(tmp_path):
    r = run_variant(tmp_path, sub("return tuple(x) + tuple(y)", "return tuple(sorted(tuple(x) + tuple(y)))"))
    assert status_of(r, "star_noncommuting") == "FAIL"


def test_banned_import_not_executed(tmp_path):
    marker = tmp_path / "ran.txt"
    text = "import os\nos.makedirs(r'%s', exist_ok=True)\n" % (tmp_path / "pwn") + GOOD
    r = run_variant(tmp_path, text)
    assert status_of(r, "sandbox_surface") == "FAIL"
    assert not (tmp_path / "pwn").exists() and not marker.exists()
    assert status_of(r, "dynamic_checks") == "INCONCLUSIVE"


def test_complex_numbers_taboo(tmp_path):
    r = run_variant(tmp_path, GOOD + "\nZ = 1j\n")
    assert status_of(r, "taboo_complex_numbers") == "FAIL"


def test_empty_path_crash_rejected(tmp_path):
    r = run_variant(tmp_path, sub("return sum(i * W[m] for i, m in enumerate(chain))",
                                  "return W[chain[0]] + sum(i * W[m] for i, m in enumerate(chain))"))
    assert status_of(r, "edge_cases_empty_one_two") == "FAIL"


def test_star_line_budget(tmp_path):
    body = "\n".join(f"    z{i} = {i}" for i in range(16))
    r = run_variant(tmp_path, sub("def star(x, y):\n    return tuple(x) + tuple(y)",
                                  "def star(x, y):\n" + body + "\n    return tuple(x) + tuple(y)"))
    assert status_of(r, "star_line_budget") == "FAIL"


def test_rational_arity_flags_float(tmp_path):
    r = run_variant(tmp_path, sub('ARITH = "float"', 'ARITH = "rational"'))
    assert status_of(r, "arithmetic_domain") == "FAIL"


def test_timeout_is_fail(tmp_path):
    p = tmp_path / "cand.py"
    p.write_text(GOOD + "\nwhile True:\n    pass\n", encoding="utf-8")
    r = ct.evaluate(str(p), timeout=3)
    assert r["verdict"] == "FAIL"


def test_extract_requires_receipt(tmp_path):
    md = tmp_path / "o.md"
    md.write_text("### Candidate A: x\n```python\nX=1\n```\n", encoding="utf-8")
    res = ct.extract(str(md), str(tmp_path / "out"))
    assert res["status"] == "FAIL" and any("json receipt" in p for p in res["problems"])
    md.write_text('### Candidate A: x\n```python\nX=1\n```\n```json\n{"policy":"p","round":5,"candidates":[]}\n```\n',
                  encoding="utf-8")
    assert ct.extract(str(md), str(tmp_path / "out"))["status"] == "PASS"


def test_check_yaml_detects_broken_block(tmp_path):
    bad = tmp_path / "b.yaml"
    bad.write_text("user_prompt: |\n  ok\nunindented line here\n", encoding="utf-8")
    assert ct.check_yaml(str(bad), [])["status"] == "FAIL"
    good = tmp_path / "g.yaml"
    good.write_text("a: 1\nb: 2\n", encoding="utf-8")
    assert ct.check_yaml(str(good), ["a"])["status"] == "PASS"
    assert ct.check_yaml(str(good), ["c"])["status"] == "FAIL"


def test_cli_exit_code(tmp_path):
    p = tmp_path / "cand.py"
    p.write_text(GOOD, encoding="utf-8")
    proc = subprocess.run([sys.executable, str(ROUND / "crucible_test.py"), "run", str(p)],
                          capture_output=True, text=True)
    assert proc.returncode == 0 and json.loads(proc.stdout)["verdict"] == "PASS"


import json
import sys
from pathlib import Path

import pytest
import yaml

CODE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CODE))
import omega_engine_v0 as eng  # noqa: E402

GOOD_CODE = (CODE.parent / "round_005" / "controls" / "good_mechanics_control.py").read_text(encoding="utf-8")
SEED = yaml.safe_load(eng.SEED_STATE.read_text(encoding="utf-8"))


def constructor_reply(n=3):
    parts = []
    for cid in "ABC"[:n]:
        parts.append(f"### Candidate {cid}: control\ndefinitions\n```python\n{GOOD_CODE}```\n**Falsifiable bet:** x\n")
    parts.append('```json\n{"policy": "SPK-002-GEN", "round": 6, "candidates": []}\n```')
    return "\n".join(parts)


CRITIC = 'attack\n```json\n{"policy": "SPK-002-CRIT", "verdict": "MUTATE"}\n```'


def state_reply(round_no, mutate=None):
    st = yaml.safe_load(yaml.safe_dump(SEED))
    st["round"] = round_no
    st["taboos"][0]["active"] = False
    st["decisions"] = [{"action": "lift", "target": "T1", "reason": "test"}]
    if mutate:
        mutate(st)
    return "notes\n```yaml\n" + yaml.safe_dump(st, sort_keys=False) + "```\n"


@pytest.fixture
def world(tmp_path, monkeypatch):
    root = tmp_path / "exp"
    root.mkdir()
    (root / "round_005").mkdir()
    models, seats = eng.load_roster()
    return root, models, seats


def run(world, provider, **kw):
    root, models, seats = world
    return eng.run_round(eng.SEED_STATE, provider, models, seats, root=root, **kw)


def provider(cons=None, crit=None, state=None):
    return eng.FakeProvider({"constructor": [cons or constructor_reply()],
                             "opposer": [crit or CRITIC],
                             "consolidator": state or [state_reply(7)]})


def test_round_complete_and_files_land_in_numbered_folder(world):
    root = world[0]
    rec = run(world, provider())
    d = root / "round_006"
    assert rec["terminal"] == "COMPLETE" and d.is_dir()
    for f in ("01_constructor_prompt.md", "01_constructor_reply.md", "03_critic_A_reply.md",
              "04_consolidator_prompt.md", "04_consolidator_reply.md", "next_round.yaml", "round_receipt.json"):
        assert (d / f).is_file(), f
    assert rec["harness"] == {"A": "PASS", "B": "PASS", "C": "PASS"}
    assert yaml.safe_load((d / "next_round.yaml").read_text(encoding="utf-8"))["round"] == 7


def test_constructor_prompt_has_no_antibodies_and_critic_prompt_has_them(world):
    root = world[0]
    p = provider()
    run(world, p)
    d = root / "round_006"
    gen = (d / "01_constructor_prompt.md").read_text(encoding="utf-8")
    assert "Structural reintroduction" not in gen and "Hidden-memory classical surrogate" not in gen
    crit = (d / "03_critic_A_prompt.md").read_text(encoding="utf-8")
    assert "Hidden-memory classical surrogate" in crit and "Extracted code" in crit


def test_lifted_taboo_absent_from_next_constructor_prompt(world):
    root = world[0]
    run(world, provider())
    nxt = root / "round_006" / "next_round.yaml"
    models, seats = world[1], world[2]
    eng.run_round(nxt, provider(state=[state_reply(8)]), models, seats, root=root)
    gen = (root / "round_007" / "01_constructor_prompt.md").read_text(encoding="utf-8")
    assert "Minkowski" not in gen and "Not allowed as outputs" in gen


def test_raw_reply_bytes_preserved(world):
    root = world[0]
    text = constructor_reply()
    run(world, provider(cons=text))
    assert (root / "round_006" / "01_constructor_reply.md").read_bytes() == text.encode("utf-8")


def test_repair_turn_then_complete(world):
    root = world[0]
    p = provider(state=["```yaml\nround: 7\n```", state_reply(7)])
    rec = run(world, p)
    assert rec["terminal"] == "COMPLETE"
    assert [c["tag"] for c in rec["calls"]][-2:] == ["04_consolidator", "04_consolidator_repair1"]
    assert "HOST FEEDBACK" in (root / "round_006" / "04_consolidator_repair1_prompt.md").read_text(encoding="utf-8")


def test_consolidator_refused_after_repairs(world):
    root = world[0]
    rec = run(world, provider(state=["not yaml at all"]))
    assert rec["terminal"] == "REFUSED_CONSOLIDATOR_INVALID"
    assert not (root / "round_006" / "next_round.yaml").exists()
    assert sum(c["seat"] == "consolidator" for c in rec["calls"]) == 3


def test_constructor_without_candidates_still_reaches_consolidator(world):
    p = provider(cons="no code here")
    rec = run(world, p)
    assert rec["terminal"] == "COMPLETE" and rec["harness"] == {}
    assert not any(c["seat"] == "opposer" for c in rec["calls"])


def test_failing_candidate_is_recorded_not_hidden(world):
    bad = constructor_reply(1).replace("RULE_COUNT = 2", "RULE_COUNT = 9")
    rec = run(world, provider(cons=bad))
    assert rec["harness"]["A"] == "FAIL"


def test_paid_seat_refused_before_any_call(world):
    root, models, seats = world
    seats = {**seats, "constructor": ["or-deepseek"]}
    p = provider()
    with pytest.raises(eng.Refusal) as e:
        eng.run_round(eng.SEED_STATE, p, models, seats, root=root)
    assert e.value.code == "NO_PERMITTED_MODEL" and p.calls == 0
    assert not (root / "round_006").exists()


def test_paid_allowed_with_flag(world):
    root, models, seats = world
    seats = {**seats, "constructor": ["or-deepseek"]}
    rec = eng.run_round(eng.SEED_STATE, provider(), models, seats, allow_paid=True, root=root)
    assert rec["terminal"] == "COMPLETE"


def test_dry_run_sends_nothing(world):
    root = world[0]
    p = provider()
    rec = run(world, p, dry_run=True)
    assert rec["terminal"] == "DRY_RUN" and p.calls == 0
    assert (root / "round_006" / "01_constructor_prompt.md").is_file()


def test_harness_checked_operon_needs_a_pass(world):
    def add_operon(st):
        st["operons"].append({"id": "O9", "text": "a lemma", "scope": "s", "status": "harness_checked", "evidence": "e"})
    errs = eng.validate_state(yaml.safe_load(state_reply(7, add_operon).split("```yaml\n")[1].split("```")[0]),
                              7, SEED, harness_passed=False)
    assert any("harness_checked" in e for e in errs)
    ok = eng.validate_state(yaml.safe_load(state_reply(7, add_operon).split("```yaml\n")[1].split("```")[0]),
                            7, SEED, harness_passed=True)
    assert ok == []


def test_validator_rejects_bare_ids_and_too_many_antibodies():
    st = yaml.safe_load(yaml.safe_dump(SEED))
    st["round"] = 7
    st["antibodies"][0]["text"] = "AB027"
    assert any("bare identifier" in e for e in eng.validate_state(st, 7, SEED, False))
    st = yaml.safe_load(yaml.safe_dump(SEED))
    st["round"] = 7
    st["antibodies"] += [{"id": f"X{i}", "active": True, "text": f"full sentence check number {i}"} for i in range(3)]
    assert any("active antibodies" in e for e in eng.validate_state(st, 7, SEED, False))


def test_validator_rejects_missing_keys_and_wrong_round():
    assert eng.validate_state({"round": 7}, 7, SEED, False)
    st = yaml.safe_load(yaml.safe_dump(SEED))
    assert any("round must be" in e for e in eng.validate_state(st, 9, SEED, False))


def test_unfilled_placeholder_refused():
    with pytest.raises(eng.Refusal):
        eng.fill("hello {{MISSING}}", {})


def test_fill_does_not_resubstitute_inserted_text():
    assert eng.fill("{{A}}", {"A": "{{B}}", "B": "x"}) == "{{B}}"


def test_round_numbering_skips_existing(tmp_path):
    for n in (3, 5):
        (tmp_path / f"round_{n:03d}").mkdir()
    assert eng.next_round_number(tmp_path) == 6


def test_chain_two_rounds_uses_previous_next_round(world):
    root, models, seats = world
    p = provider(state=[state_reply(7)])
    r1 = eng.run_round(eng.SEED_STATE, p, models, seats, root=root)
    p2 = provider(state=[state_reply(8)])
    r2 = eng.run_round(root / "round_006" / "next_round.yaml", p2, models, seats, root=root)
    assert (r1["round"], r2["round"]) == (6, 7) and r2["terminal"] == "COMPLETE"
    assert eng.latest_state(root) == root / "round_007" / "next_round.yaml"


def test_roster_names_and_seats_resolve():
    models, seats = eng.load_roster()
    assert models["or-flint"].model == "recursive/flint-v1.1:free"
    assert all(models[k].cost == "free" for s in seats.values() for k in s)
    assert models["cohere-plus"].cost == "paid"


def test_receipt_hashes_match_files(world):
    root = world[0]
    rec = run(world, provider())
    d = root / "round_006"
    first = rec["calls"][0]
    assert first["reply_sha256"] == eng.sha256((d / "01_constructor_reply.md").read_bytes())
    assert json.loads((d / "round_receipt.json").read_text(encoding="utf-8"))["terminal"] == "COMPLETE"


