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
