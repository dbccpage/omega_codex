"""Replay two immutable source excerpts and the retired normal-form implementation."""
import argparse
import csv
import hashlib
import ast
import json
import subprocess
import sys
import textwrap
from pathlib import Path

HERE = Path(__file__).resolve().parent
REV = "8050c66900899771766f33e8f5fdd200b7dd9120"
HEADER = "workflows/tasks/certified_challenges/c055_assignment_with_potentials/CHALLENGE.md"
EVALUATOR = "workflows/wf22_certified_cost_ladder/pilots/certified_ladder/hypothesis_evaluator.py"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def excerpts(checkout):
    def read(path):
        return subprocess.check_output(
            ["git", "-C", str(checkout), "show", f"{REV}:{path}"]
        ).decode("utf-8")
    evaluator = read(EVALUATOR)
    cls = next(n for n in ast.parse(evaluator).body if isinstance(n, ast.ClassDef)
               and n.name == "CertifiedLadderEvaluator")
    method = next(n for n in cls.body if isinstance(n, ast.FunctionDef) and n.name == "run_self_test")
    return {"heading": read(HEADER).splitlines()[:3],
            "method": textwrap.dedent("\n".join(evaluator.splitlines()[method.lineno-1:method.end_lineno]))}


def check_excerpts(records):
    require(records["heading"] == ["# C053: Assignment Problems with Dual Potentials", "",
            "> Planned as C053; the package was built as C055."], "OWE-6376 heading")
    fn, = ast.parse(records["method"]).body
    verdicts, = [n.value for n in fn.body if isinstance(n, ast.AnnAssign)
                 and n.target.id == "verdicts"]
    require(fn.name == "run_self_test" and len(verdicts.elts) == 14 and
            isinstance(verdicts.elts[0], ast.Name) and verdicts.elts[0].id == "v0",
            "OWE-6399 verdict vector")
    assignments = {n.targets[0].id: n.value for n in fn.body if isinstance(n, ast.Assign)
                   and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)}
    require(ast.unparse(assignments["p0_receipt"]) == "self.execute_p0_gate_controls()"
            and ast.unparse(assignments["v0"]) == "self.evaluate_h0_gate_controls(p0_receipt.item_results)",
            "OWE-6399 separate H0 receipt")
    values = []
    for i, call in enumerate(verdicts.elts[1:], 1):
        require(isinstance(call, ast.Call) and not call.keywords and
                isinstance(call.func, ast.Attribute) and isinstance(call.func.value, ast.Name)
                and call.func.value.id == "self" and call.func.attr.startswith(f"evaluate_h{i}_"),
                f"OWE-6399 scorer H{i}")
        values.append([ast.literal_eval(arg) for arg in call.args])
    require(values[:2] == [[.40,.65,.04,.035,30], [{1:.45,3:.60,5:.72,8:.72}]], "OWE-6399 controls")
    last = fn.body[-1]
    require(isinstance(last, ast.Return) and ast.unparse(last.value) == "build_evaluation_report(verdicts)",
            "OWE-6399 report source")


def check_normal_forms(root):
    source = root / "atlas/papers/080_simplex_normal_forms_source/code/python"
    table = root / "dag/derivations/10_snf_retirement/inventory/normal_forms.tsv"
    with table.open() as rows:
        pins = {r["path"]: r["sha256"] for r in csv.DictReader(rows, delimiter="\t")}
    for path in ("../../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/ir_kernel.py", "../../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/ir_wiring.py", "../../../../atlas/ANA-005-SMPLX/000_normal_forms/code/python/normal_forms/tower/parser.py"):
        require(hashlib.sha256((source / path).read_bytes()).hexdigest() == pins[path],
                f"archive differs from SNF inventory: {path}")
    sys.path.insert(0, str(source))
    from normal_forms.ir_kernel import NFKernelSpec
    from normal_forms.ir_wiring import (TERMINAL_SEVERITY_RANK, evaluate_wiring_dag,
            join_canonical_terminals, leaf_pass, par_passes)
    from normal_forms.tower import parser
    fn = next(n for n in ast.parse(Path(parser.__file__).read_text()).body
              if isinstance(n, ast.FunctionDef) and n.name == "_parse_single_packet")
    branches = [n for n in fn.body if isinstance(n, ast.If)]
    require(ast.unparse(branches[0].test) == "cur.peek(3) == 'op<'" and
            ast.unparse(branches[0].body[0]) == "cur.advance(3)" and
            ast.unparse(branches[1].test) == "cur.peek() == '<'", "OWE-7603 prefix priority")
    for s in ("op<>", "op<<x>>", "op<op<>>"):
        require(isinstance(parser.parse_packet(s), parser.App), "OWE-7603 application")
    try:
        parser.parse_packet("op<op<>><x>")
    except parser.SyntaxError:
        pass
    else:
        raise ValueError("parser consumed a trailing packet")
    require(set(TERMINAL_SEVERITY_RANK.values()) == set(range(7)), "terminal ranks")
    for a in TERMINAL_SEVERITY_RANK:
        for b in TERMINAL_SEVERITY_RANK:
            require(join_canonical_terminals([a,b]) == max((a,b), key=TERMINAL_SEVERITY_RANK.get),
                    "OWE-7605 terminal join")
    rows = [dict(id="a",x=0,y=1,v=3), dict(id="b",x=0,y=1,v=4)]
    def leaf(col):
        return leaf_pass(NFKernelSpec("test."+col, "id", ("v",), (col,), ("v",)))
    def result(left, right):
        r = evaluate_wiring_dag(par_passes(leaf(left),leaf(right)),rows)
        return r.canonical_terminal, [w.collapsed_image for w in r.counterexamples]
    t, ab = result("x","y")
    u, ba = result("y","x")
    require(t == u and ab == [(0,), (1,)] and ba == [(1,), (0,)], "OWE-7605 tied witness keys")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--pfp", type=Path)
    ap.add_argument("--root", type=Path, required=True)
    args = ap.parse_args()
    records = json.loads((HERE / "source_excerpts.json").read_bytes())
    if args.pfp:
        require(records == excerpts(args.pfp), "pinned PFP excerpts differ")
    check_excerpts(records)
    check_normal_forms(args.root)
