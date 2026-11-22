"""Check the compiled Lean fixture values against the recovered input receipt."""
import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def integer(value):
    if type(value) is not int:
        raise ValueError(f"expected an integer, got {value!r}")
    return str(value)


def literal(values):
    return "[" + ", ".join(values) + "]"


def verify(receipt):
    data = json.loads(receipt.read_bytes())
    code = ["import Reasoning.GradeTwo.FiniteEvidence", "open Reasoning.GradeTwo.FiniteEvidence"]
    for name, field in [("printed", "printed"), ("identified", "small_group")]:
        pairs = [f"({integer(size)}, {integer(group)})"
                 for size, group in (table[field] for table in data["tables"])]
        code.append(f"example : {name} = {literal(pairs)} := rfl")

    witnesses = data["target7"]["witnesses"]
    names = ["rule_span", "width_at_admission", "empty_admission", "mention_deficit"]
    if [w["cost"] for w in witnesses] != names:
        raise ValueError("unexpected square witness order")
    squares = []
    for witness in witnesses:
        edges = []
        for index, (a, b), weight in zip(witness["edges"], witness["vertices"],
                                         witness["weights"], strict=True):
            edges.append("⟨" + ", ".join(map(integer, (index, a, b, weight))) + "⟩")
        squares.append("⟨" + ", ".join(edges) + "⟩")
    code.append(f"example : costWitnesses = {literal(squares)} := rfl")

    for name in ["mu1", "mu2"]:
        rows = sorted((r for r in data["probes"] if r["measure"] == name), key=lambda r: r["genesis"])
        if [r["genesis"] for r in rows] != [f"g{i:02}" for i in range(19)]:
            raise ValueError(f"unexpected genesis states for {name}")
        costs = [literal(integer(p["items"]) for p in r["pairs"]) for r in rows]
        code.append(f"example : {name} = {literal(costs)} := rfl")

    with tempfile.TemporaryDirectory() as tmp:
        check = Path(tmp) / "CompareInputs.lean"
        check.write_text("\n".join(code) + "\n", encoding="utf-8")
        env = os.environ.copy()
        env["LEAN_PATH"] = str(ROOT / ".lake/grade_two_agent_5/lib/lean")
        subprocess.run(["lean", check], env=env, cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path, nargs="?", default=HERE / "finite_inputs.json")
    verify(parser.parse_args().receipt)
