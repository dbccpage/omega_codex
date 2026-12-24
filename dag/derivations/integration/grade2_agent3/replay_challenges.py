"""Replay the pinned PFP examples and judge sets with their original checker modules."""
import argparse
import ast
import hashlib
import importlib
import json
from pathlib import Path
import re
import sys

PIN = "8050c66900899771766f33e8f5fdd200b7dd9120"


def replay(root):
    base = root / "workflows/tasks/certified_challenges"
    sys.path.insert(0, str(base))
    evidence = {"revision": PIN, "cases": [], "sources": {}}
    for challenge in ("c022", "c024", "c027"):
        folder, = base.glob(challenge + "_*")
        def module(name):
            return importlib.import_module(folder.name + "." + name)
        solve = module("reference_solver.solver").solve
        exact = module("judge_packet.checkers.exact_checker")
        independent = module("judge_packet.checkers.independent_checker")
        paths = sorted(folder.glob("participant_packet/examples/c022_ex0[1-4]*.json")) if challenge == "c022" else sorted(folder.glob("judge_packet/cases/*.json"))
        for path in paths:
            obj = json.loads(path.read_bytes())
            case = obj.get("input", obj)
            answer = solve(case)
            record = {"file": str(path.relative_to(base)), "sha256": hashlib.sha256(path.read_bytes()).hexdigest(), "status": answer.get("status")}
            if challenge == "c027":
                record["exact"] = exact.verify_exact(case, answer)[0]
                try:
                    ok, _, details = independent.verify_independent(case, answer)
                    record["independent"] = ok
                except independent.IndependentVerificationUnavailable as exc:
                    record["independent"] = exc.code
                record["witness"] = answer.get("certificate", {}).get("kind")
                record["colourable"] = answer.get("colourable")
                if case.get("dimension") in (3, 4) and len(case["vectors"]) <= 60:
                    parsed = module("reference_solver.ray_merger").parse_and_merge_rays(case["dimension"], case["vectors"])
                    if parsed[0]: record["merged_rays"] = len(parsed[2])
            else:
                record["exact"] = exact.check_certificate(case, answer)["verdict"] == "PASS"
                record["independent"] = independent.independent_check_certificate(case, answer)["verdict"] == "PASS"
                record["witness"] = answer.get("witness", {}).get("kind")
                if challenge == "c022":
                    record.update(distance=answer["distance"], logical=answer["logical"], generators=case["generators"], qubits=case["num_qubits"])
                elif record["witness"] == "cut_rank":
                    record.update(case=case, certificate=answer["witness"])
                elif "sequence" in answer:
                    record["witness"] = "sequence"
            evidence["cases"].append(record)
        for path in [folder / "CHALLENGE.md", *sorted(folder.glob("reference_solver/*.py")), *sorted(folder.glob("judge_packet/checkers/*.py"))]:
            evidence["sources"][str(path.relative_to(base))] = hashlib.sha256(path.read_bytes()).hexdigest()
    return evidence


def verify_lean_inputs(cases, source):
    """Check the inputs to the Lean proofs against the labelled PFP replay."""
    def neighbors(count, edges):
        rows = [0] * count
        for u, v in edges:
            rows[u] |= 1 << v
            rows[v] |= 1 << u
        return rows

    expected_cuts = {}
    codes = {}
    code_names = {5: "fiveQubit", 7: "steane", 9: "shor", 8: "eightQubit"}
    for row in cases:
        if row.get("witness") == "cut_rank":
            graph, cert = row["case"], row["certificate"]
            n = graph["num_vertices"]
            expected_cuts[graph["id"]] = (
                neighbors(n, graph["g"]), neighbors(n, graph["g_prime"]),
                cert["subset"], (cert["rank_g"], cert["rank_g_prime"]),
            )
        if "generators" in row:
            n = row["qubits"]
            codes[code_names[n]] = ([list(g.removeprefix("+")) for g in row["generators"]],
                                    n, row["distance"], list(row["logical"]))

    block = source.split("def cutWitnesses : List CutWitness := [", 1)[1].split("set_option", 1)[0]
    actual_cuts = {}
    for line in block.strip().splitlines():
        match = re.fullmatch(r"\s*⟨([^⟩]+)⟩(?:,|\])\s*-- (\w+)\s*", line)
        if match is None or match[2] in actual_cuts:
            raise ValueError(f"Unlabelled or duplicated Lean cut witness: {line}")
        actual_cuts[match[2]] = ast.literal_eval(match[1])
    if len(expected_cuts) != 14 or actual_cuts != expected_cuts:
        raise ValueError("Lean graphs, cuts, ranks or case names differ from the C024 replay")

    if set(codes) != set(code_names.values()):
        raise ValueError("C022 replay does not cover the four Lean stabilizer examples")
    for name, expected in codes.items():
        declaration = re.search(rf"^def {name} := (.*)$", source, re.M)
        arguments = re.search(rf"codeCheck {name} (\d+) (\d+) (\[.*?\]) = true", source)
        if declaration is None or arguments is None:
            raise ValueError(f"Missing Lean C022 input for {name}")
        actual = (ast.literal_eval(declaration[1]), int(arguments[1]), int(arguments[2]),
                  ast.literal_eval(arguments[3]))
        if actual != expected:
            raise ValueError(f"Lean generators, qubits, distance or logical word differ for {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="read-only PFP checkout at " + PIN)
    args = parser.parse_args()
    actual = replay(args.checkout.resolve())
    expected = json.loads(Path(__file__).with_name("challenge_replay.json").read_bytes())
    if actual != expected:
        raise SystemExit("Source hashes, case set or checker observations differ from the pinned receipt")
    lean = Path(__file__).resolve().parents[4] / "fm/lean/Derivations/Reasoning/GradeTwo/SourceChecks.lean"
    verify_lean_inputs(actual["cases"], lean.read_text(encoding="utf-8"))
    print(f"{len(actual['cases'])} case replays and {len(actual['sources'])} pinned source hashes match")
