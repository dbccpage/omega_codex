"""Reconstruct the finite input receipt from the two pinned, read-only source trees."""
import argparse
import gzip
import hashlib
import json
import subprocess
import sys
from pathlib import Path

PFP = "8050c66900899771766f33e8f5fdd200b7dd9120"
L57 = "217130a61a1c591d42f746f7508ffa27b6f7b03b"
WIRE = Path("pfp/infrastructure/tower_evidence/level_engine/v1/payload/wired_handshakes")
CATALOG = "workflows/tasks/certified_challenges/c044_finite_group_identification/catalog/small_groups_catalog.json"
PROBES = "research/identification_dual/receipts/full/identification_dual_full.json.gz"
OUT = Path(__file__).with_name("finite_inputs.json")


def check_fixture_owners(pfp):
    recovered = OUT.parent.parent / "recovered_sources/external_sources/anomalon/lean4/research_programs/level_engine"
    for payload, name in [("use_once_terms", "UseOnceTerms"), ("isolated_roots", "IsolatedRoots")]:
        original = pfp / WIRE.parent / payload / "lean" / (name + ".lean")
        if original.read_bytes() != (recovered / (name + ".lean")).read_bytes():
            raise ValueError(f"Omega fixture owner differs from the pinned PFP source for {name}")


def tables(rows, gap):
    result = []
    for row in rows:
        if row["id"] not in ([18, 4], [32, 21], [32, 45], [64, 182]):
            continue
        table = row["table"]
        permutations = [[row[g] + 1 for row in table] for g in range(len(table))]
        # Right regular permutations identify the group independently of the supplied name.
        script = f"g:=Group(List({permutations},PermList));;Print(Size(g),\" \",IdGroup(g),\"\\n\");QUIT;"
        run = subprocess.run([gap, "-q", "--nointeract", "-c", script],
                             capture_output=True, text=True, check=True)
        size, ident = run.stdout.strip().split(" ", 1)
        if int(size) != len(table):
            raise ValueError(f"unexpected regular group size for {row['name']}")
        result.append(dict(name=row["name"], printed=row["id"], small_group=json.loads(ident),
                           table_sha256=hashlib.sha256(bytes(v for line in table for v in line)).hexdigest()))
    return result


def wires(pfp):
    def read(name):
        return json.loads((pfp / WIRE / name).read_bytes())
    fixtures = {f["id"]: f["structure"]["tuples"] for f in read("instance.json")["fixtures"]}
    mutation = read("mutation.json")
    fixtures[mutation["id"]] = [row for row in fixtures[mutation["of"]]
                                 if row not in mutation["remove_tuples"]] + mutation["add_tuples"]
    expected = read("expect.json")
    return {name: dict(tuples=rows, verdict=expected[name]["code"]) for name, rows in fixtures.items()}


def probes(l57):
    raw = gzip.decompress((l57 / PROBES).read_bytes())
    receipt = json.loads((l57 / "research/identification_dual/receipts/identification_dual.json").read_bytes())
    if hashlib.sha256(raw).hexdigest() != receipt["full_export"]["sha256_uncompressed"]:
        raise ValueError("probe export digest differs from the sealed receipt")
    return [dict(genesis=row["genesis"], measure=row["measure"],
                 pairs=[dict(pair=p["pair"], items=p["min_cost"][0]) for p in row["pairs"]])
            for row in json.loads(raw)["probes"]["pairs"] if row["reading"] == "R"]


def squares(l57):
    sys.path.insert(0, str(l57 / "research/m109_obstruction_homology"))
    import homology
    import exactness
    import movegraph
    graph = movegraph.build()
    pure = [q for q in homology.extract_pure_squares(graph, exactness.commuting_squares(graph)) if q.is_pure]
    witnesses = []
    for name in ("rule_span", "width_at_admission", "empty_admission", "mention_deficit"):
        w = exactness.edge_weights(graph, name)
        for q in pure:
            edges = [*q.route_left, *q.route_right]
            a, b, c, d = (w[i] for i in edges)
            if a + b != c + d:
                witnesses.append(dict(cost=name, edges=edges, weights=[a, b, c, d],
                                      vertices=[[graph.edges[i].source, graph.edges[i].target] for i in edges]))
                break
    return dict(vertices=len(graph.states), edges=len(graph.edges), pure=len(pure), witnesses=witnesses)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pfp", type=Path)
    parser.add_argument("l57", type=Path)
    parser.add_argument("--gap", default="gap")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for path, rev in [(args.pfp, PFP), (args.l57, L57)]:
        actual = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        if actual != rev or subprocess.run(["git", "-C", path, "diff", "--quiet", "HEAD"]).returncode:
            raise ValueError(f"{path} must be a clean checkout of {rev}")
    check_fixture_owners(args.pfp)
    data = dict(wires=wires(args.pfp), tables=tables(json.loads((args.pfp / CATALOG).read_bytes()), args.gap),
                probes=probes(args.l57), target7=squares(args.l57.resolve()))
    if args.write:
        OUT.write_text(json.dumps(data, separators=(",", ":"), indent=1) + "\n")
    elif data != json.loads(OUT.read_bytes()):
        raise ValueError("input receipt differs")


if __name__ == "__main__":
    main()
