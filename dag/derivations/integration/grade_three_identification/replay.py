"""Project the pinned identification-dual trees and probe records onto the five finite claims."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import gzip
import hashlib
from itertools import combinations, permutations, product
import json
from pathlib import Path
import subprocess

PIN = "217130a61a1c591d42f746f7508ffa27b6f7b03b"
FULL = "research/identification_dual/receipts/full/identification_dual_full.json.gz"
SHA = "ce6254c38fd5bf7613ed21d9b876fef17e57f433ff1aba53e499dc3d71090f4b"
HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[3] / "fm/lean/ProofChecks/Reasoning/GradeThree/Identification.lean"
GENESES = [f"g{i:02d}" for i in range(19)]
MEASURES = ["mu1", "mu2"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def classes(regime):
    n = len(regime["data"])
    profiles = [set() for _ in range(n)]
    insts = {(f, tuple(xs)) for f, xs in regime["insts"]}
    for f, arity in enumerate(regime["forms"]):
        for context in product(range(-1, n), repeat=arity):
            if -1 not in context:
                continue
            for d, profile in enumerate(profiles):
                filled = tuple(d if x == -1 else x for x in context)
                if f in regime["rules"] or (f, filled) in insts:
                    profile.add((f, context))
    return len(set(map(frozenset, profiles)))


def orbit_representatives(regime):
    # After the switch both requirement stores are empty. Exactly the datum
    # permutations extending to a form bijection act on unordered pairs.
    n = len(regime["data"])
    forms = regime["forms"]
    insts = {(f, tuple(xs)) for f, xs in regime["insts"]}
    rules = set(regime["rules"])
    actions = []
    for pi in permutations(range(n)):
        for phi in permutations(range(len(forms))):
            if (all(forms[i] == forms[j] for i, j in enumerate(phi))
                and {phi[f] for f in rules} == rules
                and {(phi[f], tuple(pi[d] for d in xs)) for f, xs in insts} == insts):
                actions.append(pi)
                break
    return {min(tuple(sorted((pi[i], pi[j]))) for pi in actions)
            for i, j in combinations(range(n), 2)}


def graph(tree):
    nodes = {n["id"]: n for n in tree["nodes"]}
    require(len(nodes) == len(tree["nodes"]), "duplicate node")
    outgoing = defaultdict(list)
    for edge in tree["edges"]:
        require(edge["parent"] in nodes and edge["child"] in nodes, "dangling edge")
        outgoing[edge["parent"]].append(edge)
    reached = set()
    frontier = [0]
    while frontier:
        u = frontier.pop()
        if u not in reached:
            reached.add(u)
            frontier.extend(e["child"] for e in outgoing[u])
    require(reached == nodes.keys(), "unreachable node")
    return nodes, outgoing


def plain(tree, reversal):
    nodes, outgoing = graph(tree)
    n = len(nodes[0]["regime"]["data"])
    observed = {i: classes(row["regime"]) for i, row in nodes.items()}
    require(all(observed[i] == row["classes"] for i, row in nodes.items()), "profile classes")
    hist = Counter()
    for edge in tree["edges"]:
        require(edge["challenge"].startswith("identify("), "unexpected challenge")
        u, v = edge["parent"], edge["child"]
        require(observed[v] < observed[u], "class count did not fall")
        kinds = [item["kind"] for item in edge["response"]]
        require(edge["cost"][0] == len(kinds), "edge cost differs from item count")
        hist["edges"] += 1
        hist["rule"] += "rule_all" in kinds
        hist["alone"] += kinds == ["rule_all"]
        hist["forms"] += "form" in kinds

    @lru_cache(None)
    def longest(i):
        return max((1 + longest(e["child"]) for e in outgoing[i]), default=0)

    leaves = {i for i in nodes if not outgoing[i]}
    require(leaves == set(reversal), "missing or extra fixpoint probe")
    bad_leaves = sum(nodes[i]["status"] != "terminal_all_collapsed" or observed[i] != 1 for i in leaves)
    costs, bad_forms, ruled = [], 0, 0
    for i in leaves:
        orbits = reversal[i]
        reps = [tuple(o["pair"]) for o in orbits]
        require(len(set(reps)) == len(reps) and set(reps) == orbit_representatives(nodes[i]["regime"]),
                "reversal orbit coverage")
        for o in orbits:
            diags = o["class_diagnostics"]
            require(o["answerable"] and len(diags) == o["iso_classes"] > 0, "missing minimum class")
            costs.append(o["min_cost"][0])
            for diag in diags:
                bad_forms += not (diag["fresh_form"] and "form" in diag["kinds"])
                ruled += diag["instantiates_ruled_form"]
    return ([hist[k] for k in ("edges", "rule", "alone", "forms")],
            [n, longest(0), len(leaves), bad_leaves],
            [len(costs), min(costs), max(costs), bad_forms, ruled])


def alternating(tree):
    nodes, outgoing = graph(tree)
    states = {}
    for i, node in nodes.items():
        reg = node["regime"]
        n = len(reg["data"])
        instances = {(f, tuple(xs)) for f, xs in reg["insts"]}
        by_form = Counter(f for f, _ in instances)
        saturated = sum(f not in reg["rules"] and by_form[f] == n ** arity
                        for f, arity in enumerate(reg["forms"]))
        states[i] = (len(reg["rules"]), saturated)
    fresh = sum(item["kind"] == "datum" for e in tree["edges"] for item in e["response"])
    require(all(len(node["regime"]["data"]) == len(nodes[0]["regime"]["data"]) for node in nodes.values()),
            "datum cardinality changed")
    falls = sum(states[e["child"]][0] < states[e["parent"]][0] for e in tree["edges"])

    @lru_cache(None)
    def cycles(i, previous):
        """Report flat cycles and those lacking a new instance-saturated form."""
        flat = unexplained = 0
        for e in outgoing[i]:
            prior = previous
            if e["challenge"] == "switch" and nodes[i]["mode"] == "identify":
                current = states[i]
                if prior is not None and current[0] == prior[0]:
                    flat += 1
                    unexplained += current[1] <= prior[1]
                prior = current
            a, b = cycles(e["child"], prior)
            flat += a
            unexplained += b
        return flat, unexplained

    leaves = [node for i, node in nodes.items() if not outgoing[i]]
    require(all(node["status"] in ("frontier_guard", "completed") for node in leaves), "unexpected alternating leaf")
    flat, unexplained = cycles(0, None)
    return [fresh, falls, int(flat > 0), unexplained]


def project(full):
    trees = {(t["genesis"], t["measure"], t["reading"], t["alternate"]): t for t in full["trees"]}
    require(len(full["trees"]) == len(trees) == 114, "tree coverage")
    reversal = defaultdict(dict)
    for r in full["probes"]["reversal"]:
        by_node = reversal[r["genesis"], r["measure"]]
        require(r["node"] not in by_node, "duplicate reversal")
        by_node[r["node"]] = r["orbits"]
    probes = {(b["genesis"], b["measure"]): b["pairs"] for b in full["probes"]["pairs"] if b["reading"] == "P"}
    expected = {(g, m) for g in GENESES for m in MEASURES}
    require(set(reversal) == set(probes) == expected, "probe genesis or measure coverage")
    rows = []
    for genesis in GENESES:
        a, b = [trees[genesis, m, "R", False] for m in MEASURES]
        def topology(t):
            return (t["nodes"], [{k: v for k, v in e.items() if k != "cost"} for e in t["edges"]])
        require(topology(a) == topology(b), "transition graph differs between measures")
        for m in MEASURES:
            minima, branches, reversals = plain(trees[genesis, m, "R", False], reversal[genesis, m])
            t = trees[genesis, m, "P", False]
            nodes, outgoing = graph(t)
            root = nodes[0]
            pairs = probes[genesis, m]
            required = set(map(tuple, root["regime"]["reqs"]))
            targets = [tuple(p["pair"]) for p in pairs]
            require(len(targets) == len(set(targets)) and
                    set(targets) == set(combinations(range(len(root["regime"]["data"])), 2)),
                    "persistent pair coverage")
            require(all(p["required_separation"] == (tuple(p["pair"]) in required) for p in pairs),
                    "persistent pair store differs")
            free = [z for z in probes[genesis, m] if not z["required_separation"] and not z["identifiable_within_bounds"]]
            if genesis == "g05":
                r = root["regime"]
                require(r["forms"] == [2] and r["rules"] == [] and r["insts"] == [[0, [1, 1]], [0, [1, 2]]]
                        and r["reqs"] == [[0, 2], [1, 2]] and any(z["pair"] == [0, 1] for z in free),
                        "binary counterexample differs")
            persistent = [len(nodes), len(outgoing[0]), int(root["status"] == "terminal_no_response"), len(free)]
            cycle = alternating(trees[genesis, m, "R", True])
            graph_data = json.dumps(topology(trees[genesis, m, "R", False]), sort_keys=True, separators=(",", ":")).encode()
            graph_hash = hashlib.sha256(graph_data).hexdigest()
            rows.append((genesis, m, graph_hash, [minima, branches, reversals, persistent, cycle]))
    return rows


def render(rows):
    return "\n".join(f'  ⟨"{g}", "{m}", "{digest}", ' + ", ".join("⟨" + ", ".join(map(str, vs)) + "⟩" for vs in row) +
                     ("⟩," if i + 1 < len(rows) else "⟩") for i, (g, m, digest, row) in enumerate(rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="19L57G1 checkout containing the pinned commit")
    args = parser.parse_args()
    data = gzip.decompress(subprocess.check_output(["git", "-C", args.checkout, "show", f"{PIN}:{FULL}"]))
    require(hashlib.sha256(data).hexdigest() == SHA, "unexpected full export hash")
    result = render(project(json.loads(data)))
    body = LEAN.read_text().split("def runs : List Run := [\n", 1)[1].split("\n]", 1)[0]
    require(body == result, "Lean inputs differ from the recovered trees")
    print("All 38 indexed Lean input rows agree with the pinned transition and probe records.")
