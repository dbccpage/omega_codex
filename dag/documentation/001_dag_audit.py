"""Sprint 0 structural census, not a gate or proof replay.

Run from the repository root: python3 -I dag/documentation/001_dag_audit.py
Synthetic negative controls: python3 -I dag/documentation/001_dag_audit.py --self-test
"""

import collections
import graphlib
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import unittest

Counter = collections.Counter


def audit(nodes, edges, v1):
    """Check the graph and a limited v1/v2 parity contract without mutating either."""
    by_id = {n["id"]: n for n in nodes}
    by_edge = {e["edge_id"]: e for e in edges}
    incoming = {i: Counter() for i in by_id}
    outgoing = {i: Counter() for i in by_id}
    parents = {i: set() for i in by_id}
    everything = {i: set() for i in by_id}
    dangling = 0
    for e in edges:
        src, dst, eid = e["from_id"], e["to_id"], e["edge_id"]
        if src not in by_id or dst not in by_id:
            dangling += 1
            continue
        outgoing[src][eid] += 1
        incoming[dst][eid] += 1
        everything[dst].add(src)
        if e["is_deductive"]:
            parents[dst].add(src)
    bad_links = sum(
        Counter(n["outgoing_edge_ids"]) != outgoing[i]
        or Counter(n["incoming_edge_ids"]) != incoming[i]
        for i, n in by_id.items()
    )
    v1_nodes = {n["id"]: n for n in v1["nodes"]}

    def triples(xs, src="from_id", dst="to_id"):
        return Counter((e[src], e["kind"], e[dst]) for e in xs)

    v1_edges = triples(v1["edges"], "from", "to")  # v1 names its endpoints from/to

    def order(graph):
        try:
            return list(graphlib.TopologicalSorter(graph).static_order())
        except graphlib.CycleError:
            return None

    all_order, deductive_order = order(everything), order(parents)
    defects = {
        "duplicate_node_ids": len(nodes) - len(by_id),
        "duplicate_edge_ids": len(edges) - len(by_edge),
        "dangling_edges": dangling,
        "nodes_with_wrong_backlinks": bad_links,
        "all_edge_cycle": int(all_order is None),
        "deductive_cycle": int(deductive_order is None),
        "v1_duplicate_node_ids": len(v1["nodes"]) - len(v1_nodes),
        "v1_v2_node_id_difference": len(set(v1_nodes) ^ set(by_id)),
        "v1_v2_node_content_difference": sum(
            any((v1_nodes[i].get(k) or []) != (by_id[i].get(k) or [])  # v1 omits empty lists
                for k in ("statement", "holds_on", "defines_terms"))
            for i in v1_nodes.keys() & by_id.keys()
        ),
        "v1_v2_edge_triple_difference": sum((triples(edges) - v1_edges).values())
        + sum((v1_edges - triples(edges)).values()),
        "statement_hash_mismatch": sum(
            hashlib.sha256(n["statement"].encode("utf-8")).hexdigest()
            != n["statement_sha256"] for n in nodes
        ),
    }
    depth, below = {}, set()
    if deductive_order is not None and not dangling:
        for v in deductive_order:
            depth[v] = 1 + max((depth[p] for p in parents[v]), default=-1)
            if any(p in below or by_id[p]["status_detail"] == "OPEN_PROOF_OBLIGATION"
                   for p in parents[v]):
                below.add(v)
    return {
        "nodes": len(nodes), "edges": len(edges),
        "defects": defects,
        "buckets": dict(Counter(n["bucket"] for n in nodes)),
        "edge_kinds": dict(Counter(e["kind"] for e in edges)),
        "edge_gate_status": dict(Counter(e["gate_status"] for e in edges)),
        "node_gate_status": dict(Counter(n["gate_status"] for n in nodes)),
        "edges_with_terms_docs": sum(bool(e["edge_terms_docs"]) for e in edges),
        "empty_holds_on": sum(not n["holds_on"] for n in nodes),
        "max_deductive_depth": max(depth.values(), default=None),
        "derived_with_open_deductive_ancestor_ids": sorted(
            i for i in below if by_id[i]["bucket"] == "DERIVED"
        ) if deductive_order is not None and not dangling else None,
    }


def git(*args):
    return subprocess.check_output(["git", *args])


def main():
    # The census uses tracked paths and a clean tracked DAG/paper working tree.
    # It is not a hash-level artifact receipt verification.
    revision = git("rev-parse", "HEAD").decode().strip()
    if git("status", "--porcelain", "--untracked-files=no", "--",
           "dag/v2", "dag/derivation_dag.json", "atlas"):
        raise SystemExit("tracked DAG/paper changes: run at a clean revision")
    tracked = set(git("ls-tree", "-r", "--name-only", "-z", revision)
                  .decode("utf-8").rstrip("\x00").split("\x00"))

    def read(path):
        return json.loads(Path(path).read_text(encoding="utf-8"))

    def load(prefix):
        return [read(p) for p in sorted(tracked)
                if p.startswith(prefix) and p.endswith(".json")]

    nodes, edges = load("dag/v2/nodes/"), load("dag/v2/edges/")
    if not nodes or not edges:
        raise SystemExit("missing committed node or edge inventory")
    v1 = read("dag/derivation_dag.json")
    result = audit(nodes, edges, v1)
    manifest = read("dag/v2/manifest.json")
    v1_bytes = git("show", f"{revision}:dag/derivation_dag.json")
    result["defects"]["manifest_v1_hash_mismatch"] = int(
        hashlib.sha256(v1_bytes).hexdigest() != manifest["migrated_from_v1_sha256"])
    result["defects"]["manifest_count_mismatch"] = sum(
        manifest["counts"][k] != result[k] for k in ("nodes", "edges"))
    result["revision"] = revision
    for kind in ("lean_decl", "rust_check", "local_disk"):
        paths = {a.get("file") or a.get("path") for n in nodes for a in n["artifacts"]
                 if a["kind"] == kind}
        paths.discard(None)
        result[kind] = {
            "distinct_paths": len(paths),
            "not_in_committed_tree": sum(p not in tracked for p in paths),
        }
    papers = sorted(p for p in tracked if p.startswith("atlas/") and p.endswith("/paper.md"))
    hits = [set(re.findall(r"\b(?:DER|OWE|TFQ)-\d+\b", Path(p).read_text(encoding="utf-8")))
            for p in papers]
    mentioned = set().union(*hits)
    known = {n["id"] for n in nodes}
    result["paper_id_mentions"] = {
        "papers": len(papers),
        "papers_with_regex_hits": sum(map(bool, hits)),
        "distinct_resolved_ids": len(mentioned & known),
        "unresolved_matches": sorted(mentioned - known),
    }
    print(json.dumps(result, indent=2, sort_keys=True))
    return int(any(result["defects"].values()))


class AuditTests(unittest.TestCase):
    def setUp(self):
        def node(i, incoming, outgoing):
            return dict(id=i, statement=i, statement_sha256=hashlib.sha256(i.encode()).hexdigest(),
                        holds_on=["T"], defines_terms=[], incoming_edge_ids=incoming,
                        outgoing_edge_ids=outgoing, bucket="DERIVED", gate_status="LEGACY_UNATTESTED",
                        status_detail="OPEN_PROOF_OBLIGATION" if i == "A" else "OTHER")
        self.nodes = [node("A", [], ["E"]), node("B", ["E"], [])]
        self.edges = [dict(edge_id="E", from_id="A", to_id="B", kind="derives",
                           is_deductive=True, edge_terms_docs=[], gate_status="LEGACY_UNATTESTED")]
        v1_edges = [{"from": e["from_id"], "to": e["to_id"], "kind": e["kind"]} for e in self.edges]
        self.v1 = json.loads(json.dumps({"nodes": self.nodes, "edges": v1_edges}))
        for n in self.v1["nodes"]:
            del n["defines_terms"]  # as v1 does when the list is empty

    def check(self):
        return audit(self.nodes, self.edges, self.v1)

    def test_valid(self):
        r = self.check()
        self.assertFalse(any(r["defects"].values()))
        self.assertEqual(r["max_deductive_depth"], 1)
        self.assertEqual(r["derived_with_open_deductive_ancestor_ids"], ["B"])

    def test_extra_duplicate_and_misowned_backlinks(self):
        for links in (["E"], ["E", "E"], ["ghost"]):
            with self.subTest(links=links):
                self.nodes[0]["incoming_edge_ids"] = links
                self.assertEqual(self.check()["defects"]["nodes_with_wrong_backlinks"], 1)

    def test_dangling(self):
        self.edges[0]["to_id"] = "C"
        self.assertEqual(self.check()["defects"]["dangling_edges"], 1)
        self.assertIsNone(self.check()["max_deductive_depth"])

    def test_same_count_edge_change(self):
        self.v1["edges"][0]["kind"] = "extends_to"
        self.assertEqual(self.check()["defects"]["v1_v2_edge_triple_difference"], 2)

    def test_statement_and_hash(self):
        self.nodes[0]["statement"] = "changed"
        self.assertEqual(self.check()["defects"]["v1_v2_node_content_difference"], 1)
        self.assertEqual(self.check()["defects"]["statement_hash_mismatch"], 1)

    def test_cycle(self):
        self.edges.append(dict(self.edges[0], edge_id="F", from_id="B", to_id="A"))
        self.assertEqual(self.check()["defects"]["all_edge_cycle"], 1)
        self.assertEqual(self.check()["defects"]["deductive_cycle"], 1)
        self.assertIsNone(self.check()["max_deductive_depth"])

    def test_duplicate_ids(self):
        self.nodes.append(self.nodes[0])
        self.edges.append(self.edges[0])
        self.assertEqual(self.check()["defects"]["duplicate_node_ids"], 1)
        self.assertEqual(self.check()["defects"]["duplicate_edge_ids"], 1)


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        unittest.main(argv=[sys.argv[0]])
    elif not sys.argv[1:]:
        sys.exit(main())
    else:
        sys.exit("usage: 001_dag_audit.py [--self-test]")
