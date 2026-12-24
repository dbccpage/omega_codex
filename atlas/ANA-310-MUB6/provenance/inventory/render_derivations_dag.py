"""Verify the MUB dependency record and render its Markdown reading edition."""

import argparse
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess

EXPERIMENT = Path(__file__).resolve().parents[1]
ROOT = EXPERIMENT.parents[3]
DAG_DIR = EXPERIMENT / "_dag"
DAG = DAG_DIR / "derivations_dag.json"
PAPER = DAG_DIR / "derivations_dag.md"


def unique_object(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("repeated key in the MUB DAG")
    return result


def verify(dag, *, source_files, read):
    nodes = {node["id"]: node for node in dag["nodes"]}
    if len(nodes) != len(dag["nodes"]):
        raise ValueError("repeated claim ID")
    claims = set(re.findall(r"^## (MUB-\d+)\b", (EXPERIMENT / "paper_claim_ledger.md").read_text(), re.M))
    for path in [dag["supersedes"], *dag["related_dags"]]:
        if path not in source_files and not (ROOT / path).is_file():
            raise ValueError(f"missing related record: {path}")
    for name, node in nodes.items():
        deps = node["depends_on"]
        if len(set(deps)) != len(deps) or set(deps) - nodes.keys():
            raise ValueError(f"bad dependency list for {name}")
        if node.get("dependency_mode", "all") not in {"all", "any"}:
            raise ValueError(f"unknown dependency mode for {name}")
        if not node.get("holds_on") or set(node.get("claim_ids", [])) - claims:
            raise ValueError(f"missing terms or unknown paper claim for {name}")
        for path in node["evidence_paths"]:
            if path not in source_files and not (ROOT / path).exists():
                raise ValueError(f"missing evidence for {name}: {path}")
        for source in node.get("source_interfaces", []):
            path = source["path"]
            if path not in node["evidence_paths"]:
                raise ValueError(f"undeclared source for {name}: {path}")
            text = read(path)
            for identifier in source["names"]:
                pattern = r"\b(?:fn|theorem|lemma|structure|def)\s+" + re.escape(identifier) + r"\b"
                if not re.search(pattern, text):
                    raise ValueError(f"missing declaration {identifier} in {path}")
    tuple(TopologicalSorter({name: node["depends_on"] for name, node in nodes.items()}).static_order())
    if dag["target_node"] not in nodes:
        raise ValueError("unknown global witness target")
    for name in dag["fourier_witness_route"]:
        if name not in nodes:
            raise ValueError(f"unknown Fourier route step {name}")
    route = dag["preferred_compression_route"]
    for name in [*route["local_inputs"], route["blocking_obligation"], *route["conclusion"]]:
        if name not in nodes:
            raise ValueError(f"unknown local route step {name}")
    in_deg = {name: 0 for name in nodes}
    for node in dag["nodes"]:
        for dep in node["depends_on"]:
            in_deg[dep] += 1
    isolated = [name for name, node in nodes.items() if not node["depends_on"] and in_deg[name] == 0]
    if isolated:
        raise ValueError(f"isolated DAG nodes without edges: {', '.join(isolated)}")
    imported_statuses = {"IMPORTED", "IMPORTED_AND_LOCAL", "PROVED_WITH_IMPORTED_RESULTS", "CONDITIONAL"}
    for zero_import_root in ("GOAL-N6-EQ-3", "GOAL-EXH", "GOAL-GLOBAL-GAP-LOCAL"):
        if zero_import_root in nodes:
            seen = set()
            stack = [zero_import_root]
            while stack:
                cur = stack.pop()
                if cur in seen:
                    continue
                seen.add(cur)
                if nodes[cur]["status"] in imported_statuses:
                    raise ValueError(
                        f"zero-import cone for {zero_import_root} reaches imported node {cur} ({nodes[cur]['status']})"
                    )
                stack.extend(nodes[cur]["depends_on"])
    if "zero_import_routes_to_n6_eq_3" in dag:
        zr = dag["zero_import_routes_to_n6_eq_3"]
        for key in (zr.get("target"), zr.get("convergence_gate")):
            if key not in nodes:
                raise ValueError(f"unknown zero-import target {key}")
        for val in zr.get("routes", {}).values():
            if isinstance(val, str):
                if val not in nodes:
                    raise ValueError(f"unknown zero-import route node {val}")
            elif isinstance(val, dict):
                if val.get("node") not in nodes:
                    raise ValueError(f"unknown zero-import route node {val.get('node')}")
                for sub in val.get("subroutes", []):
                    if sub not in nodes:
                        raise ValueError(f"unknown zero-import subroute {sub}")
    if "superseded_edition" in dag:
        old = dag["superseded_edition"]
        if old["path"] != dag["supersedes"]:
            raise ValueError("superseded edition path differs from supersedes")
        earlier = {node["id"]: node for node in old["nodes"]}
        if len(earlier) != len(old["nodes"]) or earlier.keys() - nodes.keys():
            raise ValueError("superseded edition node missing from the current DAG")
        expected = []
        for node in old["nodes"]:
            name = node["id"]
            change = {"id": name}
            for field in ("status", "depends_on"):
                if node[field] != nodes[name][field]:
                    change[f"earlier_{field}"] = node[field]
                    change[f"current_{field}"] = nodes[name][field]
            if len(change) > 1:
                expected.append(change)
        if old["changes"] != expected:
            raise ValueError("superseded edition change list differs from the recomputed status and dependency changes")
        earlier_file = json.loads(read(old["path"]), object_pairs_hook=unique_object)
        for key in (
            "schema_version",
            "authority_effect",
            "program",
            "baseline_git_head",
            "merged_prs",
            "related_dags",
            "target_question",
            "nodes",
        ):
            if old.get(key) != earlier_file[key]:
                raise ValueError(f"superseded edition {key} differs from {old['path']}")


def repo_href(path):
    return Path(os.path.relpath(ROOT / path, DAG_DIR)).as_posix()


def evidence_link(path):
    return f"[{Path(path).name}]({repo_href(path)})"


def earlier_dependency_sentence(node):
    mode = node.get("dependency_mode", "all")
    if mode in {"any", "any_one_route_suffices"}:
        label = "Any one complete route"
    elif mode == "all":
        label = "All listed terms"
    else:
        label = mode
    links = ", ".join(f"[{name}](#{name.lower()})" for name in node["depends_on"])
    return f"**Dependencies** {label}. {links}"


def append_superseded_edition(lines, old):
    prs = ", ".join(str(number) for number in old["merged_prs"])
    related = " · ".join(evidence_link(path) for path in old["related_dags"])
    lines.extend([
        "## Superseded edition", "",
        f"[{Path(old['path']).name}]({repo_href(old['path'])}) (schema {old['schema_version']}, "
        f"baseline `{old['baseline_git_head'][:10]}`) asked: {old['target_question']}", "",
        f"AuthorityEffect is {old['authority_effect']}. "
        f"The program is `{old['program']}`. "
        f"Merged pull requests: {prs}.", "",
        f"**Related records** {related}.", "",
        old["disposition"], "",
        "The schema 1.0.0 node text follows. Current entries above govern. "
        "Evidence paths are the earlier strings and include retired prefixes.", "",
        "| Node | Earlier status | Current status | Earlier dependencies | Current dependencies |",
        "| --- | --- | --- | --- | --- |",
    ])
    for change in old["changes"]:
        name = change["id"]
        cells = [
            f"`{change['earlier_status']}`" if "earlier_status" in change else "same",
            f"`{change['current_status']}`" if "current_status" in change else "same",
            ", ".join(change["earlier_depends_on"]) or "none" if "earlier_depends_on" in change else "same",
            ", ".join(change["current_depends_on"]) or "none" if "current_depends_on" in change else "same",
        ]
        lines.append(f"| [{name}](#{name.lower()}) | " + " | ".join(cells) + " |")
    lines.append("")
    for node in old["nodes"]:
        lines.extend([
            f"### Earlier {node['id']}", "",
            node["title"], "",
            f"**Status** `{node['status']}`. **Kind** `{node['kind']}`.", "",
            "**Holds On (Terms)** " + " · ".join(node["holds_on"]), "",
        ])
        if node.get("claim_ids"):
            lines.extend(["**Paper claims** " + ", ".join(f"`{claim}`" for claim in node["claim_ids"]) + ".", ""])
        if node.get("upstream_refs"):
            refs = ", ".join(f"`{name}`" for name in node["upstream_refs"])
            lines.extend([f"**Upstream** {refs}.", ""])
        if node["depends_on"]:
            lines.extend([earlier_dependency_sentence(node), ""])
        if node.get("evidence_paths"):
            evidence = " · ".join(f"`{path}`" for path in node["evidence_paths"])
            lines.extend([f"**Evidence** {evidence}", ""])


def render(dag):
    route = dag["preferred_compression_route"]
    landing = route["blocking_obligation"]
    local_inputs = ", ".join(f"[{name}](#{name.lower()})" for name in route["local_inputs"])
    local_conclusion = " → ".join(f"[{name}](#{name.lower()})" for name in route["conclusion"])
    lines = [
        f"# {dag['target_question']}", "",
        f"The [global witness](#{dag['target_node'].lower()}) is the sole active target. "
        "[The indexed witness](#q6-witness) establishes an explicit gap on imported symmetry and single-ray terms. "
        "The quantitative landing and direct polynomial routes remain open for an independent proof. "
        f"[What remains]({repo_href('atlas/papers/006_quantum_mechanics_and_gravity/006_mub/notes/what_remains.md')}) · "
        "[Dependency record](derivations_dag.json)", "",
        "Rebuild this edition with `python3 -B atlas/papers/006_quantum_mechanics_and_gravity/006_mub/provenance/inventory/render_derivations_dag.py`. "
        "Add `--check` to compare it to the JSON and check the linked source declarations.", "",
    ]
    for node in dag["nodes"]:
        lines.extend([
            f"## {node['id']}", "", node["title"], "",
            f"**Status** `{node['status']}`.", "",
            "**Holds On (Terms)** " + " · ".join(node["holds_on"]), "",
        ])
        if node.get("claim_ids"):
            lines.extend(["**Paper claims** " + ", ".join(f"`{p}`" for p in node["claim_ids"]) + ".", ""])
        if node["depends_on"]:
            mode = "Any one complete route" if node.get("dependency_mode") == "any" else "All listed terms"
            links = ", ".join(f"[{name}](#{name.lower()})" for name in node["depends_on"])
            lines.extend([f"**Dependencies** {mode}. {links}", ""])
        for field in ("verification", "boundary", "next_check", "remaining"):
            if node.get(field):
                lines.extend([node[field], ""])
        for source in node.get("source_interfaces", []):
            names = ", ".join(f"`{name}`" for name in source["names"])
            lines.extend([f"{source['role']} {names}. {evidence_link(source['path'])}", ""])
        evidence = [evidence_link(p) for p in node["evidence_paths"]]
        evidence.extend(f"[External receipt {i}]({url})" for i, url in enumerate(node.get("external_receipts", []), 1))
        if evidence:
            lines.extend(["**Evidence** " + " · ".join(evidence), ""])
    if "zero_import_routes_to_n6_eq_3" in dag:
        zr = dag["zero_import_routes_to_n6_eq_3"]
        route_items = []
        for label, val in zr.get("routes", {}).items():
            if isinstance(val, str):
                route_items.append(f"`{label}`: [{val}](#{val.lower()})")
            elif isinstance(val, dict):
                rnode = val["node"]
                subs = ", ".join(f"[{s}](#{s.lower()})" for s in val.get("subroutes", []))
                route_items.append(f"`{label}`: [{rnode}](#{rnode.lower()}) ({subs})")
        lines.extend([
            "## Six zero-import routes to N(6) = 3", "",
            f"Target [{zr['target']}](#{zr['target'].lower()}) via [{zr['convergence_gate']}](#{zr['convergence_gate'].lower()}). "
            + zr.get("firewall_rule", ""), "",
            " · ".join(route_items), "",
        ])
    if "superseded_edition" in dag:
        append_superseded_edition(lines, dag["superseded_edition"])
    lines.extend([
        "## Supporting Fourier results", "",
        " → ".join(f"[{name}](#{name.lower()})" for name in dag["fourier_witness_route"]), "",
        dag["preferred_compression_reason"], "",
        f"Local inputs are {local_inputs}. The open exact landing is [{landing}](#{landing.lower()}). "
        f"The qualitative route is {local_conclusion}. "
        f"[Fourier theorem and proof]({repo_href('atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/forced-rays/local-replacement/fourier-witness.md')})", "",
    ])
    return "\n".join(lines).rstrip() + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--revision", default="HEAD", help="Git tree for sources omitted from a sparse checkout")
    args = parser.parse_args()
    dag = json.loads(DAG.read_text(), object_pairs_hook=unique_object)
    sources = set(subprocess.check_output(["git", "ls-tree", "-r", "--name-only", args.revision], cwd=ROOT,
                                         text=True).splitlines())

    def read(path):
        source = ROOT / path
        if source.is_file():
            return source.read_text(encoding="utf-8")
        return subprocess.check_output(["git", "cat-file", "blob", f"{args.revision}:{path}"], cwd=ROOT, text=True)

    verify(dag, source_files=sources, read=read)
    content = render(dag)
    if args.check:
        if PAPER.read_text(encoding="utf-8") != content:
            raise ValueError("derivations_dag.md differs from the verified JSON reading edition")
    else:
        PAPER.write_text(content, encoding="utf-8")
    print(f"Verified {len(dag['nodes'])} DAG nodes")


if __name__ == "__main__":
    main()
