"""Check the linked manuscript, its source index, and the ledger against the repository."""

import argparse
import csv
import hashlib
import json
import re
import sys
from collections import Counter
from functools import cache
from pathlib import Path
from urllib.parse import unquote


BOOK = Path(__file__).resolve().parent
ROOT = BOOK.parents[1]
PAPER = BOOK / "paper.md"
LEDGER = BOOK / "paper_claim_ledger.md"
CHAPTERS = {"witness", "refinement", "threads", "owe-10", "pontryagin", "answer-gap", "applications"}
# These are the witnesses used by the arguments, including their negative controls.
# A different theorem from the same receipt can have identical Lean dependencies.
CLAIM_WITNESSES = {
    "P12": ("DER-16110", ("eventuallyInArc_iff_integer",)),
    "P19": ("DER-177", ("third_thread_not_integer", "prefix_agrees_with_natural")),
    "P25": ("DER-174", ("Character.eq_pair", "points_separated")),
    "P26": ("DER-175", ("nontrivial_sum_zero", "group_ring_cancellation_fails")),
    "P27": ("DER-176", ("dyadic_normalized_stabilization", "no_integer_fourth_root")),
    "P28": ("DER-16216", ("exact_tower",)),
    "P29": ("DER-14703", ("not_twoAdicContinuous_mod3Generator",)),
    "P30": ("DER-16203", ("axis_energy_quadrature",)),
    "P31": ("DER-178", ("symmetry_fixes_zero2", "symmetry_preserves_coboundaries",
                       "noncommuting_map_breaks_cocycle")),
    "P32": ("DER-179", ("mul_encloses_nonneg", "round_down_le")),
    "P33": ("DER-180", ("carrier_encloses", "refinement_encloses")),
    "P34": ("DER-181", ("neville_two_node_exact", "neville_wrong_power")),
    "P36": ("DER-9700", ("harmonic_separates_uniformities",)),
}
TIERS = {
    "### Primary Lean modules": "lean-primary",
    "### Lean context candidates": "lean-context",
    "## Core folder (12)": "core",
    "## Related title or path (36)": "related",
    "## Three or more mentions (52)": "mentions-3+",
    "## One or two mentions (804)": "mentions-1-2",
}
LINK = re.compile(r"(?<!!)\[[^]\n]*\]\(([^)\s]+)\)")
CLAIM = re.compile(r'^\| <a id="(p\d+)"></a>\[(P\d+)\]\(paper\.md#([a-z0-9-]+)\) \|', re.M)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def local_file(base, relative):
    path = (base / relative).resolve()
    require(path.is_relative_to(base) and path.is_file(), f"Missing or nonlocal source: {relative}")
    return path


def read_inventory():
    inventory = {}
    tier = None
    # The dated document records Windows links. Use only the path following its source checkout.
    pattern = re.compile(r"^- \[.+?\]\([^)]*/omega_codex/([^)]*)\)")
    for line in (BOOK / "derivation_review_inventory.md").read_text(encoding="utf-8").splitlines():
        if line.startswith("#"):
            tier = TIERS.get(line)
        match = pattern.match(line)
        if match:
            path = match[1]
            short = re.search(r"SHA-256 \x60?([0-9a-f]{12})", line)
            require(tier and path not in inventory, f"Unclassified or duplicate inventory entry: {path}")
            inventory[path] = (tier, short[1] if short else "")
    return inventory


def check_index(snapshot):
    with (ROOT / "dag/derivation_layout.tsv").open(encoding="utf-8", newline="") as source:
        moves = {r["previous_path"]: r["current_path"] for r in csv.DictReader(source, delimiter="\t")}
    inventory = {}
    for original, (tier, prefix) in read_inventory().items():
        path = moves.get(original, original)
        require(path not in inventory, f"Discovery sources share an edition path: {path}")
        inventory[path] = (original, tier, prefix)
    seen = set()
    counts = Counter()
    with (BOOK / "source_review.tsv").open(encoding="utf-8", newline="") as source:
        for row in csv.DictReader(source, delimiter="\t"):
            rel, tier = row["path"], row["tier"]
            require(rel not in seen, f"Duplicate source: {rel}")
            seen.add(rel)
            historical = inventory.get(rel)
            if historical:
                original, expected_tier, prefix = historical
                require(tier == expected_tier and row["snapshot_sha256"].startswith(prefix),
                        f"Inventory revision or tier mismatch: {rel}")
            else:
                require(tier == "edition-source", f"Unregistered inventory path: {rel}")
            require(re.fullmatch("[0-9a-f]{64}", row["snapshot_sha256"]), f"Invalid snapshot digest: {rel}")
            raw = local_file(ROOT, rel).read_bytes()
            require(sha(raw.replace(b"\r\n", b"\n")) == row["edition_lf_sha256"], f"Edition source changed: {rel}")
            if snapshot and historical:
                require(sha(local_file(snapshot, original).read_bytes()) == row["snapshot_sha256"],
                        f"Discovery bytes changed: {original}")
            status = row["status"]
            require(status in {"reviewed", "pending"} and row["review_note"].strip(), f"Missing review: {rel}")
            require((row["chapter"] in CHAPTERS) if status == "reviewed" else row["chapter"] == "-",
                    f"Review destination disagrees with status: {rel}")
            counts[status] += 1
    require(inventory.keys() <= seen, f"Missing source rows: {sorted(inventory.keys() - seen)}")
    return counts


def markdown_prose(text):
    """Keep prose and blank out fenced examples, respecting the opening marker and length."""
    opening = None
    lines = []
    for line in text.splitlines():
        marker = re.match(r"^ {0,3}(`{3,}|~{3,})(.*)$", line)
        if opening is not None:
            if marker and marker[1].startswith(opening) and not marker[2].strip():
                opening = None
            lines.append("")
        elif marker and (marker[1][0] == "~" or "`" not in marker[2]):
            opening = marker[1]
            lines.append("")
        else:
            lines.append(line)
    return "\n".join(lines)


@cache
def anchors(path):
    text = markdown_prose(path.read_text(encoding="utf-8"))
    tags = re.findall(r'<a (?:id|name)="([^"]+)"', text)
    require(len(set(tags)) == len(tags), f"Duplicate explicit anchor in {path.name}")
    result = set(tags)
    slugs = Counter()
    for heading in re.findall(r"^#{1,6}\s+(.+)$", text, re.M):
        slug = re.sub(r"[^\w -]", "", heading.lower()).replace(" ", "-")
        n = slugs[slug]
        result.add(f"{slug}-{n}" if n else slug)
        slugs[slug] += 1
    return result


def check_link(source, href):
    if href.startswith(("https://", "http://", "mailto:")):
        return False
    path, _, fragment = unquote(href).partition("#")
    target = (source.parent / path).resolve() if path else source
    require(target.is_relative_to(ROOT) and target.exists(), f"Broken link in {source.name}: {href}")
    if fragment:
        line = re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)
        if line:
            first, last = int(line[1]), int(line[2] or line[1])
            require(1 <= first <= last <= len(target.read_bytes().splitlines()), f"Line reference: {href}")
        else:
            require(fragment in anchors(target), f"Missing anchor in {source.name}: {href}")
    return True


def check_navigation():
    ids = {}
    destinations = anchors(PAPER)
    for anchor, label, chapter in CLAIM.findall(markdown_prose(LEDGER.read_text(encoding="utf-8"))):
        require(label.lower() == anchor and label not in ids and chapter in destinations, f"Claim row: {label}")
        ids[label] = chapter
    require({f"P{i:02}" for i in range(1, 25)} <= ids.keys(), "An original claim ID is missing")
    require(CHAPTERS <= destinations, "Missing permanent manuscript anchor")
    total = 0
    for path in (PAPER, LEDGER, BOOK / "README.md", BOOK / "paper_change_log.md"):
        text = markdown_prose(path.read_text(encoding="utf-8"))
        for href in LINK.findall(text):
            total += check_link(path, href)
    paper_text = markdown_prose(PAPER.read_text(encoding="utf-8"))
    for href in LINK.findall(paper_text):
        match = re.fullmatch(r"paper_claim_ledger\.md#(p\d+)", href)
        if match:
            require(match[1].upper() in ids, f"Missing ledger claim: {href}")
    entries = (
        ROOT / "README.md", ROOT / "experiments/README.md",
        ROOT / "dag/derivations/01_pregenesis/foundation_notes/research_map.md",
        ROOT / "dag/derivations/08_finite_to_continuum/ftc_finite_to_continuum.md",
        ROOT / "dag/derivations/08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md",
    )
    for entry in entries:
        prose = markdown_prose(entry.read_text(encoding="utf-8"))
        hrefs = [h for h in LINK.findall(prose) if "finite_to_continuum/paper" in h]
        require(any(h.partition("#")[0].endswith("/paper.md") for h in hrefs), f"Missing book entry: {entry}")
        for href in hrefs:
            check_link(entry, href)
            total += 1
    return ids, total


def check_graph(ledger, graph, claims):
    nodes = {n["id"]: n for n in graph["nodes"]}
    edges = {(e["from"], e["kind"], e["to"]) for e in graph["edges"]}
    recorded_nodes, recorded_edges, declarations = set(), set(), set()
    receipts = {}
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    for line in markdown_prose(ledger).splitlines():
        cells = [c.strip() for c in line.strip("|").split("|")]
        if not line.startswith("|") or len(cells) < 3:
            continue
        first, second, third = cells[:3]
        if re.fullmatch(r"(?:DER|OWE)-\d+", first):
            require(first in nodes, f"Unknown DAG node: {first}")
            if len(cells) == 4:
                node = nodes[first]
                require(first not in recorded_nodes and [second, third, cells[3]] ==
                        [node["bucket"], node["status_detail"], ", ".join(node["holds_on"])],
                        f"Graph status or terms differ: {first}")
                recorded_nodes.add(first)
            else:
                edge = (first, second, third)
                require(len(cells) == 3 and edge in edges and edge not in recorded_edges, f"Graph edge: {edge}")
                recorded_edges.add(edge)
        elif re.fullmatch(r"P\d+", first) and len(cells) == 5:
            require(first in claims and second in nodes, f"Declaration claim: {first} {second}")
            artifact = nodes[second]["artifacts"]
            name = third.strip("`")
            rel = artifact["receipt_json"]
            require(name in artifact["lean_theorems"] and cells[4] == f"[Receipt](../../{rel})",
                    f"Declaration or receipt differs: {second} {name}")
            if rel not in receipts:
                receipt = json.loads(local_file(ROOT, rel).read_text(encoding="utf-8"))
                require(receipt["verified"] is True and receipt["toolchain"] == toolchain,
                        f"Receipt status or toolchain: {rel}")
                sources = [(receipt["source"], receipt["source_sha256"]),
                           *receipt["direct_imports"].items(), *receipt["import_closure"].items()]
                for path, digest in sources:
                    data = local_file(ROOT, path).read_bytes()
                    require(digest in {sha(data), sha(data.replace(b"\r\n", b"\n"))}, f"Receipt source changed: {path}")
                receipts[rel] = receipt
            receipt = receipts[rel]
            require(receipt["source"] == artifact["lean_file"] and name in receipt["dependencies"],
                    f"Receipt does not bind {second} {name}")
            require(cells[3] == (", ".join(receipt["dependencies"][name]) or "none"), f"Lean dependencies: {name}")
            witness = (first, second, name)
            require(witness not in declarations, f"Duplicate declaration row: {witness}")
            declarations.add(witness)
    require({e for e in edges if e[2] == "OWE-10"} == {e for e in recorded_edges if e[2] == "OWE-10"},
            "Incoming OWE-10 edges differ")
    require(all(a in recorded_nodes and b in recorded_nodes for a, _, b in recorded_edges), "Unlisted edge endpoint")
    carried = ROOT / "dag/derivations/08_finite_to_continuum/integration_2026-11-11/ids.json"
    slices = json.loads(carried.read_text(encoding="utf-8"))
    require(set(slices.values()) <= recorded_nodes, "Missing F or G record")
    obligations = {node for key, node in slices.items() if key.startswith("G")}
    extensions = {edge for edge in edges if edge[1] == "extends_to" and edge[2] in obligations}
    require(extensions <= recorded_edges, f"Missing obligation extensions: {sorted(extensions - recorded_edges)}")
    require({node for _, node, _ in declarations} <= recorded_nodes, "Declaration has no listed DAG status")
    expected = {(claim, node, name) for claim, (node, names) in CLAIM_WITNESSES.items() for name in names}
    require(declarations == expected, f"Claim witnesses differ: {sorted(expected ^ declarations)}")
    return len(recorded_nodes), len(recorded_edges), len(declarations), len(receipts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory-checkout", type=Path, help="also verify original working-tree bytes")
    args = parser.parse_args()
    counts = check_index(args.inventory_checkout.resolve() if args.inventory_checkout else None)
    claims, links = check_navigation()
    graph = json.loads((ROOT / "dag/derivation_dag.json").read_text(encoding="utf-8"))
    nodes, edges, declarations, receipts = check_graph(LEDGER.read_text(encoding="utf-8"), graph, claims)
    print(f"{sum(counts.values())} source rows ({counts['reviewed']} reviewed, {counts['pending']} pending)")
    print(f"{len(claims)} claims, {links} local link references, {nodes} DAG nodes, {edges} typed edges")
    print(f"{declarations} named declaration rows bound to {receipts} existing Lean receipts")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as error:
        sys.exit(f"Monograph check failed: {error}")
