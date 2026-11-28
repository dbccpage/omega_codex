"""Reconcile the two OpenAI catalogs by family, then check the selected DAG comparisons."""
import argparse
from collections import defaultdict
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path
import re
from urllib.parse import unquote

from check_lean_package import ROOT, require

NOTE = "derivations/openai_overview.md"
RECORD = "derivations/openai_overview.json"
TABLE = "derivations/openai_overview.tsv"
KEY = "openai_catalog_overview"
RELEASE = "3344da59991ed94f9ba711217b29c1d760badfa6"
GITHUB = "https://github.com/openai/math/blob/main/"
FIELDS = ("family", "subject", "overview_line", "title_tex", "manuscripts", "scope_document",
          "earlier_index_row", "prior_comparison_nodes", "selected_comparison_nodes")


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def text_blob(path):
    return git_blob(path.read_bytes().replace(b"\r\n", b"\n"))


def overview_families(path):
    families = {}
    subject = None
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith(r"\cataloguesection{"):
            subject = re.fullmatch(r"\\cataloguesection\{([^{}]+)\}\{\d+\}", line)[1]
        if line.startswith(r"\resultentry{"):
            match = re.fullmatch(r"\\resultentry\{(\d{3})\}\{(.+?)\}\{(.+?)\}\{(\\href.+)\}", line)
            require(match and subject, f"unparsed family at line {number}")
            family, title, _, links = match.groups()
            urls = re.findall(r"\\href\{([^{}]+)\}", links)
            require(urls and len(urls) == links.count(r"\href") and family not in families, family)
            paths = []
            for url in urls:
                require(url.startswith(GITHUB + "preprints/") and url.endswith(".pdf"), url)
                path = unquote(url[len(GITHUB):])
                require(".." not in Path(path).parts, path)
                paths.append(path)
            families[family] = (subject, number, title, paths)
    return families


def contents_families(path):
    families = {}
    family = None
    for line in path.read_text(encoding="utf-8").splitlines():
        match = re.match(r'(?:<a name="family-(\d{3})"></a>)?\*\*(\d{3})\.', line)
        if match:
            anchor, family = match.groups()
            require((not anchor or anchor == family) and family not in families, line)
            families[family] = []
        if line.startswith("&emsp;"):
            link = re.search(r"\]\((preprints/.+?\.pdf)\)(?:\s+— .+)?\s*$", line)
            require(link and family, line)
            families[family].append(unquote(link[1]))
    return families


def audit(root, graph, sources, record, check_pdf_blobs=False):
    manifest = json.loads((root / graph["openai_math_documents"]).read_bytes())
    checkout = Path(manifest["source_directory"]).resolve().parents[1]
    require(record["revision"] == manifest["revision"] == RELEASE and
            record["authority_effect"] == graph["authority_effect"] == "None", "release and authority")
    require(set(record["catalog_git_blobs"]) == {"overview.tex", "CONTENTS.md"}, "catalog sources")
    for name, digest in record["catalog_git_blobs"].items():
        require(text_blob(checkout / name) == digest, name)
    families = overview_families(checkout / "overview.tex")
    contents = contents_families(checkout / "CONTENTS.md")
    require({f: sorted(v[3]) for f, v in families.items()} ==
            {f: sorted(paths) for f, paths in contents.items()}, "family manuscript membership")
    paths = sorted(path for family in contents.values() for path in family)
    require(len(paths) == len(set(paths)) == 730 and len(families) == 375, "unique papers and families")
    if check_pdf_blobs:
        digest = hashlib.sha256()
        for path in paths:
            digest.update(f"{path}\t{git_blob((checkout / path).read_bytes())}\n".encode())
        require(digest.hexdigest() == record["listed_pdf_paths_and_git_blobs_sha256"], "PDF tree digest")

    scope = {Path(row["upstream_path"]).stem: row for row in sources if "openai_math_248" in row["scopes"]}
    old_index = json.loads((root / "derivations/paper_routing.json").read_bytes())["rows"]
    numbered = [row for row in old_index if "family" in row]
    earlier = {row["family"]: row for row in numbered}
    require(len(earlier) == len(numbered) and (scope.keys() | earlier.keys()) <= families.keys(),
            "previous catalog family identity")
    coverage = {"families": len(families), "manuscripts": len(paths),
                "with_scope_document": len(scope), "in_numbered_index": len(earlier),
                "in_both": len(scope.keys() & earlier.keys()),
                "in_neither": len(families.keys() - scope.keys() - earlier.keys())}
    require(coverage == record["coverage"], "coverage counts")
    selected = record["selected"]
    routes = defaultdict(list)
    nodes = {node["id"] for node in graph["nodes"]}
    note = (root / NOTE).read_text(encoding="utf-8")
    for family, item in sorted(selected.items()):
        require(item["role"] == "external_comparison" and item["credit"] == "OpenAI"
                and item["nodes"] and set(item["nodes"]) <= nodes and item["open_check"], family)
        require(item["overview_line"] == families[family][1] and item["pdf"] in contents[family], family)
        paper = Path(item["pdf"]).parent
        require(Path(item["citation_file"]) == paper / "README.md" and
                Path(item["statement"]).is_relative_to(paper / "build"), family)
        for field, blob in (("citation_file", "citation_blob"), ("statement", "statement_blob")):
            require(text_blob(checkout / item[field]) == item[blob], item[field])
        citation = (checkout / item["citation_file"]).read_text(encoding="utf-8")
        require(re.search(r"@(?:misc|article|unpublished)\{" + re.escape(item["citation_key"]) + ",", citation)
                and re.search(r"author\s*=\s*\{\{OpenAI\}\}", citation, re.I), family)
        first, last = item["lines"]
        require(1 <= first <= last <= len((checkout / item["statement"]).read_bytes().splitlines()), family)
        source = f"https://github.com/openai/math/blob/{RELEASE}/{item['statement']}#L{first}-L{last}"
        require(source in note and f'<a id="family-{family}"></a>' in note, family)
        for node in item["nodes"]:
            routes[node].append(family)
    for node in graph["nodes"]:
        group = node.get("supplemental_evidence", {}).get(KEY)
        ids = routes.get(node["id"], [])
        if ids:
            require(group == {"role": "external_comparison", "authority_effect": "None", "families": ids,
                              "review_note": NOTE, "receipt": RECORD}, node["id"])
            card = (root / node["artifacts"]["derivation_card"]).read_text(encoding="utf-8")
            require(all(f"(openai_overview.md#family-{f})" in card for f in ids), node["id"])
        else:
            require(group is None, node["id"])
    lines = ["\t".join(FIELDS)]
    for family, (subject, number, title, pdfs) in families.items():
        doc, index = scope.get(family, {}), earlier.get(family, {})
        prior = set(doc.get("computation_nodes", [])) | set(index.get("comparison_nodes", []))
        fields = (family, subject, str(number), title, str(len(pdfs)), "yes" if doc else "no",
                  str(index.get("line", "")), ",".join(sorted(prior)), ",".join(selected.get(family, {}).get("nodes", [])))
        require(all("\t" not in field for field in fields), family)
        lines.append("\t".join(field or "-" for field in fields))
    return "\n".join(lines) + "\n"


def validate(root, graph, sources, check_pdf_blobs=False):
    require(graph[KEY] == RECORD, KEY)
    record = json.loads((root / RECORD).read_bytes())
    table = audit(root, graph, sources, record, check_pdf_blobs)
    require(table == (root / TABLE).read_text(encoding="utf-8"), "375-family table")
    # Enumerate the actual inputs in the two sampling protocols.
    for shared, expected in ((True, Fraction(5, 8)), (False, Fraction(17, 32))):
        probability = Fraction()
        for signs in product((-1, 1), repeat=3 if shared else 4):
            a, b, c, d = (signs[0], signs[1], signs[1], signs[2]) if shared else signs
            if a * d == b * c:
                probability += Fraction(3 ** signs.count(1), 4 ** len(signs))
        require(probability == expected, "sign matrix control")
    return record["coverage"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-pdf-blobs", action="store_true",
                        help="also compare every linked PDF with the pinned upstream tree")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    sources = [json.loads(line) for line in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    print(json.dumps(validate(ROOT, graph, sources, args.check_pdf_blobs)))
