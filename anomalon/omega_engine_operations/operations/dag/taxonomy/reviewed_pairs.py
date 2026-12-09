"""Edition-bound, manually reviewed Lean/Rust correspondences and their source references."""

import json
import posixpath
import re
import sys
import tomllib
from pathlib import Path

# The governance audit exposes its shared lexer from its own package root.
sys.path.insert(0, str(Path(__file__).resolve().parents[5] / "governance/e2e_yaml_audit"))
from audit_lib.repo_discovery import (
    strip_lean_comments_and_strings,
    strip_rust_comments_and_strings,
)
sys.path.pop(0)
from anomalon.omega_engine_operations.operations.dag.taxonomy.source_coverage import source_digest, source_path

PAIRS = "anomalon/omega_engine_operations/operations/dag/taxonomy/reviewed_language_pairs.json"
LANGUAGES = {"lean": ("fm/lean/", ".lean"), "rust": ("code/rust/", ".rs")}
IDENT = r"[A-Za-z_]\w*"
LEAN_NAME = rf"{IDENT}'*(?:\.{IDENT}'*)*"
HEADING = re.compile(r"^ {0,3}(#{1,6})[ \t]+(\S+)")
# Forward relations with these meanings occur under the matching dag_to_ledger groups.
# Other forward relations describe context even when a reference carries several relations.
MASTER_RELATIONS = {
    "primary": {"same_id", "registered_claim"},
    "claim_specific": {
        "atlas_follow_up", "batch_correspondence", "declaration_in_statement", "migration_checkpoint",
        "named_adapter", "named_reconstruction", "paper_declaration", "result_extends_to_claim",
        "scoped_recovery", "source_intake",
    },
}


def _rows(tree):
    return json.loads(tree.read(PAIRS)) if PAIRS in tree.paths else []


def source_pairs(tree, path):
    """Reverse references compare the selected source bytes; full claim checks use reviewed_pair."""
    refs = []
    for row in _rows(tree):
        for language in LANGUAGES:
            source = row[language]
            if source["path"] != path:
                continue
            expected = source["sha256"]
            observed, status = None, "missing"
            if path in tree.paths:
                observed = tree.sha256(path)
                status = "matches" if observed == expected else "digest_mismatch"
            refs.append({"pair_id": row["pair_id"], "claim_id": row["claim_id"], "paper": row["paper"],
                         "language": language, "recorded_sha256": expected, "observed_sha256": observed,
                         "source_status": status})
    return refs


def _ledger_section(text, claim, edition_span=None):
    # Paper claims are Markdown headings. Ignore comments and fenced examples, preserving line numbers.
    text = re.sub(r"<!--.*?(?:-->|\Z)", lambda m: "\n" * m[0].count("\n"), text, flags=re.S)
    lines = text.splitlines()
    headings = []
    fence = ""
    for i, line in enumerate(lines):
        stripped = line.lstrip(" ")
        if len(line) - len(stripped) <= 3:
            if fence and re.fullmatch(re.escape(fence[0]) + "{%d,}" % len(fence) + r"[ \t]*", stripped):
                fence = ""
                lines[i] = ""
                continue
            if not fence and (start := re.match(r"^(\x60{3,}|~{3,})", stripped)):
                fence = start[1]
        if fence:
            lines[i] = ""
        elif match := HEADING.match(line):
            headings.append((i, len(match[1]), match[2]))

    entries = [h for h in headings if h[2] == claim]
    if edition_span is not None:
        span = re.fullmatch(r"(\d+)(?:-(\d+))?", str(edition_span))
        if not span:
            raise ValueError(f"Invalid master ledger span for {claim}")
        lo, hi = int(span[1]), int(span[2] or span[1])
        canonical = [h for h in entries if lo <= h[0] + 1 <= hi]
        # The master ledger also contains an imported record appendix with deeper headings.
        if len(canonical) == 1:
            entries = [h for h in entries if h[1] == canonical[0][1]]
        else:
            raise ValueError(f"Expected one claim heading in the master ledger span for {claim}")
    if len(entries) != 1:
        raise ValueError(f"Expected one ledger section for {claim}, found {len(entries)}")
    start, level, _ = entries[0]
    end = next((i for i, depth, _ in headings if i > start and depth <= level), len(lines))
    return "\n".join(lines[start + 1:end])


def _lean_names(text):
    """Recognize public top-level declarations inside explicit Lean namespaces and sections."""
    scopes = []
    names = {}
    for n, line in enumerate(strip_lean_comments_and_strings(text).splitlines(), 1):
        if match := re.fullmatch(rf"namespace[ \t]+({LEAN_NAME})\s*", line):
            scopes.append(match[1])
        elif re.fullmatch(rf"section(?:[ \t]+{LEAN_NAME})?\s*", line):
            scopes.append("")
        elif re.fullmatch(rf"end(?:[ \t]+{LEAN_NAME})?\s*", line) and scopes:
            scopes.pop()
        elif match := re.match(rf"(?:(?:noncomputable|protected)[ \t]+)*(?:theorem|lemma|def)[ \t]+({LEAN_NAME})(?![\w'.])", line):
            name = match[1]
            names[n] = name[7:] if name.startswith("_root_.") else ".".join(s for s in (*scopes, name) if s)
    return names


def _rust_items(text):
    """Top-level items only. Attributes are retained so conditional or redirected modules fail closed."""
    depth = 0
    attrs = []
    for n, line in enumerate(strip_rust_comments_and_strings(text).splitlines(), 1):
        line = line.strip()
        if not depth and line:
            if re.match(r"#!\[\s*(?:cfg(?:_attr)?\b|$)", line):
                raise ValueError("Conditional Rust crate or module needs explicit resolution")
            if line.startswith("#["):
                attrs.append(line)
            else:
                yield n, line, attrs
                attrs = []
        depth += sum(line.count(c) for c in "([{") - sum(line.count(c) for c in ")]}")


def _rust_names(tree, source, evidence):
    # Review supports the simple public modules and free functions used by the paired crates.
    # Resolve the actual Cargo library root; its source sometimes sits outside the package directory.
    manifests = [p for p in evidence if posixpath.basename(p) == "Cargo.toml"]
    if len(manifests) != 1:
        raise ValueError("Reviewed Rust functions need one Cargo manifest in their evidence")
    manifest = manifests[0]
    doc = tomllib.loads(tree.read(manifest).decode())
    lib = doc.get("lib", {})
    crate = lib.get("name") or doc["package"]["name"].replace("-", "_")
    root = posixpath.normpath(posixpath.join(posixpath.dirname(manifest), lib.get("path", "src/lib.rs")))
    qualifiers = {s["name"].rsplit("::", 1)[0] for s in source["symbols"]}
    if len(qualifiers) != 1:
        raise ValueError("Reviewed Rust functions must share the source module")
    qualifier = qualifiers.pop()
    crate_name, *modules = qualifier.split("::")
    if crate_name != crate or root not in tree.paths:
        raise ValueError(f"Rust crate does not resolve from {manifest}: {qualifier}")
    current = root
    directory = posixpath.dirname(root)
    for mod in modules:
        if not re.fullmatch(IDENT, mod):
            raise ValueError(f"Invalid Rust module name {mod}")
        matches = [attrs for _, line, attrs in _rust_items(tree.read(current).decode())
                   if re.fullmatch(rf"pub\s+mod\s+{mod}\s*;\s*", line)]
        prefix = posixpath.join(directory, mod)
        choices = [p for p in (prefix + ".rs", prefix + "/mod.rs") if p in tree.paths]
        if matches != [[]] or len(choices) != 1:
            raise ValueError(f"Expected one unconditional public Rust module {mod} in {current}")
        current = choices[0]
        directory = prefix
    if current != source["path"]:
        raise ValueError(f"Rust module {qualifier} resolves to {current}, not {source['path']}")
    names = {}
    for n, line, attrs in _rust_items(tree.read(current).decode()):
        match = re.match(rf"pub\s+(?:(?:const|async|unsafe)\s+)*fn\s+({IDENT})\b", line)
        if match and not attrs:
            names[n] = qualifier + "::" + match[1]
    return names


def _check_sources(tree, bindings, row):
    for language, (prefix, suffix) in LANGUAGES.items():
        source = row[language]
        path, symbols = source["path"], source["symbols"]
        if not (path.startswith(prefix) and path.endswith(suffix) and path in tree.paths):
            raise ValueError(f"Missing or misplaced reviewed {language} file {path}")
        if tree.sha256(path) != source["sha256"]:
            raise ValueError(f"Reviewed {language} source digest mismatch: {path}")
        if not isinstance(symbols, list) or not symbols or any(
            not isinstance(s, dict) or not isinstance(s.get("name"), str) or
            type(s.get("line")) is not int or s["line"] < 1 for s in symbols
        ):
            raise ValueError(f"Invalid {language} declaration coordinates for {path}")
        if len({s["name"] for s in symbols}) != len(symbols):
            raise ValueError(f"Duplicate {language} declaration in {path}")
        names = _lean_names(tree.read(path).decode()) if language == "lean" else _rust_names(tree, source, row["evidence"])
        for symbol in symbols:
            if names.get(symbol["line"]) != symbol["name"]:
                raise ValueError(f"Expected {symbol['name']} declaration at {path}:{symbol['line']}")
        source["governance"] = bindings.lookup(path)


def _registered_sources(node, bindings, row):
    for language, role in (("lean", "primary_lean_proof"), ("rust", "rust_implementation")):
        src = row[language]
        for artifact in node["artifacts"]:
            path = source_path(artifact)
            if artifact.get("role") != role or not path or bindings.current_path(path) != src["path"]:
                continue
            if path != src["path"] and not bindings.matches_edition(path, src["path"]):
                continue
            if source_digest(artifact) != src["sha256"]:
                continue
            if language == "lean":
                listed = artifact.get("theorems")
                if not isinstance(listed, list) or any(
                       s["name"] not in listed and s["name"].rsplit(".", 1)[-1] not in listed
                       for s in src["symbols"]):
                    continue
            break
        else:
            raise ValueError(f"{node['id']} lacks the pinned {role} for {src['path']}")


def _relation_types(ref, claim):
    labels = {r.get("relation") for r in ref.get("relations", [ref])}
    if ref.get("dag_id") != claim:
        labels.discard("same_id")
    return labels


def _master_selection(atlas, claim, ids):
    forward = atlas.claims[claim].get("dag", [])
    has_link = any(_relation_types(ref, claim) & labels for ref in forward for labels in MASTER_RELATIONS.values())
    linked = set()
    for dag_id, links in atlas.by_node.items():
        for link in links:
            if link["claim_id"] != claim or link["scope"] not in MASTER_RELATIONS:
                continue
            has_link = True
            if any(ref.get("dag_id") == dag_id and _relation_types(ref, claim) & MASTER_RELATIONS[link["scope"]]
                   for ref in link["relations"]):
                linked.add(dag_id)
    if (has_link and not ids) or set(ids) - linked:
        raise ValueError(f"Native selection lacks a primary or claim-specific master relation for {claim}")


def reviewed_pair(tree, atlas, bindings, selector, load_node):
    """Resolve one reviewed row on its ledger, source, declaration and native artifact terms."""
    rows = [r for r in _rows(tree) if selector in (r["pair_id"], r["claim_id"])]
    if len(rows) != 1:
        raise ValueError(f"Expected one reviewed pair for {selector}, found {len(rows)}")
    row = rows[0]
    paper, claim, ids = row["paper"], row["claim_id"], row["dag_ids"]
    if not isinstance(ids, list) or any(not isinstance(i, str) or not i for i in ids) or len(ids) != len(set(ids)):
        raise ValueError(f"Invalid native ID selection for {claim}")
    if not row["terms"].strip() or not row["control"].strip() or not row["evidence"]:
        raise ValueError(f"Reviewed pair {selector} lacks terms, control or evidence")
    for path in (paper, *row["evidence"]):
        if path not in tree.paths:
            raise ValueError(f"Missing reviewed evidence {path}")
    master = paper == atlas.edition["ledger"]
    if master and claim not in atlas.claims:
        raise ValueError(f"Unknown master Atlas claim {claim}")
    span = atlas.claims[claim].get("ledger_lines") if master else None
    section = _ledger_section(tree.read(paper).decode(), claim, span)
    if master:
        _master_selection(atlas, claim, ids)
    else:
        for dag_id in ids:
            if not re.search(rf"(?<![\w-]){re.escape(dag_id)}(?![\w-])", section):
                raise ValueError(f"Ledger section {claim} does not reference native node {dag_id}")
    _check_sources(tree, bindings, row)
    nodes = [load_node(tree, dag_id) for dag_id in ids]
    for dag_id, node in zip(ids, nodes):
        if node["id"] != dag_id:
            raise ValueError(f"Expected native node {dag_id}, received {node['id']}")
        _registered_sources(node, bindings, row)
    return row, nodes
