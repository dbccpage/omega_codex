"""Independently check the exported investigation and its source and render receipts.

Run from any directory. The default checks an existing report without writing.
--record replaces validation_report.json after running the same checks.
The validator uses Python's standard library and the local Git object database.
"""
import argparse
import copy
import csv
import hashlib
import json
import math
import re
import struct
import subprocess
import sys
import xml.etree.ElementTree as ET
import zipfile
import zlib
from collections import Counter, defaultdict
from editions import BASE, PUBLISHED, RECORDED_TRANSFER, accepts, edition_path, git_blob, resolve_at
from functools import cache
from html.parser import HTMLParser
from pathlib import Path, PurePosixPath
from urllib.parse import unquote, urlsplit


OUT = Path(__file__).resolve().parents[1]
ROOT = OUT.parents[3]
LOCAL = RECORDED_TRANSFER.as_posix()
DERIVATIONS = {"assumes", "uses-definition", "proved-from", "specializes"}
INCOMPLETE = {"CONJECTURE", "UNRESOLVED", "INACCESSIBLE", "REPORTED"}
FIELDS = ("claim_id", "paper", "source_statement", "formal_statement", "existing_claim_ids",
          "existing_dag_ids", "canonical_package_custody", "new_graph_node_id", "lean_declarations",
          "status", "claimed_source_status", "evidence_kind", "verification_state", "receipt_ids", "gap_ids")


class Invalid(ValueError):
    pass


def require(ok, detail):
    if not ok:
        raise Invalid(detail)


def same(got, expected, where):
    if got != expected:
        raise Invalid(f"{where}: {str(got)[:135]} differs from {str(expected)[:135]}")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def decode_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON key {key}")
        result[key] = value
    return result


def parse(data):
    return json.loads(data, object_pairs_hook=decode_pairs)


def read(path):
    return parse(path.read_bytes())


@cache
def names(folder):
    return {p.name for p in folder.iterdir()}


@cache
def source(rel):
    """Only portable, case-exact paths within this checkout can identify a source."""
    require(isinstance(rel, str) and bool(rel), f"missing source path {rel!r}")
    parts = PurePosixPath(rel)
    require(parts.as_posix() == rel and not parts.is_absolute() and
            not ({"..", "."} & set(parts.parts)) and not re.search(r"[\\:]", rel), f"invalid source path {rel}")
    path = ROOT
    for part in edition_path(parts).parts:
        require(part in names(path), f"missing or wrongly capitalized source {rel}")
        path /= part
    require(path.resolve().is_relative_to(ROOT) and path.is_file(), f"unavailable source {rel}")
    return path


@cache
def lines(rel):
    return source(rel).read_text("utf-8-sig").splitlines()


@cache
def digest(rel):
    return sha(source(rel).read_bytes())


def keyed(rows, key, place):
    result = {}
    for row in rows:
        value = row[key]
        require(value not in result, f"{place}: duplicate {key} {value}")
        result[value] = row
    return result


def unique(seq, place):
    require(len(seq) == len(set(seq)), f"{place}: duplicate reference")
    return set(seq)


def schema(value, spec, path="graph"):
    """Implement exactly the vocabulary used by the supplied JSON Schema. Reject new keywords."""
    known = {"$schema", "$id", "title", "description", "type", "const", "pattern", "items",
             "required", "properties", "enum", "minItems", "minLength", "minimum", "maximum"}
    require(set(spec) <= known, f"{path}: unsupported schema keywords {set(spec) - known}")
    types = {"object": dict, "array": list, "string": str, "integer": int, "boolean": bool}
    if "type" in spec:
        require(type(value) is types[spec["type"]], f"{path}: expected {spec['type']}")
    if "const" in spec:
        same(value, spec["const"], path)
    if "enum" in spec:
        require(value in spec["enum"], f"{path}: unknown enum value {value}")
    if "pattern" in spec:
        require(re.search(spec["pattern"], value), f"{path}: invalid identifier {value}")
    for key in ("minLength", "minItems"):
        if key in spec:
            require(len(value) >= spec[key], f"{path}: below {key}")
    if "minimum" in spec or "maximum" in spec:
        require(spec.get("minimum", -math.inf) <= value <= spec.get("maximum", math.inf), f"{path}: outside range")
    if "items" in spec:
        for i, item in enumerate(value):
            schema(item, spec["items"], f"{path}[{i}]")
    for key in spec.get("required", ()):
        require(key in value, f"{path}: missing {key}")
    for key, constraint in spec.get("properties", {}).items():
        if key in value:
            schema(value[key], constraint, f"{path}.{key}")


def components(vertices, pairs):
    """Independent Tarjan SCC on the raw directed relation, including isolated vertices and loops."""
    graph = {v: [] for v in vertices}
    for a, b in pairs:
        require(a in graph and b in graph, f"dangling edge {a} to {b}")
        graph[a].append(b)
    visit_order, lowest, active, stack, found = {}, {}, set(), [], []

    def visit(v):
        visit_order[v] = lowest[v] = len(visit_order)
        active.add(v)
        stack.append(v)
        for w in graph[v]:
            if w not in visit_order:
                visit(w)
                lowest[v] = min(lowest[v], lowest[w])
            elif w in active:
                lowest[v] = min(lowest[v], visit_order[w])
        if lowest[v] == visit_order[v]:
            group = set()
            while True:
                w = stack.pop()
                group.add(w)
                active.remove(w)
                if w == v:
                    break
            if len(group) > 1 or v in graph[v]:
                found.append(group)
    for v in graph:
        if v not in visit_order:
            visit(v)
    return found


def cycles(vertices, pairs_with_ids, report, place):
    pairs = [(a, b) for a, b, _ in pairs_with_ids]
    expected = {}
    for group in components(vertices, pairs):
        expected[tuple(sorted(group))] = sorted(i for a, b, i in pairs_with_ids if a in group and b in group)
    actual = {}
    for row in report:
        group = tuple(sorted(unique(row["members"], place)))
        require(group not in actual, f"{place}: duplicate cycle")
        actual[group] = sorted(row["internal_edges"])
    same(actual, expected, place)
    return len(actual)


def graphs(g):
    ns = keyed(g["nodes"], "id", "nodes")
    es = keyed(g["edges"], "id", "edges")
    cs = keyed(g["claims"], "claim_id", "claims")
    ts = keyed(g["terms"], "term_id", "terms")
    obs = keyed(g["obligations"], "id", "obligations")
    rs = keyed(g["receipts"], "id", "receipts")
    require(set(ns).isdisjoint(cs) and set(es).isdisjoint(set(ns) | set(cs)), "colliding graph ID namespaces")
    same(Counter(n["claim_id"] for n in ns.values() if "claim_id" in n), Counter(cs.keys()), "one node per claim")
    incoming = defaultdict(list)
    triples = set()
    for e in es.values():
        a, b, k = e["from"], e["to"], e["kind"]
        require(a in ns and b in ns, f"{e['id']}: missing endpoint")
        require((a, b, k) not in triples, f"{e['id']}: duplicate relation")
        triples.add((a, b, k))
        incoming[b].append(e)
        if e["proof_path"]:
            require(k in DERIVATIONS, f"{e['id']}: {k} cannot establish a proof dependency")
            require(ns[a]["status"] not in INCOMPLETE | {"OWED", "OPEN", "RECORD", "REGISTRY", "SOURCE ID",
                    "WITNESS", "REFUTED", "CHECKED"}, f"{e['id']}: unsupported proof premise {a}")
    cycle_count = cycles(ns, [(e["from"], e["to"], e["id"]) for e in es.values()], g["raw_cycles"], "raw SCC")
    for c in cs.values():
        k, node, status = c["claim_id"], c["new_graph_node_id"], c["status"]
        require(node in ns and ns[node].get("claim_id") == k, f"{k}: wrong claim node")
        same(ns[node]["status"], status, f"{k} node status")
        require(ns[node]["kind"] != "primitive", f"{k}: claim classified as primitive")
        if status in INCOMPLETE | {"REFUTED"}:
            require(c["gap_ids"], f"{k}: missing obligation")
        if status == "REFUTED":
            require(c["counterexample_ids"], f"{k}: missing counterexample")
        if status == "CHECKED":
            require(ns[node]["kind"] == "finite check" and any(r in c["receipt_ids"] for r in
                    ("IK-RCT-GROUP", "IK-RCT-CONTACTS", "IK-RCT-ADVERSARY", "IK-RCT-LGGR", "IK-RCT-BOUND")),
                    f"{k}: finite check lacks an executable witness")
        if status in INCOMPLETE:
            require(ns[node]["kind"] in {"interpretation", "empirical claim", "obligation"},
                    f"{k}: incomplete claim appears as an established result")
        if status == "PROVED":
            require(ns[node]["kind"] == "theorem", f"{k}: a proof is labeled as {ns[node]['kind']}")
            require(c["lean_declarations"] or "IK-RCT-WRITTEN" in c["receipt_ids"] or
                    ("IK-RCT-ADVERSARY" in c["receipt_ids"] and c["source_locations"][0]["path"] ==
                     LOCAL + "/audit/adversary/README.md" and c.get("receipt_keys")),
                    f"{k}: theorem without a declaration or written proof")
            require(c["evidence_kind"] not in {"finite executable check", "source_hypothesis", "definition"},
                    f"{k}: method gives no theorem")
        for field in ("claimed_source_status", "audited_standing", "evidence_kind", "verification_state",
                      "proof_method", "mapping_note"):
            require(isinstance(c[field], str) and c[field].strip(), f"{k}: missing {field}")
        for field, allowed in (("gap_ids", obs), ("counterexample_ids", ns), ("receipt_ids", rs),
                               ("term_ids", ts), ("proof_dependencies", cs)):
            require(unique(c[field], f"{k} {field}") <= allowed.keys(), f"{k}: unknown {field}")
        edges = incoming[node]
        same(unique(c["dependency_edge_ids"], k), {e["id"] for e in edges}, f"{k} incoming edges")
        for field, kind in (("receipt_ids", "checked-by"), ("gap_ids", "proposed-bridge")):
            for parent in c[field]:
                require((parent, node, kind) in triples, f"{k}: missing {kind} for {parent}")
        for ce in c["counterexample_ids"]:
            require(ce.startswith("IK-CEX-") and ns[ce]["kind"] == "finite check" and
                    ns[ce].get("receipt_ids") and set(ns[ce]["receipt_ids"]) <= rs.keys(),
                    f"{k}: unbound counterexample {ce}")
            kind = "contradicts" if status == "REFUTED" else "checked-by"
            require((ce, node, kind) in triples, f"{k}: wrong edge for {ce}")
        for p in c["proof_dependencies"]:
            require(any(e["from"] == cs[p]["new_graph_node_id"] and e["kind"] == "proved-from" and
                        e["proof_path"] for e in edges), f"{k}: missing typed proof premise {p}")
        claim_parents = {ns[e["from"]]["claim_id"] for e in edges if e["proof_path"] and
                         e["kind"] == "proved-from" and "claim_id" in ns[e["from"]]}
        same(claim_parents, set(c["proof_dependencies"]), f"{k} unregistered proof dependencies")
        referenced = {(d["path"], d["name"]) for d in c["lean_declarations"]}
        refs = set()
        for e in edges:
            n = ns[e["from"]]
            if "declaration" in n:
                refs.add((n["source"]["path"], n["declaration"]))
                if e["proof_path"]:
                    require(status == "PROVED" and e["kind"] in {"proved-from", "specializes"},
                            f"{k}: inappropriate proof link to {n['declaration']}")
        same(refs, referenced, f"{k} declaration nodes")
        for f, attr in (("existing_claim_ids", "existing_claim_id"), ("existing_dag_ids", "existing_dag_id")):
            ids = {ns[e["from"]][attr] for e in edges if e["kind"] == "cited-by" and attr in ns[e["from"]]}
            if f == "existing_dag_ids" and c.get("canonical_package_custody"):
                custody = c["canonical_package_custody"]
                expected = set(c[f]) | set(custody if isinstance(custody, list) else [custody])
            else:
                expected = set(c[f])
            same(ids, expected, f"{k} {f} citations")
    for t in ts.values():
        tid = t["term_id"]
        same(ns[tid]["status"], t["standing"].upper(), f"{tid} node standing")
        require(t["holds_on"], f"{tid}: unused term")
        if t["standing"] == "owed":
            require(not re.search(r"\ballowed\b", t["term"], re.I) or
                    re.search(r"\bowed\b", t["term"], re.I), f"{tid}: 'allowed' misclassified as 'owed'")
        if t["standing"] == "forced":
            p = cs[t["forced_by"]]
            require(p["status"] == "PROVED" and (p["new_graph_node_id"], tid, "proved-from") in triples,
                    f"{tid}: forced term without a proved premise")
        same(unique(t["holds_on"], tid), {k for k, c in cs.items() if tid in c["term_ids"]}, tid)
        for cid in t["holds_on"]:
            c = cs[cid]
            expected_kind = "uses-definition" if t["standing"] == "forced" else "assumes"
            require((tid, c["new_graph_node_id"], expected_kind) in triples, f"{cid}: missing term {tid}")
    for c in cs.values():
        labels = {ts[tid]["term"] for tid in c["term_ids"]}
        require(set(c["required_terms"]) <= labels, f"{c['claim_id']}: required term missing from graph")
    for o in obs.values():
        oid = o["id"]
        require(ns[oid]["kind"] == "obligation" and ns[oid]["status"] == "OPEN" and all(
            o[field] for field in ("category", "missing", "completion_criterion", "proposed_test", "dependent_claim_ids")),
            f"{oid}: incomplete obligation")
        same(unique(o["dependent_claim_ids"], oid), {k for k, c in cs.items() if oid in c["gap_ids"]}, oid)
    return {"nodes": len(ns), "edges": len(es), "claims": len(cs), "terms": len(ts),
            "obligations": len(obs), "receipts": len(rs), "raw_scc_cycles": cycle_count,
            "by_status": dict(sorted(Counter(c["status"] for c in cs.values()).items()))}


def ledgers(g):
    for field, file in (("claims", "claims.yaml"), ("terms", "terms_ledger.yaml"), ("obligations", "obligations.yaml")):
        same(read(OUT / file), g[field], file)
    with (OUT / "claim_map.csv").open(encoding="utf-8-sig", newline="") as f:
        reader = csv.DictReader(f)
        same(tuple(reader.fieldnames), FIELDS, "claim_map.csv header")
        csv_rows = keyed(reader, "claim_id", "CSV")
    same(set(csv_rows), {c["claim_id"] for c in g["claims"]}, "CSV claim IDs")
    enriched = {"dependency_edge_ids", "receipt_ids", "gap_ids", "counterexample_ids", "term_ids",
                "new_graph_node_id", "audit_record"}
    audits = sorted((OUT / "audit").glob("*/claims.json")) + [OUT / "audit/protocol/theses.json"]
    rows = keyed((dict(row, audit_record=(RECORDED_TRANSFER / p.relative_to(OUT)).as_posix()) for p in audits for row in read(p)),
                 "claim_id", "original audit rows")
    same(set(csv_rows), set(rows), "all substantive audit rows have claims")
    for c in g["claims"]:
        cid = c["claim_id"]
        same(c["audit_record"], rows[cid]["audit_record"], f"{cid} audit owner")
        for field, v in rows[cid].items():
            if field not in enriched:
                same(c[field], v, f"{cid} audited {field}")
        for field in FIELDS:
            expected = c.get(field)
            encoded = csv_rows[cid][field]
            if isinstance(expected, (dict, list)):
                same(parse(encoded), expected, f"{cid} CSV {field}")
            else:
                same(encoded, "" if expected is None else expected, f"{cid} CSV {field}")
    return {"source_audit_rows": len(rows), "csv_rows": len(csv_rows), "matching_yaml_ledgers": 3}


def check_file(row):
    rel = row["path"]
    same(digest(rel), row["sha256"], f"{rel} SHA-256")
    if "bytes" in row:
        same(source(rel).stat().st_size, row["bytes"], f"{rel} byte count")


def span(loc):
    rel, start = loc["path"], loc["line"]
    end = loc.get("end_line", start)
    text = lines(rel)
    require(type(start) is int and type(end) is int and 0 < start <= end <= len(text),
            f"{rel}: invalid source span {start}–{end}")
    return "\n".join(text[start - 1:end])


def quotation(c):
    # The first citation locates the excerpt. A second citation can be a separately worded corroboration.
    loc = c["source_locations"][0]
    target = " ".join(c["source_statement"].split())
    first = " ".join(span(loc).split())
    later = " ".join(" ".join(lines(loc["path"])[loc["line"]:loc["line"] + 12]).split())
    joined = first + " " + later
    require(target in first or (target in joined and joined.index(target) < len(first)),
            f"{c['claim_id']}: quoted words absent at {loc['path']}:{loc['line']}")
    for loc in c["source_locations"][1:]:
        span(loc)


TOKEN = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"')
DECL = re.compile(r"^\s*(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|class|inductive|axiom|instance)\s+([\w'.]+)")


@cache
def lean(rel):
    """Keep source line numbers while masking comments (including nested comments) and string literals."""
    raw = "\n".join(lines(rel))
    chars = list(raw)
    i = depth = 0
    while i < len(raw):
        if depth:
            if raw.startswith("/-", i):
                chars[i:i + 2] = "  "
                depth += 1
                i += 2
            elif raw.startswith("-/", i):
                chars[i:i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if raw[i] != "\n":
                    chars[i] = " "
                i += 1
        else:
            tok = TOKEN.search(raw, i)
            if tok is None:
                break
            start, i = tok.span()
            chars[start:i] = ["\n" if ch == "\n" else " " for ch in raw[start:i]]
            if tok.group() == "/-":
                depth = 1
    require(not depth, f"{rel}: unclosed Lean comment")
    clean = "".join(chars).splitlines()
    stack, names_at = [], {}
    for n, line in enumerate(clean, 1):
        words = line.strip().split()
        if not words:
            continue
        if words[0] in {"namespace", "section"}:
            stack.append(words[1] if words[0] == "namespace" and len(words) > 1 else "")
        elif words[0] == "end" and stack:
            stack.pop()
        else:
            decl = DECL.match(line)
            if decl:
                ident = decl[2]
                full = ident.removeprefix("_root_.") if ident.startswith("_root_.") else ".".join(
                    [name for name in stack if name] + [ident])
                names_at[n] = (full, decl[1])
    return clean, names_at


def declaration(row, selected=False):
    key, rel, start = row["name"], row["path"], row["line"]
    clean, names_at = lean(rel)
    require(start in names_at and names_at[start][0] == key, f"{rel}:{start}: no declaration named {key}")
    if not selected:
        return
    same(digest(rel), row["source_sha256"], f"{key} source")
    last = row["last_line"]
    require(start <= last <= len(lines(rel)), f"{key}: bad declaration span")
    fragment = "\n".join(lines(rel)[start - 1:last]).rstrip()
    same(sha(fragment.encode()), row["declaration_sha256_lf"], f"{key} declaration digest")
    lexical = "\n".join(clean[start - 1:last])
    placeholders = re.findall(r"\b(?:sorry|admit|sorryAx)\b", lexical)
    same(placeholders, row["direct_placeholders"], f"{key} direct placeholders")
    same(bool(re.search(r"\bClassical\.(?:choice|choose)\b", lexical)), row["direct_choice"], f"{key} direct choice")
    imports = [l.strip().split(maxsplit=1)[1].strip() for l in clean if l.lstrip().startswith("import ")]
    same(imports, row["imports"], f"{key} imports")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


@cache
def git_index(revision):
    index = {}
    for line in git("ls-tree", "-r", "-t", "-z", revision).split(b"\0"):
        if line:
            meta, name = line.split(b"\t", 1)
            _, kind, ident = meta.decode().split()
            index[name.decode()] = (kind, ident)
    return index


def histories(g, m):
    ctx = read(OUT / "receipts/editions.json")
    current, named = g["source_revision"], g["secondary_revision"]
    same((current, named), (m["working_revision"], m["named_source_revision"]), "recorded revisions")
    same((current, named), (ctx["working_revision"], ctx["named_source_revision"]), "edition receipt")
    same(ctx["external_inputs"], m["task_documents"], "supplied input identities")
    same(m["initial_worktree"], ctx["state_before_work"], "initial worktree")
    same(m["working_toolchain"], source("lean-toolchain").read_text().strip(), "working toolchain")
    base_index, named_index = git_index(current), git_index(named)
    working_files = {k for k, (kind, _) in base_index.items() if kind == "blob"}
    for row in m["corpus_directories"]:
        rel = row["path"]
        same(base_index.get(rel), ("tree", row["git_tree"]), f"{rel} scope tree")
        same(sum(v.startswith(rel + "/") for v in working_files), row["tracked_file_count"], f"{rel} inventory size")
    for row in ctx["directory_comparison"]:
        rel = row["directory"]
        a, b = base_index[rel][1], named_index[rel][1]
        same((a, b, a == b), (row["working_tree_object"], row["named_tree_object"], row["equal"]), rel)
    rel = ctx["canonical_path"]
    for rev, field, size in ((current, "working_dag_sha256", "worktree_dag_nodes"),
                             (named, "named_dag_sha256", "named_source_dag_nodes")):
        raw = git("show", f"{rev}:{rel}")
        same(sha(raw), ctx[field], f"{rev} canonical DAG digest")
        nodes = parse(raw)["nodes"]
        same(len(nodes), ctx[size], f"{rev} canonical DAG count")
        if rev == named:
            registered = keyed(nodes, "id", "secondary registry")
            for key, row in ctx["newer_related_rows"].items():
                prior = registered[key]
                for f in ("title", "statement"):
                    same(row[f], prior[f], key + " named-edition " + f)
                same(row["lean_file"], prior["artifacts"]["lean_file"], key + " named-edition source")
                same(row["lean_declarations"], prior["artifacts"]["lean_theorems"], key + " registered declarations")
                same(sha(git("show", f"{named}:" + row["lean_file"])), row["sha256"], key + " named-edition bytes")
    return working_files


def sources(g):
    m = read(OUT / "source_manifest.json")
    working_files = histories(g, m)
    hashed = keyed(m["file_hashes"], "path", "source manifest")
    for rel, r in hashed.items():
        if not rel.startswith(LOCAL + "/"):
            require(rel in working_files, f"manifest uses path absent at working revision: {rel}")
        check_file(r)
    for r in m["cognitive_warfare_companions"]:
        require(r["main"] in hashed and set(r["ledger"]) <= hashed.keys(), f"{r['paper']}: incomplete custody")
        same(digest(r["main"]), r["sha256"], r["main"])
    catalog = {}
    for row in m["selected_declarations"]:
        k = (row["path"], row["name"])
        require(k not in catalog, f"duplicate declaration edition {k}")
        catalog[k] = row
        declaration(row, selected=True)
    actual = set()
    for c in g["claims"]:
        quotation(c)
        for loc in c["source_locations"]:
            require(loc["path"] in hashed, f"{c['claim_id']}: source missing from manifest")
        for d in c["lean_declarations"]:
            key = (d["path"], d["name"])
            actual.add(key)
            require(key in catalog and key[0] in hashed, f"{c['claim_id']}: unbound declaration {key}")
            if d.get("line"):
                same(d["line"], catalog[key]["line"], str(key))
            if c["status"] == "PROVED":
                require(not catalog[key]["direct_placeholders"], f"{c['claim_id']}: observed proof placeholder")
    same(actual, set(catalog), "selected declaration inventory")
    for node in g["nodes"]:
        if loc := node.get("source"):
            require(loc["path"] in hashed, f"{node['id']}: no source digest")
            if loc.get("line"):
                span(loc)
            if node.get("declaration"):
                row = catalog.get((loc["path"], node["declaration"]))
                if row is None:
                    declaration(dict(name=node["declaration"], **loc))
                elif loc.get("line"):
                    same(loc["line"], row["line"], node["id"])
    dag = read(source("dag/derivation_dag.json"))
    old = keyed(dag["nodes"], "id", "canonical nodes")
    nodes = {n["id"]: n for n in g["nodes"]}
    registered = {n["existing_dag_id"] for n in nodes.values() if n.get("existing_dag_id")}
    for n in nodes.values():
        if k := n.get("existing_dag_id"):
            same(n["title"], old[k]["title"], f"registry entry {k}")
    induced = {(e["from"], e["to"]) for e in dag["edges"] if e["from"] in registered and e["to"] in registered}
    mapped = {(nodes[e["from"]]["existing_dag_id"], nodes[e["to"]]["existing_dag_id"]) for e in g["edges"]
              if e["kind"] == "cited-by" and all("existing_dag_id" in nodes[e[k]] for k in ("from", "to"))}
    same(mapped, induced, "retained canonical source references")
    historical = read(source("dag/derivations/lggr/derivation_dag.json"))
    previous_ids = {n["id"] for n in historical["nodes"]}
    for c in g["claims"]:
        loc = c["source_locations"][0]["path"]
        applicable = {loc}
        for item in m["cognitive_warfare_companions"]:
            if PurePosixPath(loc).is_relative_to(PurePosixPath(item["main"]).parent):
                applicable.update([item["main"], *item["ledger"]])
        for key in c["existing_claim_ids"]:
            if c["paper"].startswith("LGGR "):
                require(key in previous_ids, f"{c['claim_id']}: no historical entry {key}")
            else:
                pattern = r"(?<![\w-])" + re.escape(key) + r"(?![\w-])"
                require(any(re.search(pattern, "\n".join(lines(p))) for p in applicable),
                        f"{c['claim_id']}: no edition-matched source ledger entry {key}")
    return {"manifest_files": len(hashed), "selected_declaration_editions": len(actual),
            "corpus_trees": len(m["corpus_directories"]), "canonical_registry_entries": len(registered),
            "canonical_induced_relations": len(mapped), "edition_revisions": [g["source_revision"], g["secondary_revision"]]}


def archive(g):
    lg = OUT / "audit/lggr"
    index = read(lg / "sources.json")
    same(index["audited_revision"], g["source_revision"], "LGGR source edition")
    declared = read(lg / "declarations.json")
    packages = keyed(index["packages"], "paper", "LGGR packages")
    same(set(packages), {f"LGGR {p}" for p in ("I", "II", "III", "IV", "V", "VI", "VII", "VIII")}, "supplied LGGR volumes")
    archive_paths = set()
    for p in packages.values():
        for f in (p["manuscript"], p["claim_ledger"], *p["archive_files"], *p["lean_sources"], *p["historical_axiom_reports"]):
            check_file(f)
        archive_paths.update(i["path"] for i in p["archive_files"])
        for k, d in declared[p["paper"]].items():
            same(k, d["name"], "LGGR declaration identity")
            declaration(d)
    for item in [index["source_of_registration"], *index["native_reference_files"],
                 *index["historical_replay_candidates"], *index["support_variants"]]:
        check_file(item)
    rows = keyed(read(lg / "source_rows.json"), "archived_claim_id", "LGGR historical rows")
    same(g["archive_inventory"], list(rows.values()), "full archive row inventory in graph")
    old = read(source("dag/derivations/lggr/derivation_dag.json"))
    registry = keyed(old["nodes"], "id", "LGGR source registry")
    cs = {c["claim_id"]: c for c in g["claims"]}
    for k, r in rows.items():
        text = span(r)
        same(text, r["source_span"], f"{k} source span")
        same(sha(text.encode()), r["span_sha256_lf"], f"{k} span digest")
        require(r["paper"] in packages and k in registry, f"{k}: source edition absent")
        same(r["historical_depends_on"], registry[k]["depends_on"], f"{k} historic dependencies")
        require(set(r["qualified_lean_source_matches"]) <= declared[r["paper"]].keys(), f"{k}: unresolved archive declaration")
        if c := r["investigation_claim"]:
            require(c in cs and k in cs[c]["existing_claim_ids"], f"{k}: wrong investigation claim {c}")
        for binding in r["additional_binding_rows"]:
            same(span(binding).strip(), binding["text"].strip(), f"{k} evidence link")
    raw = read(lg / "raw_dependencies.json")
    for item in raw["sources"]:
        check_file(item)
    same(raw["historical_node_count"], len(registry), "raw registry node count")
    same(raw["historical_edges_verbatim"], old["edges"], "raw historical edges")
    adjacency = {n["id"]: n["depends_on"] for n in old["nodes"] if n["depends_on"]}
    same(raw["historical_per_node_dependencies"], adjacency, "raw node-declared dependencies")
    links = {(e["from"], e["to"]) for e in old["edges"]}
    by_node = {(a, b) for b, parents in adjacency.items() for a in parents}
    same({tuple(p) for p in raw["explicit_only"]}, links - by_node, "edge-only historical dependencies")
    same({tuple(p) for p in raw["node_field_only"]}, by_node - links, "node-only historical dependencies")
    cycle_count = cycles(registry, [(a, b, [a, b]) for a, b in links | by_node],
                         raw["historical_union_scc_cycles"], "historical union SCC")
    canonical = read(source("dag/derivation_dag.json"))
    focus = {n["id"] for n in canonical["nodes"] if n["id"].startswith("DER-160") or
             n["id"] in {f"OWE-{i}" for i in range(8101, 8122)}}
    induced = [e for e in canonical["edges"] if e["from"] in focus and e["to"] in focus]
    same(raw["canonical_lggr_induced_edges"], induced, "canonical LGGR raw induced edges")
    cycles(focus, [(e["from"], e["to"], [e["from"], e["to"]]) for e in induced],
           raw["canonical_lggr_induced_scc_cycles"], "canonical LGGR SCC")
    reg_rows = {n["id"] for n in registry.values() if n["id"].startswith("LGGR-P") and
                n["id"].startswith(tuple(f"LGGR-P{x}-" for x in ("I","II","III","IV","V","VI","VII","VIII")))}
    same(set(rows), reg_rows, "historical paper row census")
    return {"paper_packages": len(packages), "archive_files": len(archive_paths), "source_rows": len(rows),
            "archive_declaration_editions": sum(map(len, declared.values())), "historical_nodes": len(registry),
            "historical_raw_edges": len(links), "historical_union_scc_cycles": cycle_count,
            "canonical_lggr_induced_edges": len(induced)}


def pointer(record, pointer_path):
    current = record
    for token in pointer_path.strip("/").split("/"):
        key = token.replace("~1", "/").replace("~0", "~")
        current = current[int(key)] if isinstance(current, list) else current[key]
    require(current is not None, f"empty evidence pointer {pointer_path}")
    return current


@cache
def commit_exists(revision):
    result = subprocess.run(["git", "cat-file", "-t", revision], cwd=ROOT, capture_output=True)
    return result.returncode == 0 and result.stdout.strip() == b"commit"


@cache
def committed_digest(revision, path):
    try:
        return sha(git("cat-file", "blob", revision + ":" + path))
    except subprocess.CalledProcessError as exc:
        raise Invalid(f"{path}: input absent from commit {revision}") from exc


def replay_revision(document, source_revision, formal):
    same(document["source_revision"], source_revision, "audited source edition")
    revision = document["execution_revision"]
    require(isinstance(revision, str) and re.fullmatch(r"[0-9a-f]{40}", revision) and commit_exists(revision),
            "execution revision must name an available full Git commit")
    program = "lean4/PartialSender.lean" if formal else "rust/conflict_check.rs"
    runner = "audit/formal/python/replay.py" if formal else "python/check_bound.py"
    prefix = LOCAL if git_blob(revision, LOCAL + "/" + program) is not None else OUT.relative_to(ROOT).as_posix()
    paths = {prefix + "/" + p for p in (program, runner, "python/replay_receipts.py", "python/editions.py")}
    inputs = document["execution_inputs"]
    same(set(inputs), paths, "execution input inventory")
    for path, h in inputs.items():
        same(h, committed_digest(revision, path), path + " execution bytes")
    same(inputs[prefix + "/" + program], digest(LOCAL + "/" + program), "executed experiment source")


def formal_receipts(g):
    fresh = read(OUT / "receipts/formal_new.json")
    can = read(OUT / "receipts/formal_canonical.json")
    editions = read(OUT / "receipts/formal_editions.json")
    for document, rid in ((fresh, "01"), (can, "02"), (editions, "03")):
        same(document["id"], "IK-RCT-FORMAL-" + rid, "formal receipt identity")
        replay_revision(document, g["source_revision"], formal=True)
        same(document["toolchain"], source("lean-toolchain").read_text().strip(), rid + " toolchain")
    checked = defaultdict(set)
    body = {}
    for key, rec in can["declarations"].items():
        mod = can["modules"][rec["module"]]
        rel = mod["source"]
        declaration({"name": key, "path": rel, "line": rec["line"]})
        require(bool(rec["kernel_type"].strip()), key + " missing imported kernel type")
        same(rec["axioms"], rec["historical_axioms"], key + " current and historical axiom lists")
        require("sorryAx" not in rec["axioms"], f"{key}: sorryAx in kernel receipt")
        checked[can["id"]].add((rel, key))
        body[rel, key] = rec
    for mod in can["modules"].values():
        same(digest(mod["source"]), mod["source_sha256"], mod["source"])
        same(digest(mod["historical_receipt"]), mod["historical_receipt_sha256"], mod["historical_receipt"])
        for rel, h in mod["source_and_imports_checked"].items():
            same(digest(rel), h, rel)
    require(can["proof_inspection"]["proof_bodies_reelaborated"] is True, "canonical proofs require source elaboration")
    library = can["compiled_sources"]
    fixture = editions["active_correction"]
    canonical_inputs = {p for m in can["modules"].values() for p in m["source_and_imports_checked"]}
    same(set(library), canonical_inputs | set(fixture["imports_checked"]), "compiled library coverage")
    roots = ("RetentionAndRefusal", "WitnessedDifference.SequentialRetention")
    same(set(fresh["compiled_imports"]), {p for m in roots for p in can["modules"][m]["source_and_imports_checked"]},
         "adapter import coverage")
    for rel, artifact in library.items():
        same(artifact["source_sha256"], committed_digest(g["source_revision"], rel), rel + " pinned Lean input")
        same(digest(rel), artifact["source_sha256"], rel + " compiled Lean input")
        require(re.fullmatch(r"[0-9a-f]{64}", artifact["olean_sha256"]) and
                set(artifact["project_imports"]) <= library.keys(), rel + " compiled artifact or dependency missing")
    for subset in (fresh["compiled_imports"], fixture["imports_checked"]):
        for rel, artifact in subset.items():
            same(artifact, library[rel], rel + " different compiled import")
    same(fixture["source_sha256"], committed_digest(g["source_revision"], fixture["source"]), "pinned fixture input")
    same(digest(fresh["source"]), fresh["source_sha256"], "new theorem source")
    for run in (fresh["build"], fresh["boundary_control_run"], can["proof_inspection"]):
        require(run["command"] and run["exit_code"] == 0, "formal check missing a successful command")
    ctrl = fresh["boundary_control_run"]
    same(sha(ctrl["lean_stdin"].encode()), ctrl["input_sha256"], "formal boundary control input")
    for name, rec in fresh["fresh_declarations"].items():
        declaration({"name": name, "path": fresh["source"], "line": rec["line"]})
        require(bool(rec["kernel_type"].strip()), name + " missing imported kernel type")
        require("'" + name + "'" in fresh["build"]["output"] and "sorryAx" not in rec["axioms"],
                f"{name}: absent from kernel output or contains placeholder")
        checked[fresh["id"]].add((fresh["source"], name))
        body[fresh["source"], name] = rec
    inst, bell = editions["archived_institutions"], editions["archived_bell"]
    for r in (inst, bell):
        same(digest(r["receipt"]), r["receipt_sha256"], r["receipt"])
        require(r["current_kernel_run"] is False, "historical archive reported as fresh kernel run")
    inst_dir = PurePosixPath(inst["source"]).parents[1]
    for rel, h in inst["source_inventory"].items():
        same(digest(str(inst_dir / rel)), h, rel)
    same(digest(bell["source"]), bell["sha256"], bell["source"])
    checked[editions["id"]].update((inst["source"], k) for k in inst["historical_axioms"])
    checked[editions["id"]].add((bell["source"], bell["declaration"]))
    old, active, queued = (editions[k] for k in ("historical_scoring", "active_correction", "queued_correction"))
    for r in (old, active):
        same(digest(r["source"]), r["source_sha256"], r["source"])
    for run in (old["native_record"], active["fresh_run"], queued["native_record"]):
        require(run["command"] and run["exit_code"] == 0, "formal edition lacks its recorded successful check")
    require(queued["current_kernel_run"] is False and old["current_kernel_run"] is False,
            "historical scoring or deposit misrepresented as a new check")
    same(digest(queued["source_archive"]), queued["archive_sha256"], "queued source archive")
    with zipfile.ZipFile(source(queued["source_archive"])) as z:
        same(sha(z.read(queued["member"])), queued["source_sha256"], "queued source member")
    checked[editions["id"]].update((old["source"], k) for k in old["historical_declarations"])
    checked[editions["id"]].add((active["source"], active["checked_declaration"]))
    claims = {c["claim_id"]: c for c in g["claims"]}
    for c in claims.values():
        formal = set(c["receipt_ids"]) & checked.keys()
        if formal:
            actual = {(d["path"], d["name"]) for d in c["lean_declarations"]}
            supported = set.union(*(checked[r] for r in formal))
            require(actual and actual <= supported, f"{c['claim_id']}: declarations outside formal receipt scope")
        if c["verification_state"] == "fresh_pinned_kernel":
            require(fresh["id"] in formal, f"{c['claim_id']}: fresh proof has no fresh kernel receipt")
        if c["verification_state"] == "source_bound_historical_kernel_receipt":
            require(can["id"] in formal, f"{c['claim_id']}: missing source-bound historical proof")
        # A checked body occurrence, rather than the presence of an import, underwrites these proof links.
        if set(c["receipt_ids"]) & {fresh["id"], can["id"]}:
            bodies = [body[d["path"], d["name"]] for d in c["lean_declarations"]]
            body_refs = set().union(*(r["direct_body_constants"] for r in bodies))
            for pred in c["proof_dependencies"]:
                require(any(d["name"] in body_refs for d in claims[pred]["lean_declarations"]),
                        f"{c['claim_id']}: premise {pred} absent from checked proof bodies")
    ns = {n["id"]: n for n in g["nodes"]}
    direct_edges = 0
    for e in g["edges"]:
        a, b = ns[e["from"]], ns[e["to"]]
        if not e["proof_path"] or not (a.get("declaration") and b.get("declaration")):
            continue
        rec = body.get((b["source"]["path"], b["declaration"]))
        require(rec is not None, f"{e['id']}: missing body or type receipt")
        refs = set(rec["direct_body_constants"])
        if e["kind"] == "uses-definition":
            refs.update(rec["direct_type_constants"])
        require(a["declaration"] in refs, f"{e['id']}: source absent from declaration body or type")
        direct_edges += 1
    return {"fresh_new_declarations": len(fresh["fresh_declarations"]), "canonical_declarations_reelaborated": len(can["declarations"]),
            "declaration_to_declaration_links_checked": direct_edges}


def receipts(g):
    ids = keyed(g["receipts"], "id", "receipt IDs")
    files = {r["id"]: set(r["files"]) for r in ids.values()}
    manifest = keyed(read(OUT / "source_manifest.json")["file_hashes"], "path", "manifest")
    ns = {n["id"]: n for n in g["nodes"]}
    for r in ids.values():
        rid = r["id"]
        require(r["scope"].strip() and unique(r["files"], rid) and files[rid] <= manifest.keys(),
                f"{rid}: unbound occurrence or empty scope")
        same(set(ns[rid]["files"]), files[rid], rid + " node files")
        same(ns[rid]["title"], r["scope"], rid + " node scope")
        for file in files[rid]:
            source(file)
            if file.endswith(".json"):
                record = read(source(file))
                if isinstance(record, dict) and ("receipt_id" in record or "id" in record):
                    same(record.get("receipt_id", record.get("id")), rid, f"{file} embedded receipt ID")
    contracts = {"READ": "receipts/application_sources.json", "WRITTEN": "audit/protocol/Bound.md",
                 "BOUND": "receipts/bound.json", "GROUP": "receipts/encounters.json", "CONTACTS": "receipts/collective.json",
                 "LGGR": "audit/lggr/finite_receipt.json", "FORMAL-01": "receipts/formal_new.json",
                 "FORMAL-02": "receipts/formal_canonical.json", "FORMAL-03": "receipts/formal_editions.json"}
    for suffix, path in contracts.items():
        require(LOCAL + "/" + path in files["IK-RCT-" + suffix], f"IK-RCT-{suffix}: wrong source file")
    app = read(OUT / "receipts/application_sources.json")
    inspected = set()
    for row in app["records"]:
        declaration(row, selected=True)
        inspected.add((row["path"], row["name"]))
        for previous in row["historical_reports"]:
            same(digest(previous["path"]), previous["sha256"], previous["path"])
            if "line" in previous:
                same(previous["text"], span(previous).strip(), f"{row['name']} archive receipt line")
            else:
                original = read(source(previous["path"]))
                symbol = row["name"].rsplit(".", 1)[-1]
                same(original["dependencies"][symbol], previous["axioms"], row["name"] + " historical axioms")
                same(original["source_sha256"], previous["registered_source_sha256"], row["name"] + " original bytes")
                same(original["source_sha256"] == row["source_sha256"], previous["source_hash_matches"], row["name"])
    rust = read(OUT / "receipts/bound.json")
    replay_revision(rust, g["source_revision"], formal=False)
    require(rust["exit_code"] == 0 and rust["command"], "finite Rust receipt scope")
    same(digest(rust["source"]), rust["sha256"], "Rust checker source bytes")
    same(rust["result"], {"relations": 256, "decoder_coloring_comparisons": 768, "triangle_alphabet": 3,
                          "full_view_alphabet": 2, "radius_one_binary_triple_centres": 2}, "Rust finite test domain")
    contact = read(OUT / "receipts/collective.json")
    same(contact["source_sha256"], digest(LOCAL + "/python/theses.py"), "collective executable source")
    same(contact["rows"], [[a, b, a * b] for a in range(2) for b in range(2)], "two-contact institutional action")
    require(contact["correct"] == 4 and contact["exit_code"] == 0 and contact["output_observed_by_members"] is False,
            "collective interface result")
    network = read(OUT / "receipts/encounters.json")
    same(network["base_revision"], g["source_revision"], "encounter source revision")
    for program, h in network["source_sha256"].items():
        same(digest(LOCAL + "/python/" + program), h, program + " source bytes")
    sizes = [2, 3, 5, 10]
    same(network["group_comparisons"]["population"], sizes, "participant count")
    runs = network["group_comparisons"]["rows"]
    coverage = {(n, shape, regime, task) for n in sizes for shape in ("chain", "star", "ring", "broadcast")
                for regime in ("fixed_total", "per_member") for task in ("designated", "all", "single_teacher", "two_teachers")}
    same({tuple(r[k] for k in ("n","topology","regime","task")) for r in runs}, coverage, "matched protocols")
    same(len(runs), len(coverage), "matched protocol row count")
    for r in runs:
        a, p = r["goal_case_answers"], r["goal_case_answers_possible"]
        if r["task"] == "designated":
            same(a, r["member_case_answers"][0], "designated receiver score")
        elif r["task"] == "all":
            same(a, sum(r["member_case_answers"]), "all-member score")
        else:
            same(a, r["newcomer"]["case_answers"], "onward transfer score")
        same(p, 12 * (r["n"] if r["task"] == "all" else 1), "eligible applications")
        same(r["goal_all_exact"], a == p, "full checked coverage")
        require(0 <= a <= p and r["source_bits"] == 2, "invalid checked range or altered ideal-source grant")
    lg = read(OUT / "audit/lggr/finite_receipt.json")
    for obj in lg["inputs"]:
        check_file(obj)
    adversary = read(OUT / "receipts/adversary.json")
    same(adversary["id"], "IK-RCT-ADVERSARY", "independent adversary receipt")
    same(adversary["source_revision"], g["source_revision"], "adversary revision")
    same(adversary["compared_rust_bound"], {"source_revision": rust["source_revision"], "source_sha256": rust["sha256"],
         "triangle_alphabet": rust["result"]["triangle_alphabet"], "full_view_alphabet": rust["result"]["full_view_alphabet"]},
         "independent comparison with the Rust results")
    require(adversary["run"]["exit_status"] == 0 and adversary["command"], "adversary executable run")
    for rel, h in adversary["source_sha256"].items():
        same(digest(LOCAL + "/" + rel), h, rel + " adversary input")
    points = 0
    for c in g["claims"]:
        rid = c["claim_id"]
        attached = set(c["receipt_ids"])
        if path := c.get("receipt_path"):
            require(any(path in files[k] for k in attached), f"{rid}: evidence path outside linked receipts")
            data = read(source(path))
            for key in c["receipt_keys"]:
                pointer(data, key)
                points += 1
        if note := c.get("counterexample_receipt_key"):
            f, ptr = note.split("#")
            require(any(PurePosixPath(name).name == f for k in attached for name in files[k]), f"{rid}: counterexample file missing")
            same(pointer(lg, ptr)["claim_id"], rid, rid + " counterexample identity")
        if "IK-RCT-READ" in attached:
            require({(d["path"], d["name"]) for d in c["lean_declarations"]} <= inspected,
                    f"{rid}: inspected application proof outside receipt scope")
        if c["paper"].startswith("LGGR "):
            require("IK-RCT-LGGR" in attached, f"{rid}: no source package receipt")
        if c["verification_state"] == "fresh source-bound Python replay":
            require(bool(c.get("receipt_keys")) and "IK-RCT-GROUP" in attached, f"{rid}: finite experiment reference absent")
    return {"receipt_bindings": len(ids), "application_declarations": len(inspected), "explicit_evidence_pointers": points,
            "matched_group_runs": len(runs), "finite_relations_in_bound_receipt": rust["result"]["relations"],
            **formal_receipts(g)}


class Page(HTMLParser):
    def __init__(self, document):
        super().__init__(convert_charrefs=True)
        self.ids, self.views, self.scripts, self.hrefs = set(), set(), {}, []
        self.current = None
        self.feed(document)

    def handle_starttag(self, tag, attributes):
        attrs = dict(attributes)
        ident = attrs.get("id")
        if ident:
            require(ident not in self.ids, f"duplicate HTML id {ident}")
            self.ids.add(ident)
        if "data-view" in attrs:
            self.views.add(attrs["data-view"])
        if tag in {"script", "link", "iframe", "img"}:
            require(not (attrs.get("src") or attrs.get("href")), f"local page depends on an external {tag}")
        if tag in {"script", "style"}:
            self.current = ident or tag
            self.scripts[self.current] = ""
        if tag == "a" and "href" in attrs:
            self.hrefs.append(attrs["href"])

    def handle_data(self, data):
        if self.current:
            self.scripts[self.current] += data

    def handle_endtag(self, tag):
        if tag in {"script", "style"}:
            self.current = None


def depths(g):
    ids = [n["id"] for n in g["nodes"]]
    pairs = [(e["from"], e["to"]) for e in g["edges"] if e["proof_path"]]
    group = {v: v for v in ids}
    for comp in components(ids, pairs):
        for v in comp:
            group[v] = min(comp)
    parents = defaultdict(set)
    for a, b in pairs:
        if group[a] != group[b]:
            parents[group[b]].add(group[a])
    @cache
    def rank(rep):
        return max((rank(q) + 1 for q in parents[rep]), default=0)
    return {v: rank(group[v]) for v in ids}


def ancestry(g, focus):
    prev = defaultdict(set)
    for e in g["edges"]:
        if e["proof_path"]:
            prev[e["to"]].add(e["from"])
    seen, todo = {focus}, [focus]
    while todo:
        new = prev[todo.pop()] - seen
        seen.update(new)
        todo.extend(new)
    return seen


def verify_href(origin, link, page_ids=None):
    uri = urlsplit(unquote(link))
    if uri.scheme in {"https", "http", "mailto"}:
        return
    require(not uri.scheme and not uri.netloc, f"{origin.name}: unsupported link {link}")
    if not uri.path:
        if page_ids is not None and uri.fragment:
            require(uri.fragment in page_ids, f"{origin.name}: missing anchor {link}")
        return
    absolute = (origin.parent / uri.path).resolve()
    require(absolute.is_relative_to(ROOT), f"{origin.name}: link outside repository {link}")
    if absolute.is_dir() or absolute == OUT / "validation_report.json":
        return
    rel = absolute.relative_to(ROOT).as_posix()
    source(rel)
    if re.fullmatch(r"L[0-9]+", uri.fragment):
        span({"path": rel, "line": int(uri.fragment[1:])})


def visible_text(group):
    return [("".join(el.itertext()).strip(), float(el.attrib["x"]), float(el.attrib["y"]),
             float(el.attrib["font-size"])) for el in group if el.tag.split("}")[-1] == "text"]


def claim_annotation(group, node, claim, term_index):
    visible = visible_text(group)
    by_text = {t: y for t, x, y, size in visible}
    cid, nid = claim["claim_id"], claim["new_graph_node_id"]
    require(cid in by_text and nid in by_text and node["status"] in by_text,
            f"{nid}: missing visible claim ID, graph ID or status")
    start, end = by_text[cid], by_text[nid]
    require(start > by_text[node["status"]] and end > start, f"{nid}: ID annotation out of position")
    section = [t for t, x, y, size in visible if start < y < end]
    ids = set(re.findall(r"\b(?:DER|OWE)-[\w-]+", " ".join(t for t in section if "Custody" not in t)))
    same(ids, set(claim["existing_dag_ids"]), nid + " visible existing DAG IDs")
    require(ids or "DAG no exact reference" in section, f"{nid}: unmapped DAG omitted")
    if claim.get("canonical_package_custody"):
        require(claim["canonical_package_custody"] in " ".join(t for t, x, y, size in visible if y > start),
                f"{nid}: missing package custody")
    for title, x, y, point in visible:
        if start <= y <= end:
            require(point >= 11, f"{nid}: annotation too small")
    states = Counter(term_index[k]["standing"] for k in claim["term_ids"])
    above = " ".join(t for t, x, y, size in visible if y < start).lower()
    for state, count in states.items():
        require(f"{count} {state}" in above, f"{nid}: {state} terms invisible")
    if states["owed"]:
        for key in claim["term_ids"]:
            if term_index[key]["standing"] == "owed":
                require(term_index[key]["term"].lower() in above, f"{nid}: unpaid term not displayed")
    if claim["gap_ids"]:
        require("open obligation" in above, f"{nid}: open obligations omitted")


def svg_view(g, file, which, expected, ranks, config, graph_hash, doc=None):
    if doc is None:
        doc = ET.parse(file).getroot()
    meta = parse(doc.find("{*}metadata[@id='render-metadata']").text)
    same(meta["graph_sha256"], graph_hash, file.name + " graph digest")
    same(meta["view"], which, file.name + " view identity")
    groups = keyed((dict(id=n.get("data-node"), element=n) for n in doc.iter() if n.get("data-node")), "id", file.name)
    paths = keyed((dict(id=e.get("data-edge"), element=e) for e in doc.iter() if e.get("data-edge")), "id", file.name)
    induced = {e["id"]: e for e in g["edges"] if e["from"] in expected and e["to"] in expected}
    same(set(groups), expected, file.name + " displayed node set")
    same(set(paths), set(induced), file.name + " displayed edge set")
    same(unique(meta["node_ids"], file.name), expected, file.name + " node metadata")
    same(unique(meta["edge_ids"], file.name), set(induced), file.name + " edge metadata")
    bounds = {}
    nindex = {n["id"]: n for n in g["nodes"]}
    cindex = {c["new_graph_node_id"]: c for c in g["claims"]}
    terms = {t["term_id"]: t for t in g["terms"]}
    xy = defaultdict(list)
    canvas = list(map(float, doc.get("viewBox").split()))
    require(canvas[:2] == [0, 0] and canvas[2:] == [float(doc.get("width")), float(doc.get("height"))],
            file.name + ": inconsistent viewBox")
    for key, entry in groups.items():
        elem = entry["element"]
        node = nindex[key]
        same(int(elem.get("data-depth")), ranks[key], key + " dependency rank")
        same(int(elem.get("data-band")), node["band"], key + " construction band")
        x, y, w, h = (float(elem.get("data-" + k)) for k in ("x", "y", "width", "height"))
        move = re.fullmatch(r"translate\(([-.\d]+)[ ,]+([-.\d]+)\)", elem.get("transform", ""))
        require(move and tuple(map(float, move.groups())) == (x, y), key + ": unapplied card geometry")
        require(0 <= x < x + w <= canvas[2] and 0 <= y < y + h <= canvas[3], key + ": clipped card")
        bounds[key] = (x, y, w, h)
        xy[ranks[key]].append((x, y, w, h, node["band"]))
        same(elem.find("{*}title").text, node["title"], key + " node title")
        texts = visible_text(elem)
        require(texts and all(0 <= xx < w and 0 < yy <= h for _, xx, yy, _ in texts), key + ": clipped text")
        card = config["cards"][key]
        same(card["band"], node["band"], key + " interactive band")
        same(card["height"], h, key + " interactive height")
        same(visible_text(ET.fromstring("<g>" + card["html"] + "</g>")), texts, key + " interactive node labels")
        if key in cindex:
            claim_annotation(elem, node, cindex[key], terms)
    previous_right = -1
    for d, items in sorted(xy.items()):
        xvals = {x for x, y, w, h, b in items}
        require(len(xvals) == 1 and min(xvals) > previous_right, f"{file.name}: columns not ordered by depth")
        previous_right = max(x + w for x, y, w, h, b in items)
        previous_y, previous_band = -1, -1
        for x, y, w, h, band in sorted(items, key=lambda i: i[1]):
            require(y >= previous_y and band >= previous_band, f"{file.name}: overlapping cards or reversed bands")
            previous_y, previous_band = y + h, band
    for key, wrapper in paths.items():
        edge, curve = induced[key], wrapper["element"]
        same(curve.get("data-kind"), edge["kind"], key + " visual edge type")
        require(curve.get("marker-end") and curve.get("stroke") not in {None, "none"}, key + ": hidden edge")
        numbers = [float(z) for z in re.findall(r"[-+]?(?:\d*\.)?\d+", curve.get("d", ""))]
        require(len(numbers) >= 4, key + ": missing edge geometry")
        for endpoint, (a, b) in ((edge["from"], numbers[:2]), (edge["to"], numbers[-2:])):
            x, y, w, h = bounds[endpoint]
            require(min(abs(a - x), abs(a - (x + w))) < 1 and y <= b <= y + h, key + ": edge joins wrong card")
    return doc, {"nodes": len(groups), "edges": len(paths)}


def png_samples(image_path, svg, graph_hash, svg_hash):
    """Check PNG chunks and reconstruct overview pixels independently of display metadata."""
    data = image_path.read_bytes()
    require(data[:8] == b"\x89PNG\r\n\x1a\n", "invalid PNG signature")
    off, compressed, metadata, chunks = 8, bytearray(), {}, []
    while off < len(data):
        size, name = struct.unpack_from(">I4s", data, off)
        payload = data[off + 8:off + 8 + size]
        expected, = struct.unpack_from(">I", data, off + 8 + size)
        same(zlib.crc32(name + payload), expected, "PNG chunk CRC")
        chunks.append(name)
        if name == b"IHDR":
            w, h, depth, color, cm, fm, interlace = struct.unpack(">IIBBBBB", payload)
            same((w, h), (int(svg.get("width")), int(svg.get("height"))), "overview raster dimensions")
            same((depth, color, cm, fm, interlace), (8, 2, 0, 0, 0), "expected eight-bit noninterlaced RGB PNG")
        elif name == b"tEXt":
            key, value = payload.split(b"\0", 1)
            require(key not in metadata, "duplicate PNG text key")
            metadata[key] = value.decode("latin-1")
        elif name == b"IDAT":
            compressed.extend(payload)
        off += 12 + size
    require(chunks[0] == b"IHDR" and chunks[-1] == b"IEND" and off == len(data), "truncated PNG")
    same(metadata[b"graph_sha256"], graph_hash, "PNG graph provenance")
    same(metadata[b"svg_sha256"], svg_hash, "PNG overview SVG provenance")
    meta = parse(svg.find("{*}metadata").text)
    for key in ("node_ids", "edge_ids"):
        same(parse(metadata[key.encode()]), meta[key], "PNG " + key)
    same(metadata[b"view"], meta["view"], "PNG view")
    groups = [n for n in svg.iter() if n.get("data-node")]
    # Sample text bands used for the ID annotations and a blank corner inside every card.
    bands, blanks, ink = defaultdict(list), defaultdict(list), Counter()
    for group in groups:
        k = group.get("data-node")
        x, y, width, height = (int(group.get("data-" + key)) for key in ("x","y","width","height"))
        rect = group.find("{*}rect")
        fill = bytes.fromhex(rect.get("fill").lstrip("#"))
        blanks[y + height - 9].append((x + width - 6, fill, k))
        for el in group.findall("{*}text"):
            text = el.text or ""
            if text == k or text.startswith(("IK-CLM-", "DAG ")):
                sx, sy = x + int(el.get("x")), y + int(el.get("y"))
                for yy in range(sy - 9, sy + 2):
                    bands[yy].append((sx, x + width - 15, fill, (k, text)))
    stride = w * 3
    raw = zlib.decompress(compressed)
    same(len(raw), h * (1 + stride), "decoded PNG byte count")
    try:
        from PIL import Image
    except ImportError:
        image = None
    else:
        # Pillow's optimized unfilter and our standard-library fallback test the same pixels.
        with Image.open(image_path) as im:
            image = im.tobytes()
    previous = bytearray(stride)
    for row in range(h):
        if image is not None:
            if row not in bands and row not in blanks:
                continue
            pixels = image[row * stride:(row + 1) * stride]
        else:
            start = row * (stride + 1)
            fil = raw[start]
            pixels = bytearray(raw[start + 1:start + 1 + stride])
            if fil == 2:
                pixels = bytearray((x + y) & 255 for x, y in zip(pixels, previous))
            elif fil in (1, 3, 4):
                for i, residual in enumerate(pixels):
                    a = pixels[i - 3] if i >= 3 else 0
                    b = previous[i]
                    pred = a
                    if fil == 3:
                        pred = (a + b) // 2
                    elif fil == 4:
                        c = previous[i - 3] if i >= 3 else 0
                        p = a + b - c
                        pred = min((a,b,c), key=lambda q: abs(p - q))
                    pixels[i] = (residual + pred) & 255
            else:
                same(fil, 0, "PNG row filter")
            previous = pixels
        for x, fill, k in blanks[row]:
            same(bytes(pixels[3*x:3*x+3]), fill, k + " raster card fill")
        for left, right, fill, key in bands[row]:
            ink[key] += sum(pixels[3*x:3*x+3] != fill for x in range(left, right))
    require(ink and all(v >= 15 for v in ink.values()), "raster node or ID annotation has no visible ink")
    return {"width": w, "height": h, "sampled_annotation_bands": len(ink), "sampled_cards": len(groups)}


def rendered_views(g, folder, graph_hash):
    """Check the six exports against the graph, independent of fonts and rasterizer."""
    templates = OUT / "visualization"
    html = folder / "map.html"
    page = Page(html.read_text("utf-8"))
    subset = {"search", "claim-filter", "dag-filter", "paper-filter", "status-filter", "participant-filter", "obligation-filter"}
    require(subset | {"network", "detail"} <= page.ids, "offline HTML missing a graph control or node details")
    expected_views = {"overview", "all", "ancestry", "bridges"}
    same(page.views, expected_views, "offline HTML view switches")
    same(parse(page.scripts["graph-data"]), g, "offline HTML embedded graph")
    for key, filename in (("script","viewer.js"), ("style","viewer.css")):
        same(page.scripts[key].strip(), (templates / filename).read_text("utf-8").strip(), "offline embedded " + filename)
    for href in page.hrefs:
        verify_href(templates / "map.html", href, page.ids)
    config = parse(page.scripts["map-config"])
    same(config["graph_sha256"], graph_hash, "HTML graph digest")
    ranks = depths(g)
    same(config["ranks"], ranks, "HTML supported dependency ranks")
    same(set(config["cards"]), set(ranks), "all interactive cards")
    sets = {"all": set(ranks), "ancestry": ancestry(g, config["default_ancestry"]),
            "overview": unique(config["overview"], "overview"), "bridges": unique(config["bridges"], "bridges")}
    require(sets["overview"] and sets["overview"] <= sets["all"] and len(sets["ancestry"]) > 1,
            "empty or unresolved overview or ancestry selection")
    visible_obligations = {i for i in sets["bridges"] if i.startswith("IK-OBL-")}
    visible_claims = {i for i in sets["bridges"] if i.startswith("IK-NODE-")}
    require(visible_obligations and visible_claims and all(any(e["from"] == q and e["to"] in visible_claims and
            e["kind"] == "proposed-bridge" for e in g["edges"]) for q in visible_obligations), "unbound bridge view")
    counts = {}
    for which in ("overview", "all", "ancestry", "bridges"):
        basename = "map" if which == "overview" else which
        root, counts[which] = svg_view(g, folder / (basename + ".svg"), which, sets[which], ranks, config, graph_hash)
        if which == "overview":
            png = png_samples(folder / "map.png", root, graph_hash, sha((folder / "map.svg").read_bytes()))
    return {"views": counts, "raster": png, "all_claim_annotations": len(g["claims"]),
            "working_local_page_links": len(page.hrefs)}


def views(g):
    folder = OUT / "visualization"
    html = folder / "map.html"
    graph_hash = sha((OUT / "knowledge_graph.json").read_bytes())
    display = rendered_views(g, folder, graph_hash)
    live = read(folder / "browser_receipt.json")
    same((live["result"], live["html_sha256"], live["graph_sha256"]), ("passed", sha(html.read_bytes()), graph_hash),
         "browser receipt and tested page bytes")
    same(live["page_errors"], [], "browser console errors")
    same(live["network_requests"], [], "browser external requests")
    same(live["view_counts"], display["views"], "live browser and static displayed counts")
    filters = {"claim-filter", "dag-filter", "paper-filter", "status-filter", "participant-filter", "obligation-filter"}
    same(set(live["tested_filters"]), filters, "six live browser filter results")
    for key, result in live["tested_filters"].items():
        val = result["value"]
        def matches(c):
            candidate = {"claim-filter": [c["claim_id"]], "dag-filter": c["existing_dag_ids"] +
                         ([c["canonical_package_custody"]] if c.get("canonical_package_custody") else []),
                         "paper-filter": [c["paper"]], "status-filter": [c["status"]],
                         "participant-filter": list(map(str, c["participant_counts"])), "obligation-filter": c["gap_ids"]}
            return val in candidate[key]
        ids = {c["new_graph_node_id"] for c in g["claims"] if matches(c)}
        same(result["nodes"], len(ids), f"browser filter {key}")
        same(result["edges"], sum(e["from"] in ids and e["to"] in ids for e in g["edges"]), f"{key} edges")
    return {**display, "browser_filters": len(live["tested_filters"])}


def documents():
    paths = [OUT / "README.md", OUT / "research_report.md", *sorted((OUT / "audit").rglob("*.md"))]
    # Markdown links outside fenced or inline code. URLs are bibliographic references, not replay prerequisites.
    total = 0
    for path in paths:
        body = path.read_text("utf-8-sig")
        require(body.strip(), f"empty document {path.name}")
        body = re.sub(r"```.*?```|`[^`\n]*`", "", body, flags=re.S)
        for found in re.finditer(r"\[[^]\n]*\]\((?:<([^>]+)>|([^\s)]+))(?:\s+[^)]*)?\)", body):
            target = found[1] or found[2]
            if not urlsplit(target).scheme:
                verify_href(path, target)
                total += 1
    return {"documents": len(paths), "local_markdown_links": total}


def controls(g):
    """Every negative must reach its designated invariant and diagnostics; exceptions from elsewhere do not count."""
    outcomes = []

    def rejects(label, expected, check):
        try:
            check()
        except Invalid as exc:
            require(expected in str(exc), f"{label}: unexpected rejection: {exc}")
            outcomes.append({"control": label, "result": "rejected", "matched_diagnostic": expected})
        else:
            raise Invalid(f"{label}: corrupt evidence passed validation")

    bad = dict(g["nodes"][0], band=True)
    n_spec = read(OUT / "graph.schema.json")["properties"]["nodes"]["items"]
    rejects("Boolean used as integer band", "expected integer", lambda: schema(bad, n_spec, "node"))
    bad = dict(g, nodes=g["nodes"] + [g["nodes"][0]])
    rejects("Duplicate node identity", "duplicate id", lambda: graphs(bad))
    edges = [dict(e) for e in g["edges"]]
    edges[0]["to"] = "IK-NODE-ABSENT"
    rejects("Dangling edge target", "missing endpoint", lambda: graphs(dict(g, edges=edges)))
    edges = [dict(e) for e in g["edges"]]
    citation = next(e for e in edges if e["kind"] == "cited-by")
    citation["proof_path"] = True
    rejects("Citation promoted to foundation", "cannot establish a proof", lambda: graphs(dict(g, edges=edges)))
    claims = [dict(c) for c in g["claims"]]
    incomplete = next(c for c in claims if c["status"] in INCOMPLETE)
    incomplete["gap_ids"] = []
    rejects("Open result loses its obligation", "missing obligation", lambda: graphs(dict(g, claims=claims)))
    bad = copy.deepcopy(g)
    claim = next(c for c in bad["claims"] if c["evidence_kind"] == "finite executable check")
    claim["status"] = "PROVED"
    node = next(n for n in bad["nodes"] if n["id"] == claim["new_graph_node_id"])
    node.update(kind="theorem", status="PROVED")
    rejects("Executable result promoted to theorem", "without a declaration or written proof", lambda: graphs(bad))
    falsified = dict(claim, source_statement="INVENTED_WORDS_AT_THIS_LOCATION")
    rejects("Fabricated primary excerpt", "quoted words absent", lambda: quotation(falsified))
    d = read(OUT / "source_manifest.json")["selected_declarations"][0]
    wrong = dict(d, name="WrongNamespace." + d["name"].split(".")[-1])
    rejects("Right Lean basename in wrong namespace", "no declaration named", lambda: declaration(wrong))
    rejects("Wrong file digest", "SHA-256", lambda: check_file(dict(path=d["path"], sha256="0"*64)))
    rust = read(OUT / "receipts/bound.json")
    edition = g["source_revision"]
    rejects("Execution recorded as the source edition", "audited source edition",
            lambda: replay_revision(dict(rust, source_revision=rust["execution_revision"]), edition, formal=False))
    rejects("Unavailable execution commit", "must name an available full Git commit",
            lambda: replay_revision(dict(rust, execution_revision="0"*40), edition, formal=False))
    path = LOCAL + "/rust/conflict_check.rs"
    wrong_inputs = {**rust["execution_inputs"], path: "0"*64}
    rejects("Rust bytes differ from the recorded execution commit", "execution bytes",
            lambda: replay_revision(dict(rust, execution_inputs=wrong_inputs), edition, formal=False))
    bad = copy.deepcopy(g)
    claim = next(c for c in bad["claims"] if c["verification_state"] == "fresh_pinned_kernel")
    claim["receipt_ids"] = ["IK-RCT-FORMAL-02"]
    rejects("Existing receipt from the wrong formal scope", "outside formal receipt scope", lambda: formal_receipts(bad))
    # A control with a two-node cycle, a self-loop and an outgoing edge tests the branch absent from this graph.
    edges = [("a", "b", "ab"), ("b", "a", "ba"), ("b", "b", "bb"), ("b", "c", "bc"), ("d", "d", "dd")]
    groups = [{"members": ["a","b"], "internal_edges": ["ab","ba","bb"]}, {"members":["d"],"internal_edges":["dd"]}]
    same(cycles("abcd", edges, groups, "control SCC"), 2, "positive cycle detection")
    groups[0]["internal_edges"].remove("bb")
    rejects("Hidden internal edge in a reported cycle", "control SCC", lambda: cycles("abcd", edges, groups, "control SCC"))
    where = OUT / "visualization/map.svg"
    doc = ET.parse(where).getroot()
    cfg = parse(Page((where.parent / "map.html").read_text("utf-8")).scripts["map-config"])
    gh = sha((OUT / "knowledge_graph.json").read_bytes())
    def visual(tree):
        return svg_view(g, where, "overview", set(cfg["overview"]), depths(g), cfg, gh, doc=tree)
    damaged = copy.deepcopy(doc)
    path = next(e for e in damaged.iter() if e.get("data-edge"))
    path.attrib.pop("data-edge")
    rejects("Visible edge omitted while metadata remains intact", "displayed edge set", lambda: visual(damaged))
    damaged = copy.deepcopy(doc)
    node = next(e for e in damaged.iter() if (e.get("data-node") or "").startswith("IK-NODE-"))
    wire = next(e for e in node.findall("{*}text") if (e.text or "").startswith("IK-CLM-"))
    wire.text = "IK-CLM-9999"
    rejects("Wrong visible claim ID with intact embedded graph", "interactive node labels", lambda: visual(damaged))
    damaged = copy.deepcopy(doc)
    meta = damaged.find("{*}metadata")
    meta.text = json.dumps(dict(parse(meta.text), graph_sha256="f"*64))
    rejects("SVG from a different graph", "graph digest", lambda: visual(damaged))
    return {"positive_cycle_fixture": {"cyclic_components": 2, "internal_edges": 4},
            "rejected": len(outcomes), "negative_controls": outcomes}


def report():
    graph_path = OUT / "knowledge_graph.json"
    g = read(graph_path)
    sections = {}
    todo = [("graph_schema", lambda: schema(g, read(OUT / "graph.schema.json")) or {"version": g["schema_version"]}),
            ("graph", lambda: graphs(g)), ("ledgers", lambda: ledgers(g)), ("source_custody", lambda: sources(g)),
            ("archive", lambda: archive(g)), ("receipt_scope", lambda: receipts(g)),
            ("display", lambda: views(g)), ("documents", documents), ("mutation_controls", lambda: controls(g))]
    for name, check in todo:
        try:
            sections[name] = check()
        except (Invalid, KeyError, OSError, ValueError, ET.ParseError) as e:
            raise Invalid(f"{name}: {e}") from e
    # Raw hashes also bind the report to the code and final standalone deliverables. Exclude the report itself.
    outputs = {}
    for path in sorted(OUT.rglob("*")):
        if not path.is_file() or path == OUT / "validation_report.json" or "__pycache__" in path.parts:
            continue
        outputs[path.relative_to(OUT).as_posix()] = sha(path.read_bytes())
    return {"schema_version": "1.0", "result": "PASS", "working_revision": g["source_revision"],
            "command": "python -B experiments/institutional_knowledge_transfer/python/validate.py",
            "scope": "Independent structural, local source and recorded evidence checks. "
                     "The formal and browser receipts identify their own executions. "
                     "This validator does not invoke Lean, Rust, Node or a browser.",
            "checks": sections, "output_sha256": outputs}


def published_bundle():
    """Check the published report and its manifest digests without reading later working-tree bytes."""
    study = RECORDED_TRANSFER.as_posix()
    report_blob = git_blob(PUBLISHED, study + "/validation_report.json")
    manifest_blob = git_blob(PUBLISHED, study + "/source_manifest.json")
    require(report_blob is not None and manifest_blob is not None, "published bundle is not in this clone")
    saved = parse(report_blob)
    manifest = parse(manifest_blob)
    require(saved.get("result") == "PASS", "published validation report did not pass")
    same(saved.get("working_revision"), BASE, "published working revision")
    checked = 0
    for row in manifest["file_hashes"]:
        found = resolve_at(BASE, row["path"], row["sha256"])
        if not accepts(found):
            found = resolve_at(PUBLISHED, row["path"], row["sha256"])
        require(accepts(found), f"published digest unresolved: {row['path']} ({found['status']})")
        checked += 1
    counts = saved["checks"]["graph"]
    print(f"PASS published {PUBLISHED[:12]} {counts['claims']} claims, {counts['nodes']} nodes, "
          f"{counts['edges']} edges, {checked} manifest digests")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true", help="write the successful report after all checks")
    parser.add_argument("--mode", choices=("workspace", "published", "current"), default="workspace",
                        help="workspace checks this tree; published checks 4562c299; current reports drift")
    parser.add_argument("--revision", default="HEAD", help="Revision audited by --mode current")
    args = parser.parse_args()
    if args.mode == "current":
        require(not args.record, "current mode does not write an edition report")
        from current_audit import current_report
        print(json.dumps(current_report(args.revision), indent=2))
        return 0
    if args.mode == "published":
        require(not args.record, "published mode does not write a new edition report")
        return published_bundle()
    path = OUT / "validation_report.json"
    try:
        result = report()
        if args.record:
            text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
            temp = path.with_suffix(".json.tmp")
            try:
                temp.write_text(text, encoding="utf-8", newline="\n")
                temp.replace(path)
            finally:
                temp.unlink(missing_ok=True)
        else:
            saved = read(path)
            require(saved == result, "recorded validation report differs from current artifact checks; replay --record")
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as problem:
        print("FAIL", str(problem), file=sys.stderr)
        return 1
    count = result["checks"]["graph"]
    print(f"PASS {count['claims']} claims, {count['nodes']} nodes, {count['edges']} edges, "
          f"{result['checks']['mutation_controls']['rejected']} rejected controls")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
