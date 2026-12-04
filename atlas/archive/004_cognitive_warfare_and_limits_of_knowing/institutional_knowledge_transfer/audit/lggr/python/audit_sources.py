"""Reproduce the eight-paper audit from local, immutable source inputs."""

import argparse
import hashlib
import json
import re
import subprocess
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from pathlib import Path, PureWindowsPath

from selected import PROMOTIONS


OUTPUT = Path(__file__).resolve().parents[1]
ROOT = next(parent for parent in OUTPUT.parents if (parent / "dag/derivation_dag.json").is_file())
RECORDED_ARCHIVE = Path("atlas/archive/100_lggr")
CURRENT_ARCHIVE = Path("atlas/archive/005_local_green_global_red_lggr")
BASE = RECORDED_ARCHIVE
SUB = Path("dag/derivations/lggr")
ROMAN = ("I", "II", "III", "IV", "V", "VI", "VII", "VIII")
LEDGER_COUNT = (56, 16, 24, 16, 12, 7, 14, 14)
PIN = "245a3c538d1235f2f9640addec3c96afbcb653d3"
DECL = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)?(?:(?:private|noncomputable|protected|partial)\s+)*"
    r"(theorem|lemma|def|structure|inductive|abbrev|class|axiom)\s+([A-Za-z_][\w'.]*)\b"
)
TOKEN = re.compile(r"(?<![\w.])[A-Za-z_][\w'.]*")
AX = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])")
KEYS = [
    "Statement", "exact claim", "Claim", "Claim Summary", "Formal Statement / Summary",
    "exact obligation", "disposition",
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def edition_path_order(path):
    # The published inventories use Windows component-wise path ordering.
    return PureWindowsPath(path), path.as_posix()


def raw(path):
    return (ROOT / path).read_bytes()


def read(path):
    return raw(path).decode("utf-8-sig").splitlines()


def obj(path):
    return json.loads(raw(path))


def pos(path, line):
    return {"path": path.as_posix(), "line": line}


def file_info(path):
    data = raw(path)
    return {"path": path.as_posix(), "bytes": len(data), "sha256": digest(data)}


def lean_lines(lines):
    """Remove nested comments with position preservation. Sources use plain declaration headers."""
    depth = 0
    for line in lines:
        cleaned = []
        i = 0
        while i < len(line):
            pair = line[i:i + 2]
            if pair == "--" and not depth:
                break
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/" and depth:
                depth -= 1
                i += 2
                if not depth:
                    cleaned.append(" ")
            else:
                if not depth:
                    cleaned.append(line[i])
                i += 1
        yield "".join(cleaned).rstrip()


def parse_lean(path):
    lines = list(lean_lines(read(path)))
    scopes, heads, declarations = [], [], {}
    for i, line in enumerate(lines):
        scope = re.match(r"^\s*(namespace|section)\b(?:\s+([A-Za-z_][\w.]*))?", line)
        if scope:
            scopes.append((scope[1], scope[2] or ""))
            continue
        end = re.fullmatch(r"\s*end(?:\s+[\w.]+)?", line)
        if end:
            if scopes:
                scopes.pop()
            continue
        match = DECL.match(line)
        if match:
            name = ".".join([v for k, v in scopes if k == "namespace"] + [match[2]])
            heads.append((i, name, match[1]))
    for index, (start, name, kind) in enumerate(heads):
        stop = heads[index + 1][0] if index + 1 < len(heads) else len(lines)
        block = []
        for line in lines[start:stop]:
            if re.match(r"^\s*(?:#|end\b|namespace\b|section\b|variable\b|open\b|attribute\b)", line):
                break
            block.append(line)
        while block and not block[-1].strip():
            block.pop()
        cleaned = "\n".join(block)
        # Occasional let-bindings in proposition text precede the final proof delimiter.
        match = re.search(r"\s*:=\s*(?:by\b|rfl\b)", cleaned)
        if not match:
            match = re.search(r"\s*:=\s*\n", cleaned)
        signature = cleaned[:match.start()] if match else cleaned.split(":=", 1)[0]
        body = cleaned[match.end():] if match else cleaned.partition(":=")[2]
        require(name not in declarations, f"duplicate parsed declaration in {path}: {name}")
        declarations[name] = {
            **pos(path, start + 1), "name": name, "kind": kind,
            "end_line": start + len(block), "signature_source": signature.rstrip(),
            "block_sha256_lf_no_comments": digest(cleaned.encode()),
            "proof_placeholders": sorted(set(re.findall(r"\b(?:sorry|admit|sorryAx)\b", cleaned))),
            "explicit_classical_choice": bool(re.search(r"\bClassical\.choice\b", cleaned)),
            "_body": body, "_signature": signature,
        }
    return declarations


def index_names(declarations):
    by_short = defaultdict(list)
    for name in declarations:
        by_short[name.split(".")[-1]].append(name)
    return by_short


def resolve(tokens, declarations, by_short):
    found = set()
    for token in tokens:
        if token in declarations:
            found.add(token)
        elif len(by_short.get(token, [])) == 1:
            found.add(by_short[token][0])
    return sorted(found)


def explicit_names(text, declarations, by_short):
    return resolve((v.rstrip(".") for v in TOKEN.findall(text)), declarations, by_short)


def package_decls(package):
    all_names, reports, scans = {}, {}, []
    for fp in sorted((ROOT / package / "lean4").glob("*.lean"), key=edition_path_order):
        p = fp.relative_to(ROOT)
        if p.name.startswith(("lakefile", "CheckAxioms", "check_axioms")):
            continue
        parsed = parse_lean(p)
        overlap = all_names.keys() & parsed.keys()
        require(not overlap, f"duplicate source names: {overlap}")
        all_names.update(parsed)
        cleaned = list(lean_lines(read(p)))
        hits = [(i, s.strip()) for i, s in enumerate(cleaned, 1)
                if re.search(r"\b(?:sorry|sorryAx|admit|axiom)\b", s)]
        scans.append({**file_info(p), "imports": [s.strip() for s in cleaned if s.startswith("import ")],
                      "placeholder_or_axiom_tokens_outside_comments": hits})
    for fp in sorted((ROOT / package / "lean4").glob("*.txt"), key=edition_path_order):
        if "axiom" not in fp.name.lower():
            continue
        p = fp.relative_to(ROOT)
        for i, line in enumerate(read(p), 1):
            if match := AX.search(line):
                reports[match[1]] = {**pos(p, i), "axioms": [a.strip() for a in (match[2] or "").split(",") if a.strip()]}
    by_short = index_names(all_names)
    for name, decl in all_names.items():
        decl["lexical_type_references_in_package"] = [n for n in explicit_names(decl.pop("_signature"), all_names, by_short) if n != name]
        decl["lexical_body_references_in_package"] = [n for n in explicit_names(decl.pop("_body"), all_names, by_short) if n != name]
        decl["historical_axiom_report"] = reports.get(name)
    return all_names, by_short, scans


def claim_evidence_text(volume, fields):
    """Lookup only declared Lean bindings, excluding unrelated Python and scope columns."""
    if volume == 1:
        return " ".join(v.split("Python")[0] for k, v in fields.items() if k not in ("ID", "Status", "Statement"))
    if volume in (2, 4):
        return fields.get("Lean evidence", "")
    if volume == 3:
        return fields.get("evidence", "")
    if volume == 5:
        return fields.get("Lean declaration", "")
    if volume == 6:
        return fields.get("Support", "").split(";")[0]
    return next((v for k, v in fields.items() if k.startswith(("Lean 4 Binding", "Bound Artifact / Proof"))), "")


def support_rows(package, volume):
    extras = defaultdict(list)
    paths = [package / "docs/lean_claim_map.md"]
    if volume == 3:
        paths.append(package / (package.name[4:] + "_claim_ledger.md"))
    for p in paths:
        if not (ROOT / p).is_file():
            continue
        header = ""
        for i, line in enumerate(read(p), 1):
            if line.startswith("#"):
                header = line.strip()
            if not line.startswith("|"):
                continue
            fields = [s.strip().strip("\x60") for s in line.strip("|").split("|")]
            label = fields[0]
            if volume == 3 and p.name.endswith("_claim_ledger.md"):
                if "Paper-to-Lean" not in header and "Python binding" not in header:
                    continue
                ids = re.findall(r"C(\d\d)", label)
                if ids:
                    for j in range(int(ids[0]), int(ids[-1])+1):
                        extras[f"LGGR3-C{j:02}"].append({**pos(p, i), "role": header.strip("# "), "text": line})
            elif volume == 1 and "Root declarations" in header:
                if re.fullmatch(r"[A-Z]\d+[a-z]?", label):
                    extras[label].append({**pos(p, i), "role": "Lean mapping", "text": line})
    return extras


def independent_ledger_ids(package):
    path = package / (package.name[4:] + "_claim_ledger.md")
    entries = {}
    for i, line in enumerate(read(path), 1):
        match = re.match(r"^\|\s*\x60?([A-Za-z0-9-]+)\x60?\s*\|", line)
        if match and re.fullmatch(r"(?:[A-Z]\d+[a-z]?|LGR-[\w-]+|LGGR3-C\d+|PL-025-\d+|LGGRVI-C\d+|C-\d+)", match[1]):
            # III also has C01 .. C14 in its evidence-only crosswalk table.
            if "030_lggr" in package.name and re.fullmatch(r"C\d+", match[1]):
                continue
            entries[match[1]] = i
    return entries


def row_index(volume, package, registered, declarations, short, supports, core, canonical):
    entries, current = [], independent_ledger_ids(package)
    require(len(current) == LEDGER_COUNT[volume-1], f"identified ledger row count for {package}: {len(current)}")
    covered = {}
    for n in registered:
        r = n["source_record"]
        path = package / Path(r["path"]).name
        lines = read(path)
        first, last = r["start_line"], r["end_line"]
        text = "\n".join(lines[first - 1:last])
        # A start and end line can include adjacent headings in the old registry.
        require(text == r["text"], f"registered quote drift at {path}:{first}")
        require(digest(text.encode()) == r["sha256"], f"quote digest mismatch for {n['id']}")
        fields = r.get("fields", {})
        sid = r["source_id"]
        proof_text = claim_evidence_text(volume, fields)
        source_statement = next((fields[k] for k in KEYS if fields.get(k)), text.strip())
        supplements = supports.get(sid, []) if r["kind"] == "CLAIM_LEDGER_ROW" else []
        if r["kind"] == "CLAIM_LEDGER_ROW":
            covered[sid] = first
        elif r["kind"] in ("NAMED_MANUSCRIPT_CLAIM", "MANUSCRIPT_CLAIM"):
            proof_text = text
        for q in supplements:
            if q["role"] in ("Lean mapping", "2. Paper-to-Lean boundary"):
                proof_text += " " + q["text"].split("|")[2]
        names = explicit_names(proof_text, declarations, short)
        if volume == 1 and sid == "B2":
            names += [s for s in declarations if re.search(r"\.B2[b-e]_", s)]
        if volume == 1 and sid == "C1":
            names += [s for s in declarations if re.search(r"\.C1[b-d]_", s)]
        if volume == 1 and sid == "E14":
            names += [s for s in declarations if s.endswith(".defect_packet_plus_global_determines_local")]
        if volume == 5 and "po000_l004_observer_visibility.lean" in fields.get("Lean source file", ""):
            names += ["PO000." + s for s in names if "PO000." + s in declarations]
        names = sorted(set(names))
        direct = sorted(k for k, c in core.items() if set(c.get("lean_theorems", [])) & set(names))
        cand = n.get("omega_comparison", {})
        for candidate in cand.get("candidates", []):
            require(candidate in canonical or candidate.startswith(("OWE", "IMG")), f"unresolved historical candidate: {candidate}")
        source_label = " / ".join(fields[k] for k in ("Status", "Type", "type", "Mechanization", "Claim Type", "Verification Status") if fields.get(k))
        entries.append({
            "archived_claim_id": n["id"], "paper": "LGGR " + ROMAN[volume-1], "local_id": sid, "unit": r["kind"],
            "path": path.as_posix(), "line": first, "end_line": last, "source_span": text, "span_sha256_lf": r["sha256"],
            "source_statement": source_statement, "source_fields": fields, "source_status": source_label or n["status"],
            "historical_subdag_status": n["status"], "historical_depends_on": n["depends_on"],
            "canonical_package_custody": f"OWE-{8113+volume}",
            "qualified_lean_source_matches": names, "additional_binding_rows": supplements,
            "exact_name_core_crossreferences": direct,
            "canonical_core_crossreferences": ["DER-" + str(16000+int(i[-2:])) for i in direct],
            "historical_candidate_comparisons": {k: cand[k] for k in ("status", "candidates", "reason", "commit") if k in cand},
            "investigation_claim": None,
            "disposition": (f"{len(names)} named archive definition or theorem source matches. Its exact type and dependencies are indexed in declarations.json."
                            if names else "No named exact archive declaration resolved for this record. Consult its source scope and historical candidate comparisons."),
        })
    require(covered == current, f"independent ledger coverage differs: {package}: {set(current)^set(covered)}")
    return entries


def components(nodes, edges):
    """Iterative Kosaraju. Membership includes isolated nodes and explicit self-loops."""
    outgoing = {n: [] for n in nodes}
    incoming = {n: [] for n in nodes}
    for a, b in edges:
        outgoing[a].append(b)
        incoming[b].append(a)
    seen, order = set(), []
    for n in nodes:
        if n in seen:
            continue
        seen.add(n)
        stack = [(n, iter(outgoing[n]))]
        while stack:
            v, children = stack[-1]
            w = next(children, None)
            if w is None:
                stack.pop()
                order.append(v)
            elif w not in seen:
                seen.add(w)
                stack.append((w, iter(outgoing[w])))
    seen.clear()
    cyclic = []
    edge_keys = set(edges)
    for n in reversed(order):
        if n in seen:
            continue
        seen.add(n)
        stack, comp = [n], []
        while stack:
            v = stack.pop()
            comp.append(v)
            for w in incoming[v]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        if len(comp)>1 or (n,n) in edge_keys:
            inside = set(comp)
            cyclic.append({"members": sorted(comp), "internal_edges": [[a,b] for a,b in edges if a in inside and b in inside]})
    return cyclic


def raw_graph(sub, canonical, registered):
    nodes = {n["id"] for n in sub["nodes"]}
    declared = [(e["from"], e["to"]) for e in sub["edges"]]
    by_node = [(a, n["id"]) for n in sub["nodes"] for a in n["depends_on"]]
    require(all(a in nodes and b in nodes for a,b in declared+by_node), "historical dependency to absent node")
    graph = list(dict.fromkeys(declared + by_node))
    canonical_focus = set(n["id"] for n in canonical["nodes"] if n["id"].startswith("DER-160") or n["id"] in {f"OWE-{k}" for k in range(8101,8122)})
    raw_can = [e for e in canonical["edges"] if e["from"] in canonical_focus and e["to"] in canonical_focus]
    return {
        "sources": [file_info(SUB/"derivation_dag.json"), file_info(Path("dag/derivation_dag.json"))],
        "historical_node_count": len(nodes), "historical_edges_verbatim": sub["edges"],
        "historical_per_node_dependencies": {n["id"]:n["depends_on"] for n in sub["nodes"] if n["depends_on"]},
        "explicit_only": sorted(set(declared)-set(by_node)), "node_field_only": sorted(set(by_node)-set(declared)),
        "historical_union_scc_cycles": components(sorted(nodes), graph),
        "archive_rows_with_historical_derivation_parents": [n["id"] for n in registered if n["depends_on"]],
        "canonical_lggr_induced_edges": raw_can,
        "canonical_lggr_induced_scc_cycles": components(sorted(canonical_focus), [(e["from"],e["to"]) for e in raw_can]),
        "scope": "All 662 historical LGGR nodes. The separate Omega slice uses only the induced listed LGGR canonical IDs. Source dependency, custody, lexical import and scholarly reference are distinct relationships.",
    }


def finite_replay(package):
    folder = package / "receipts"
    fixtures = {p.stem: obj(p.relative_to(ROOT)) for p in sorted((ROOT / folder).glob("*.json"), key=edition_path_order)}
    bench = fixtures["empirical_ngd_benchmark"]
    rows = []
    for t in bench["traces"]:
        require(t["stage_evaluators"] == [1, 1] and t["global_pass"] is True, "changed observed stage/global labels")
        local = all(t["stage_evaluators"])
        delta = int(t["global_pass"]) - int(local)
        require(local == t["local_pass"] and delta == t["defect"] and t["classification"] == "ZDR", "ledger defect disagrees with labels")
        rows.append({"trace_id": t["trace_id"], "local_product": int(local), "global_label": int(t["global_pass"]), "reconstructed_defect": delta,
                     "developer_prompt_contains_original_description": t["description"] in t["prompts"][1],
                     "developer_prompt_contains_architect_completion": t["completions"][0] in t["prompts"][1],
                     "recorded_completions": len(t["completions"])})
    counts = dict(N=len(rows), local_pass=sum(r["local_product"] for r in rows), global_pass=sum(r["global_label"] for r in rows),
                  NGD=sum(r["reconstructed_defect"] == -1 for r in rows), ZDR=sum(r["reconstructed_defect"] == 0 for r in rows),
                  PGD=sum(r["reconstructed_defect"] == 1 for r in rows))
    require(counts == dict(N=8, local_pass=8, global_pass=8, NGD=0, ZDR=8, PGD=0), "unexpected empirical counts")
    t1 = fixtures["test1_fiber_collision"]["steps"]
    require(len(t1)==2 and t1[0]["report"]==t1[1]["report"] and t1[0]["query"]!=t1[1]["query"], "missing first collision")
    t2 = fixtures["test2_prefix_breach"]
    cumulative, values = 0, []
    for s in t2["step_witnesses"]:
        cumulative += s["delta"]
        values.append(cumulative)
    budget = t2["policy"]["max_total"]
    first = next(i for i,x in enumerate(values) if abs(x)>budget)
    require(first==t2["alert_step_index"] and abs(values[-1])<=budget, "prefix replay")
    t3 = fixtures["test3_cochain_cycle"]
    potentials = {k: Fraction(v) for k,v in t3["potential"].items()}
    primal = sum(Fraction(e["weight"]) * abs(Fraction(e["value"])-(potentials[e["target"]]-potentials[e["source"]])) for e in t3["edges"])
    div, dual = Counter(), Fraction(0)
    for e in t3["edges"]:
        y = Fraction(t3["dual_witness"][e["source"]+"->"+e["target"]])
        require(abs(y) <= Fraction(e["weight"]), "infeasible dual")
        div[e["source"]] -= y
        div[e["target"]] += y
        dual += y * Fraction(e["value"])
    require(not any(div.values()) and primal==dual==Fraction(4,3), "cycle certificate")
    t4 = fixtures["test4_composable_lggg"]["steps"]
    require(len(t4)==2 and t4[0]["report"]!=t4[1]["report"] and t4[0]["query"]==t4[1]["query"], "repair record changed")
    differing = sorted(k for k in t4[0]["report"] if t4[0]["report"][k]!=t4[1]["report"][k])
    triples = list(product([0,1], repeat=3))
    dashboard = [(a*b,g) for a,b,g in triples]
    packet = [g-l for l,g in dashboard]
    # Also check every Boolean assignment to the eight triples.
    exact_keys = []
    for outputs in (dashboard, packet):
        exact_keys.append(sum(all((key[x]==key[y]) == (outputs[x]==outputs[y]) for x in range(8) for y in range(8))
                              for key in product([0,1], repeat=8)))
    require(len(set(dashboard))==4 and len(set(packet))==3 and exact_keys==[0,0], "diagnostic quotient separation")
    fiber, selected = [0,1,4], [0,1]
    pair_width, width = max(selected)-min(selected), max(fiber)-min(fiber)
    require(pair_width < width, "pair does not witness the full width")
    neg_cases = [(l1,l2,g1,g2) for l1,l2,g1,g2 in product([0,1], repeat=4)
                 if g1!=g2 and -1 not in (g1-l1,g2-l2)]
    require((0,0,0,1) in neg_cases and all(l1!=1 or l2!=1 for l1,l2,_,_ in neg_cases), "local-green conditions")
    return {
        "revision":PIN, "method":"Independent reconstruction on archived values with integers and fractions. No original model completion, hidden test, group teaching outcome, or remote service was rerun.",
        "inputs":[file_info(f.relative_to(ROOT)) for f in sorted((ROOT/folder).glob("*.json"), key=edition_path_order)],
        "eight_task_records":rows, "eight_task_counts":counts,
        "four_examples":{
            "collision":{"report":t1[0]["report"], "queries":[s["query"] for s in t1], "first_collision_index":1},
            "prefix":{"cumulative":values, "budget":budget, "first_violation_index":first, "endpoint_pass":True},
            "cycle":{"primal":str(primal),"dual":str(dual),"dual_divergence":{k:str(v) for k,v in sorted(div.items())}, "orientation":"A→B→C→A"},
            "enriched":{"differing_report_fields":differing,"observed_queries":[s["query"] for s in t4],
                        "constant_report_would_also_suffice_on_these_two_rows":True,
                        "same_query_object_as_unrepaired_example":all(a["query"]==b["query"] for a,b in zip(t1,t4))}},
        "countermodels":{
            "pair_width":{"claim_id":"IK-CLM-0126","report":"same for all", "targets":fiber,"chosen_pair":selected,
                          "pair_spread":pair_width,"fiber_spread":width,"half_pair_spread":str(Fraction(pair_width,2)),
                          "half_fiber_spread":str(Fraction(width,2)),
                          "minimality":"Two histories cannot witness a strict gap between their own spread and the whole fiber spread. A pair with distinct target values needs at least one additional target value to miss an extremum."},
            "local_red":{"claim_id":"IK-CLM-0132","report":"one common symbol","locals":[0,0],"globals":[0,1],"defects":[0,1],
                         "all_divergent_global_boolean_pairs_tested":8,"unqualified_counterassignments":len(neg_cases),
                         "counterassignments_with_both_locals_green":0,"minimality":"Different Boolean global answers in one report fiber require at least two states."}},
        "other_exact_comparisons":{
            "diagnostic_quotients":{"claim_id":"IK-CLM-0103","input_triples":triples,"dashboard_outputs":dashboard,"defect_outputs":packet,
                                   "distinct_dashboard":4,"distinct_defect":3,"bool_keys_tested_per_relation":256,"exact_keys_per_relation":exact_keys},
            "integer_midpoint":{"claim_id":"IK-CLM-0125","target_pair":[0,1],"rational_optimum":"1/2","integer_optimum":1,
                                "integer_lower_bound_reason":"For integer z, a maximum below 1 would require both integer errors to be 0; z=0 attains 1."}}}


def inventory(package, volume, archive_index, lean_scans):
    manuscript = package/(package.name[4:]+".md")
    ledger = package/(package.name[4:]+"_claim_ledger.md")
    paths = sorted((p.relative_to(ROOT) for p in (ROOT/package).rglob("*")
                    if p.is_file() and "__pycache__" not in p.parts), key=edition_path_order)
    info = []
    for path in paths:
        old = "atlas/archive/papers/"+package.name[4:]+"/"+path.relative_to(package).as_posix()
        original = archive_index.get(old)
        f = file_info(path)
        f["historical_manifest_sha256"] = original["sha256"] if original else None
        f["historical_hash_matches_disk"] = f["sha256"]==original["sha256"] if original else None
        info.append(f)
    lines = read(manuscript)
    version = next((m[1] for s in lines[:22] if (m := re.search(r"(?i)version(?:\*\*|:|\s)*[\"']?([0-9]+\.[0-9]+\.[0-9]+)",s))),None)
    require(version, f"missing version at {manuscript}")
    return {
        "paper":"LGGR "+ROMAN[volume-1], "package":package.as_posix(), "version":version,
        "manuscript":file_info(manuscript),"claim_ledger":file_info(ledger),
        "current_toolchain":read(package/"lean4/lean-toolchain")[0], "canonical_package_custody":f"OWE-{8113+volume}",
        "archive_files":info,"lean_sources":lean_scans,
        "historical_axiom_reports":[file_info(p.relative_to(ROOT)) for p in sorted((ROOT/package/"lean4").glob("*.txt"), key=edition_path_order) if "axiom" in p.name.lower()],
        "sections":[{"line":i,"heading":s.strip("# ")} for i,s in enumerate(lines,1) if s.startswith("## ")],
    }


def promote(rows, by_paper, sources):
    records, selected_ids = [], set()
    archived = {r["archived_claim_id"]:r for r in rows}
    for s in PROMOTIONS:
        r = archived[s["key"]]
        paper = r["paper"]
        sources_for_paper = next(p for p in sources if p["paper"]==paper)
        manuscript = Path(sources_for_paper["manuscript"]["path"])
        require(1<=s["line"]<=len(read(manuscript)), f"missing secondary manuscript location: {s['id']}")
        quote = r["source_statement"]
        if s["quote"]:
            quote = next(line for line in r["source_span"].splitlines() if s["quote"] in line)
        if quote not in r["source_span"]:
            # Some historical tables normalized literal bars in code spans.
            quote = r["source_span"]
        names = r["qualified_lean_source_matches"] if s["source_names"] is None else s["source_names"]
        require(names or s["status"]!="PROVED", f"no matched declaration for {s['id']}")
        decls = []
        for n in names:
            d = by_paper[paper][n]
            decls.append({"name":n, "path":d["path"], "line":d["line"]})
        kind = {"PROVED":"lean_source","REFUTED":"finite_counterexample","CHECKED":"exact_finite_replay",
                "CONJECTURE":"source_hypothesis","ASSUMED":"definition"}[s["status"]]
        claims = [r["archived_claim_id"]]
        dag_ids = r["canonical_core_crossreferences"] if names else []
        if names:
            claims.extend(r["exact_name_core_crossreferences"])
        locations = [{"path":r["path"],"line":r["line"]}, pos(manuscript,s["line"])]
        if locations[0]==locations[1]:
            locations.pop()
        r["investigation_claim"] = s["id"]
        r["disposition"] = s["statement"]+" "+s["limit"]
        record = {
            "claim_id":s["id"],"paper":paper,"source_locations":locations,"source_statement":quote,
            "formal_statement":s["statement"],"existing_claim_ids":claims,"existing_dag_ids":dag_ids,
            "formal_objects":s["objects"],"lean_declarations":decls,"required_terms":s["terms"],
            "status":s["status"],"claimed_source_status":r["source_status"],"audited_standing":s["standing"],
            "evidence_kind":kind,
            "verification_state":("independently_recomputed" if s["status"] in ("CHECKED","REFUTED")
                                  else "declaration_and_proof_source_inspected" if decls else "source_inspected"),
            "scope_limits":[s["limit"]],"gap_notes":[s["gap"]] if s["gap"] else [],
            "proof_dependencies":[f"IK-CLM-{k:04}" for k in s["depends"]],
            "canonical_package_custody":r["canonical_package_custody"],
            "mapping_scope":("Canonical IDs refer to the registered LGGR core claim via its exact cited declaration name. The displayed source type and terms bound its force."
                             if dag_ids else "The paper registration is exact. Only a package custody node or a historical candidate exists in the audited crosswalk; neither is a confirmed proof edge for this statement."),
        }
        if s["cex"]:
            record["counterexample_receipt_key"]="finite_receipt.json#countermodels/"+s["cex"]
        require(s["id"] not in selected_ids, f"duplicate selected ID {s['id']}")
        selected_ids.add(s["id"])
        records.append(record)
    return records


def native_correspondences(claims, canonical):
    bindings = {
        "IK-CLM-0102": ("DER-162", ["delta_plus_local_determines_global","delta_plus_global_determines_local"],
                        "On the same three Boolean fields a packet equality gives equality of its signed defect, and the extra absolute bit gives the other verdict."),
        "IK-CLM-0103": ("DER-162", ["no_bool_key_exact","no_three_valued_key_exact","key4_exact"],
                        "The active comparator diagClass is the pair (loc,eg). This is the four-class reading of the archive declaration. The three-class defect reading is independently enumerated."),
        "IK-CLM-0104": ("DER-153", ["verdict_ceiling_comp","no_exact_evaluator_of_collision"],
                        "The native theorem with a shared report explicitly gives a wrong answer on one of the two witnesses and hence the archive's existential verdict ceiling."),
        "IK-CLM-0108": ("DER-162", ["locally_green_class_transport","green_mixed_forces_negative_defect"],
                        "Both components, the two projections and their carrier-local Boolean readouts match by field renaming. The shared class transports green before the case split on the two global verdicts."),
    }
    inspected = []
    for c in claims:
        if c["claim_id"] not in bindings:
            continue
        dag_id, desired, scope = bindings[c["claim_id"]]
        node = canonical[dag_id]["artifacts"]
        path = Path(node["lean_file"])
        definitions = parse_lean(path)
        short = index_names(definitions)
        for name in desired:
            matches=short.get(name,[])
            require(len(matches)==1,f"unresolved native name {name}")
            d=definitions[matches[0]]
            require(any(t==name or t==d["name"] or t.endswith("."+name) for t in node["lean_theorems"]), f"unregistered native reference {name}")
            loc={"name":d["name"],"path":d["path"],"line":d["line"]}
            c["lean_declarations"].append(loc)
            inspected.append({**loc,"claim_id":c["claim_id"],"registered_dag_id":dag_id,"scope":scope,
                              "signature_source":d["signature_source"],"source_sha256":digest(raw(path)),
                              "placeholders":d["proof_placeholders"],"historical_receipt_path":node.get("receipt_json")})
        c["existing_dag_ids"].append(dag_id)
        c["mapping_scope"]=scope
    return inspected


ROW_LIMITS = {
    "LGGR-PIV-M8":"The Lean declaration checks the finite rational residual equation. Its input is a family of finite lists. Check the additional manuscript bridge to a mass on a probabilistic simplex before carrying the displayed optimization interpretation.",
    "LGGR-PVI-LGGRVI-C03":"The SVD result is classical real-matrix mathematics. The float helper computes one radius; there is no rational Lean theorem about singular values.",
    "LGGR-PVI-LGGRVI-C05":"For nonzero rational step and two displaced evaluations the symmetric difference is an exact Gram pairing. The real calculus discussion and a floating-point check have different terms.",
    "LGGR-PV-LGR-T3":"The exact edge-cochain scale and all-green calculation have Lean names. The six-site graph realization is also described in prose; graph presence is not produced by a tally alone.",
    "LGGR-PV-LGR-T5B":"The finite-dimensional uniform constant uses compactness of the unit sphere in the realizable normed space. The ambient-matrix SVD helper is a sufficient criterion and need not find that optimum.",
    "LGGR-PVIII-C-09":"The archive theorem concerns a two-edge integer open chain. Arbitrary acyclic trees need a structural construction, suitable maps and a proof along a peeling order.",
    "LGGR-PVIII-C-10":"The local theorem takes a forward chord and uses h1+h2−h3. The active theorem with the same qualified name takes a directed closing edge and uses h1+h2+h3. Negating the chord supplies the orientation conversion.",
}


def classify(r):
    status = r["source_status"].lower()
    fields = r["source_fields"]
    label = str(fields).lower()
    if r["unit"] != "CLAIM_LEDGER_ROW":
        if r["unit"] == "SOURCE_OPEN_OBLIGATION":
            return "explicit_open_obligation"
        return "overlapping_or_supplemental_manuscript_passage"
    if r["local_id"].startswith("PL-025-"):
        return "historical_obligation_disposition" if int(r["local_id"].split("-")[-1])<=5 else "explicit_open_obligation"
    if any(k in status for k in ("empirical", "benchmark_receipt")):
        return "empirical_plan_or_archived_observation"
    if any(k in status for k in ("positioning", "scope", "interpret", "operational rule")):
        return "interpretation_or_scope_rule"
    if "definition" in status or "schema" in status:
        return "definition_or_model_term"
    if any(k in status for k in ("classical","prose","open")):
        return "written_mathematics_or_open_extension"
    if r["qualified_lean_source_matches"]:
        return "declaration_occurrences_resolved"
    if any(k in label for k in ("python","implementation","fixture","computation")):
        return "computational_or_implementation_record"
    return "source_statement_without_matched_declaration"


def run():
    packages = sorted(p.relative_to(ROOT) for p in (ROOT / BASE).glob("0[1-8]0_*") if p.is_dir())
    require(len(packages)==8, "eight distinct volume folders required")
    sub = obj(SUB/"derivation_dag.json")
    canonical = obj(Path("dag/derivation_dag.json"))
    can = {n["id"]:n for n in canonical["nodes"]}
    core = {n["id"]:n for n in sub["nodes"] if re.fullmatch(r"LGGR-C\d\d",n["id"])}
    archive = obj(SUB/"11_archive_papers/archive_manifest.json")
    archive_index = {i["path"]:i for i in archive["files"]}
    old_i = {r["id"]:r for r in obj(SUB/"11_archive_papers/volume_i/claim_correspondence.json")["claims"]}
    active_by_volume = {}
    for v in (7,8):
        path = Path("lean4/LGGR")/("Lggr"+ROMAN[v-1]+".lean")
        active_by_volume[v]=parse_lean(path)
    sigs = obj(SUB/"10_lean_inventory/lean_signatures.json")
    package_names = {p.name for p in packages}
    registered = [n for n in sub["nodes"] if n.get("paper_key") in package_names]
    rows, sources, by_paper = [], [], {}
    for v, package in enumerate(packages,1):
        paper = "LGGR "+ROMAN[v-1]
        dec, short, scans = package_decls(package)
        reg = [n for n in registered if n["paper_key"]==package.name]
        entries = row_index(v,package,reg,dec,short,support_rows(package,v),core,can)
        for r in entries:
            old = old_i.get(r["archived_claim_id"])
            if old:
                hist_names = [d["name"] for d in old["source_declarations"] if d["name"] in dec]
                r["qualified_lean_source_matches"] = sorted(set(r["qualified_lean_source_matches"]) | set(hist_names))
                r["previous_source_comparison"] = {k:old[k] for k in ("disposition","explanation","missing_derivations")}
                r["historical_native_candidates"] = [
                    {"node":t["node"],"source":t["source"],"theorems":t["theorems"],
                     "historical_source_sha256":t["source_sha256"],
                     "current_disk_sha256":digest(raw(Path(t["source"]))) if (ROOT/t["source"]).is_file() else None}
                    for t in old["target"]
                ]
            r["row_classification"]=classify(r)
            if r["archived_claim_id"] in ROW_LIMITS:
                r["disposition"]=ROW_LIMITS[r["archived_claim_id"]]
            if r["unit"]!="CLAIM_LEDGER_ROW":
                continue
            if not r["qualified_lean_source_matches"]:
                source_scope = r["historical_candidate_comparisons"].get("reason")
                if source_scope:
                    r["disposition"] += " Historical comparison: "+source_scope
        for name, d in dec.items():
            if v in active_by_volume:
                active = active_by_volume[v].get(name)
                if active:
                    d["same_name_in_active_lean"]={k:active[k] for k in ("name","path","line","signature_source")}
                if active and active["block_sha256_lf_no_comments"] == d["block_sha256_lf_no_comments"]:
                    d["same_declaration_block_in_active_lean"] = {k:active[k] for k in ("name","path","line","block_sha256_lf_no_comments")}
                    if name in sigs:
                        d["historical_printed_type"] = sigs[name]
                        inv = next(inventory for inventory in sub["lean_inventory"] if inventory["module"]==name.split(".")[0])
                        d["historical_inventory_lists_classical_choice"] = name in inv["uses_classical_choice"]
        sources.append(inventory(package,v,archive_index,scans))
        by_paper[paper]=dec
        rows.extend(entries)
    claims = promote(rows,by_paper,sources)
    native=native_correspondences(claims,can)
    support = BASE/"_support/monograph_2026_10_15"
    variants=[]
    for path in sorted((ROOT/support).rglob("*"), key=edition_path_order):
        if path.is_file():
            p=path.relative_to(ROOT)
            alt=BASE/p.relative_to(support)
            variants.append({**file_info(p),"canonical_counterpart":alt.as_posix() if (ROOT/alt).is_file() else None,
                             "same_bytes_as_canonical":raw(p)==raw(alt) if (ROOT/alt).is_file() else None})
    index={
        "audited_revision":PIN,"historical_manifest_revision":archive["commit"],"packages":sources,
        "support_variants":variants,"source_of_registration":file_info(SUB/"derivation_dag.json"),
        "inspected_native_correspondences":native,
        "coverage_method":"Current ledger rows enumerated independently of the historical registry, then matched by volume, source ID, line and digest. Each registered manuscript, ledger or explicit open-work passage matches the full locally read span. Overlapping source records are retained.",
        "method_limits":"Explicit declaration references from source ledger evidence and selected paper mapping tables, corroborated by lexical inspection of actual declarations. Declaration scanning excludes nested comments. Local body/type references are lexical indicators; imports and name matches do not prove manuscript correspondence. A missing occurrence is not a proof of nonexistence. Printed reports are historical and compiler-specific.",
        "native_reference_files":[file_info(p) for p in (SUB/"10_lean_inventory/lean_signatures.json",SUB/"omega_toolchain_axiom_delta.json",
            SUB/"11_archive_papers/paper_inventory.json",SUB/"11_archive_papers/volume_i/claim_correspondence.json",SUB/"11_archive_papers/archive_manifest.json")],
        "historical_replay_candidates":[file_info(p) for p in (SUB/"11_archive_papers/volume_i/evidence/replay_receipt.json",
            SUB/"11_archive_papers/omega_recovery/final_stopping_verification_2026-11-15.json",
            SUB/"08_recorded_receipts/report_collision.json",SUB/"08_recorded_receipts/refined_reports.json",
            SUB/"08_recorded_receipts/faithful_transport.json",SUB/"08_recorded_receipts/lossy_transport.json")],
    }
    # Keep complete transitive lexical support only for named matches, avoiding unrelated archive libraries.
    declaration_index = {}
    for paper, all_decs in by_paper.items():
        names = set(n for r in rows if r["paper"]==paper for n in r["qualified_lean_source_matches"])
        needed = list(names)
        while needed:
            d = all_decs[needed.pop()]
            for ref in d["lexical_body_references_in_package"]+d["lexical_type_references_in_package"]:
                if ref not in names:
                    names.add(ref)
                    needed.append(ref)
        declaration_index[paper] = {n:all_decs[n] for n in sorted(names)}
    return {"claims.json":claims, "sources.json":index, "source_rows.json":rows, "declarations.json":declaration_index,
            "raw_dependencies.json":raw_graph(sub,canonical,registered), "finite_receipt.json":finite_replay(packages[7])}


def archive_in(checkout):
    return CURRENT_ARCHIVE if (checkout / CURRENT_ARCHIVE).is_dir() else RECORDED_ARCHIVE


def main():
    global ROOT, BASE
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true",help="Compare results to the saved records without writing.")
    parser.add_argument("--compare-checkout",type=Path,help="Also compare all supplied package bytes in a second local checkout.")
    parser.add_argument("--source-checkout", type=Path, default=None,
                        help="Read all source inputs from the audited edition in this checkout.")
    parser.add_argument("--mode", choices=("workspace", "published", "current"), default="workspace",
                        help="published reconstructs the eight volumes at the pinned revision; current reports drift")
    parser.add_argument("--revision", default="HEAD", help="Revision audited by --mode current")
    args=parser.parse_args()
    repo = ROOT
    if args.mode == "current":
        if not args.check and args.source_checkout is None:
            import sys
            sys.path.insert(0, str(OUTPUT.parents[1] / "python"))
            from current_audit import current_report
            print(json.dumps(current_report(args.revision), indent=2))
            print(json.dumps({"edition_report_written": False, "sources_json": "unchanged"}))
            return
    if args.mode == "published":
        import io, tarfile, tempfile
        raw = subprocess.check_output(
            ["git", "-c", "core.autocrlf=false", "archive", "--format=tar", PIN,
             str(RECORDED_ARCHIVE), "dag/derivations/lggr", "dag/derivation_dag.json",
             "lean4/LGGR",
             "fm/lean/Math/WitnessedDifference/FiberMinimaxAcceptor.lean",
             "fm/lean/WitnessedDifference/EvaluatorGluingDefect.lean",
             "fm/lean/Math/WitnessedDifference/PathSum.lean",
             "fm/lean/Studies/ZeroEquivalence.lean"], cwd=repo)
        hold = tempfile.TemporaryDirectory(prefix="lggr-published-")
        with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as tar:
            tar.extractall(hold.name, filter="data")
        args.source_checkout = Path(hold.name)
        args.check = True
        args._hold = hold
    elif args.source_checkout is None:
        args.source_checkout = repo
    ROOT = args.source_checkout.resolve()
    BASE = archive_in(ROOT)
    out=run()
    files=[f for p in out["sources.json"]["packages"] for f in p["archive_files"]]
    if args.compare_checkout:
        comparison_archive = args.compare_checkout / archive_in(args.compare_checkout)
        for item in files:
            relative = Path(item["path"]).relative_to(BASE)
            require(digest((comparison_archive / relative).read_bytes())==item["sha256"], f"alternate checkout differs: {item['path']}")
        head = subprocess.check_output(["git","-C",str(args.compare_checkout),"rev-parse","HEAD"],text=True).strip()
        out["comparison_receipt.json"]={"audited_worktree_revision":PIN,"comparison_revision":head,"repository":"omega_codex",
            "relative_source_directory":BASE.as_posix(),"package_file_count":len(files),"matched_raw_sha256_count":len(files),
            "historical_archive_manifest_matches":sum(f["historical_hash_matches_disk"] is True for f in files),
            "bindings":"See sources.json packages[*].archive_files for every checked path and digest.",
            "scope":"Only the eight supplied paper directories were compared to the named checkout. The comparison does not transfer the identity of other files between these two commits."}
        print(f"alternate checkout: {len(files)} matching supplied package files")
    for name, result in out.items():
        data=(json.dumps(result,ensure_ascii=False,indent=2)+"\n").encode()
        path=OUTPUT/name
        if args.check:
            require(path.read_bytes()==data, f"{name} differs from independently reconstructed content")
        else:
            path.write_bytes(data)
    print(json.dumps({"files":len(files),"registered_source_spans":len(out["source_rows.json"]),
        "numbered_rows":sum(r["unit"]=="CLAIM_LEDGER_ROW" for r in out["source_rows.json"]),
        "selected_investigation_claims":len(out["claims.json"]),"archive_dependencies":len(out["raw_dependencies.json"]["historical_edges_verbatim"]),
        "historical_cycles":len(out["raw_dependencies.json"]["historical_union_scc_cycles"]),"compilations_this_program":0}))


if __name__=="__main__":
    main()
