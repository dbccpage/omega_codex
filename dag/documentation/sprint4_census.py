#!/usr/bin/env python3
"""Sprint 4 stage S4.1: read-only estate-wide derivation census (v2).

Classifies every v2 DAG node under the Plan v3.2 (006) section 8 classes,
keeping three predicates strictly separate:
  - referenced:   the node ID appears in some atlas Markdown file;
  - bound:        a paper claim binds the node under the section 3 contract
                  (NOT measured by this instrument; a preliminary marker
                  scan is reported, formal status stays UNVERIFIED_PENDING_S4_2);
  - route participation: the node sits on a deductive edge (is_deductive).
                  Participation is not use as evidence in a paper claim.

No silent failures: malformed records, duplicate node IDs, unreadable
files and dangling edge endpoints are collected into the receipt's
`failures` section. The receipt carries the source revision, the
instrument's own sha256, and whether the working tree was clean.
Deterministic, stdlib only, read-only.

Usage: python3 sprint4_census.py <repo_root> <output_json>
"""
import json, os, re, sys, glob, hashlib, subprocess
from collections import Counter, defaultdict

ROOT = sys.argv[1]
OUT = sys.argv[2]

failures = {'duplicate_node_ids': [], 'malformed_nodes': [], 'malformed_edges': [],
            'unreadable_files': [], 'dangling_edge_endpoints': [], 'unsupported_records': []}

nodes = {}
for p in sorted(glob.glob(os.path.join(ROOT, 'dag/v2/nodes/*/*.json'))):
    try:
        d = json.load(open(p))
    except Exception as ex:
        failures['malformed_nodes'].append({'path': os.path.relpath(p, ROOT), 'error': str(ex)[:120]})
        continue
    if not isinstance(d, dict) or 'id' not in d:
        failures['unsupported_records'].append({'path': os.path.relpath(p, ROOT), 'kind': 'node_without_id'})
        continue
    if d['id'] in nodes:
        failures['duplicate_node_ids'].append(d['id'])
        continue
    nodes[d['id']] = d

edges = []
for p in sorted(glob.glob(os.path.join(ROOT, 'dag/v2/edges/*/*.json'))):
    try:
        e = json.load(open(p))
    except Exception as ex:
        failures['malformed_edges'].append({'path': os.path.relpath(p, ROOT), 'error': str(ex)[:120]})
        continue
    if not isinstance(e, dict) or 'from_id' not in e or 'to_id' not in e:
        failures['unsupported_records'].append({'path': os.path.relpath(p, ROOT), 'kind': 'edge_without_endpoints'})
        continue
    for end in (e['from_id'], e['to_id']):
        if end not in nodes:
            failures['dangling_edge_endpoints'].append({'edge': e.get('edge_id'), 'missing': end})
    edges.append(e)

ded = [e for e in edges if e.get('is_deductive')]
route_nodes = set()
for e in ded:
    route_nodes.add(e.get('from_id')); route_nodes.add(e.get('to_id'))

adj = defaultdict(list)
for e in ded:
    adj[e.get('to_id')].append(e.get('from_id'))
def ancestors(n):
    seen, stack = set(), [n]
    while stack:
        x = stack.pop()
        for a in adj.get(x, []):
            if a not in seen:
                seen.add(a); stack.append(a)
    return seen
open_ob = {i for i, d in nodes.items() if d.get('status_detail') == 'OPEN_PROOF_OBLIGATION'}
conditional = {i for i, d in nodes.items()
               if d.get('bucket') == 'DERIVED' and (ancestors(i) & open_ob)}

idpat = re.compile(r'\b(?:DER|OWE|TFQ|IMG|OBS|GEN|DEF)-[0-9]+\b')
referenced = defaultdict(set)
atlas_md = sorted(glob.glob(os.path.join(ROOT, 'atlas/**/*.md'), recursive=True))
claim_markers = 0
bind_markers = 0
for p in atlas_md:
    try:
        text = open(p, encoding='utf-8').read()
    except Exception as ex:
        failures['unreadable_files'].append({'path': os.path.relpath(p, ROOT), 'error': str(ex)[:120]})
        continue
    rel = os.path.relpath(p, ROOT)
    claim_markers += text.count('<!-- claim:')
    bind_markers += text.count('<!-- bind:')
    for m in idpat.findall(text):
        if m in nodes:
            referenced[m].add(rel)

challenged = {i for i, d in nodes.items() if d.get('discrepancy_record')}
for e in edges:
    if 'refut' in str(e.get('kind', '')) or 'challeng' in str(e.get('kind', '')):
        if e.get('to_id') in nodes:
            challenged.add(e.get('to_id'))

spine = {}
sp = os.path.join(ROOT, 'dag/codex_spine.json')
if os.path.exists(sp):
    spine = json.load(open(sp)).get('assignments', {})

# cited derivation folders: check every artifact path field independently
cited = set()
for d in nodes.values():
    for a in d.get('artifacts') or []:
        for field in ('path', 'receipt_path', 'file'):
            pp = a.get(field) or ''
            m = re.match(r'dag/derivations/([^/]+)', pp)
            if m: cited.add(m.group(1))
deriv_root = os.path.join(ROOT, 'dag/derivations')
deriv_folders = sorted(x for x in os.listdir(deriv_root) if os.path.isdir(os.path.join(deriv_root, x))) if os.path.isdir(deriv_root) else []
orphaned = [f for f in deriv_folders if f not in cited]

# claim occurrences: matching Markdown table rows only (preliminary; bullet,
# YAML and variant-format claims are NOT counted - reconciliation is S4.3/S4.7)
claim_files = [p for p in atlas_md if os.path.basename(p) == 'paper_claim_ledger.md']
claim_rows = 0
per_paper = {}
for p in claim_files:
    n = 0
    for ln in open(p, encoding='utf-8', errors='replace'):
        if re.match(r'^\| [A-Za-z][A-Za-z0-9\-]{1,40} \|', ln) and '---' not in ln:
            n += 1
    per_paper[os.path.relpath(p, ROOT)] = n
    claim_rows += n

derived = [i for i, d in nodes.items() if d.get('bucket') == 'DERIVED']
derived_unref = [i for i in derived if i not in referenced]
by_spine = Counter(spine.get(i, 'UNADDRESSED') for i in derived_unref)
by_layer = Counter(nodes[i].get('layer', '?') for i in derived_unref)

def git(*args):
    try:
        return subprocess.run(['git', '-C', ROOT] + list(args), capture_output=True, text=True, timeout=60).stdout.strip()
    except Exception:
        return ''
revision = git('rev-parse', 'HEAD') or 'UNKNOWN'
dirty = git('status', '--porcelain', '--', 'dag', 'atlas')
instrument_sha = hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()

summary = {
    'nodes_total': len(nodes),
    'edges_total': len(edges),
    'deductive_edges': len(ded),
    'referenced_nodes': sum(1 for i in nodes if i in referenced),
    'unreferenced_nodes': sum(1 for i in nodes if i not in referenced),
    'deductive_route_participants': len(route_nodes),
    'challenged_nodes': sorted(challenged),
    'conditional_nodes': len(conditional),
    'derived_total': len(derived),
    'derived_unreferenced': len(derived_unref),
    'derived_unreferenced_by_spine': dict(by_spine.most_common()),
    'derived_unreferenced_by_layer': dict(by_layer.most_common()),
    'derivation_folders_total': len(deriv_folders),
    'derivation_folders_cited': len(cited & set(deriv_folders)),
    'orphaned_derivation_folders': orphaned,
    'paper_claim_ledger_files': len(claim_files),
    'paper_claim_table_row_occurrences': claim_rows,
    'paper_claims_bound': None,
    'binding_status': 'UNVERIFIED_PENDING_S4_2',
    'preliminary_marker_scan': {'claim_declaration_markers': claim_markers, 'bind_markers': bind_markers,
                                'note': 'Counts of the section 3 HTML-comment markers in atlas Markdown. A preliminary scan only; the S4.2 parser establishes binding status formally.'},
}
receipt = {'source_revision': revision, 'working_tree_clean_for_scanned_paths': dirty == '',
           'instrument_sha256': instrument_sha, 'failures': failures}
out = {'receipt': receipt, 'summary': summary,
       'referenced_by': {k: sorted(v) for k, v in sorted(referenced.items())},
       'conditional_set': sorted(conditional), 'per_paper_claim_table_rows': per_paper,
       'derived_unreferenced_ids': sorted(derived_unref)}
json.dump(out, open(OUT, 'w'), indent=1, sort_keys=True)
print(json.dumps(summary, indent=1)[:1200])
print('failures:', {k: len(v) for k, v in failures.items()})
