#!/usr/bin/env python3
"""Sprint 4 stage S4.1: read-only estate-wide derivation census.

Classifies every v2 DAG node into the Plan v3.2 (006) section 8 classes:
unbound / referenced / used-as-evidence / challenged / conditional, finds
orphaned derivation artifacts (folders no node cites), and counts paper
ledger claim occurrences estate-wide (all unresolved: no claim bindings
exist anywhere yet). Deterministic, stdlib only, reads the working tree.

Usage: python3 sprint4_census.py <repo_root> <output_json>
"""
import json, os, re, sys, glob
from collections import Counter, defaultdict

ROOT = sys.argv[1]
OUT = sys.argv[2]

nodes = {}
for p in glob.glob(os.path.join(ROOT, 'dag/v2/nodes/*/*.json')):
    d = json.load(open(p))
    nodes[d['id']] = d

edges = []
epath = os.path.join(ROOT, 'dag/v2/edges.json')
if os.path.exists(epath):
    edges = json.load(open(epath))
else:
    for p in glob.glob(os.path.join(ROOT, 'dag/v2/edges/*.json')) + glob.glob(os.path.join(ROOT, 'dag/v2/edges/*/*.json')):
        try:
            e = json.load(open(p))
            edges.append(e)
        except Exception:
            pass

ded = [e for e in edges if e.get('is_deductive')]
route_nodes = set()
for e in ded:
    route_nodes.add(e.get('from_id')); route_nodes.add(e.get('to_id'))

# conditional set: audit predicate - deductive ancestor with an OPEN_PROOF_OBLIGATION obligation node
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
conditional = set()
for i, d in nodes.items():
    if d.get('bucket') == 'DERIVED' and (ancestors(i) & open_ob):
        conditional.add(i)

# paper references: node IDs mentioned in atlas markdown
idpat = re.compile(r'\b(?:DER|OWE|TFQ|IMG|OBS|GEN|DEF)-[0-9]+\b')
referenced = defaultdict(set)
atlas_md = glob.glob(os.path.join(ROOT, 'atlas/**/*.md'), recursive=True)
for p in atlas_md:
    try:
        text = open(p, encoding='utf-8', errors='replace').read()
    except Exception:
        continue
    rel = os.path.relpath(p, ROOT)
    for m in idpat.findall(text):
        if m in nodes:
            referenced[m].add(rel)

# challenged: discrepancy_record, or an edge kind carrying a challenge signal
challenged = {i for i, d in nodes.items() if d.get('discrepancy_record')}
for e in edges:
    if 'refut' in str(e.get('kind', '')) or 'challeng' in str(e.get('kind', '')):
        challenged.add(e.get('to_id'))

spine = {}
sp = os.path.join(ROOT, 'dag/codex_spine.json')
if os.path.exists(sp):
    spine = json.load(open(sp)).get('assignments', {})

# orphaned derivation artifacts: top-level folders under dag/derivations not cited by any node evidence
cited = set()
for d in nodes.values():
    for a in d.get('artifacts') or []:
        pp = a.get('path') or a.get('receipt_path') or a.get('file') or ''
        m = re.match(r'dag/derivations/([^/]+)', pp)
        if m: cited.add(m.group(1))
deriv_root = os.path.join(ROOT, 'dag/derivations')
deriv_folders = sorted(x for x in os.listdir(deriv_root) if os.path.isdir(os.path.join(deriv_root, x))) if os.path.isdir(deriv_root) else []
orphaned = [f for f in deriv_folders if f not in cited]

# paper ledger claim occurrences estate-wide (table rows in paper_claim_ledger.md files)
claim_files = [p for p in atlas_md if os.path.basename(p) == 'paper_claim_ledger.md']
claim_occ = 0
per_paper = {}
for p in claim_files:
    n = 0
    for ln in open(p, encoding='utf-8', errors='replace'):
        if re.match(r'^\| [A-Za-z][A-Za-z0-9\-]{1,40} \|', ln) and '---' not in ln:
            n += 1
    per_paper[os.path.relpath(p, ROOT)] = n
    claim_occ += n

classes = {}
for i, d in nodes.items():
    classes[i] = {
        'status': d.get('bucket'),
        'referenced': i in referenced,
        'used_as_evidence': i in route_nodes,
        'challenged': i in challenged,
        'conditional': i in conditional,
    }
derived = [i for i, c in classes.items() if c['status'] == 'DERIVED']
derived_unbound = [i for i in derived if not classes[i]['referenced']]
by_spine = Counter(spine.get(i, 'UNADDRESSED') for i in derived_unbound)
by_layer = Counter(nodes[i].get('layer', '?') for i in derived_unbound)

summary = {
    'nodes_total': len(nodes),
    'edges_total': len(edges),
    'deductive_edges': len(ded),
    'referenced_nodes': sum(1 for c in classes.values() if c['referenced']),
    'unbound_nodes': sum(1 for c in classes.values() if not c['referenced']),
    'used_as_evidence_nodes': sum(1 for c in classes.values() if c['used_as_evidence']),
    'challenged_nodes': sorted(challenged & set(nodes)),
    'conditional_nodes': len(conditional),
    'derived_total': len(derived),
    'derived_unbound': len(derived_unbound),
    'derived_unbound_by_spine': dict(by_spine.most_common()),
    'derived_unbound_by_layer': dict(by_layer.most_common()),
    'derivation_folders_total': len(deriv_folders),
    'derivation_folders_cited': len(cited & set(deriv_folders)),
    'orphaned_derivation_folders': orphaned,
    'paper_claim_ledger_files': len(claim_files),
    'paper_claim_occurrences_estate_wide': claim_occ,
    'paper_claims_bound': 0,
}
out = {'summary': summary, 'referenced_by': {k: sorted(v) for k, v in sorted(referenced.items())},
       'conditional_set': sorted(conditional), 'per_paper_claim_occurrences': per_paper,
       'derived_unbound_ids': sorted(derived_unbound)}
json.dump(out, open(OUT, 'w'), indent=1, sort_keys=True)
print(json.dumps(summary, indent=1)[:1800])
