#!/usr/bin/env python3
"""Sprint 4 S4.4: adversarial controls T01-T16 for the projection.

Each control builds a disposable estate (copies of the pilot paper,
ledgers, nodes and edges) and mutates exactly one thing, asserting
the projection's response on the affected dimension. T14 and T16
also run against the real estate. Exit 0 iff all sixteen behave as
specified. Read-only against the real tree; fixtures live in a temp
directory.
"""
import hashlib, json, os, shutil, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sprint4_projection as P

PAPER = 'atlas/ANA-021-PROJ-OBS/000_projection_obstruction/paper.md'
MDL = 'atlas/ANA-021-PROJ-OBS/000_projection_obstruction/paper_claim_ledger.md'
YML = 'atlas/ANA-021-PROJ-OBS/000_projection_obstruction/paper_claim_ledger.yaml'
TESTF = 'atlas/ANA-021-PROJ-OBS/000_projection_obstruction/code/tests/test_optimal_observable.py'
NODES = ('DER-45001', 'DER-45002', 'DER-45003', 'DER-45004', 'DER-155')
EDGES = ('EDGE::DER-45001::derives::DER-45002', 'EDGE::DER-45002::derives::DER-45003',
         'EDGE::DER-45002::derives::DER-45004', 'EDGE::DER-45003::derives::DER-45004')

def node_rel(nid):
    d = hashlib.sha256(nid.encode()).hexdigest()[:2]
    return f'dag/v2/nodes/{d}/{nid.lower()}.json'

def edge_rel(eid):
    e = eid.split('::')
    d = hashlib.sha256(eid.encode()).hexdigest()[:2]
    return f'dag/v2/edges/{d}/edge__{e[1].lower()}__{e[2]}__{e[3].lower()}.json'

def build(root):
    tmp = tempfile.mkdtemp()
    for rel in [PAPER, MDL, YML, TESTF, 'dag/documentation/010_dag_sprint4_s43_completion.md',
                'dag/documentation/sprint4_correspondence_record.json'] + \
               [node_rel(n) for n in NODES] + [edge_rel(e) for e in EDGES]:
        dst = os.path.join(tmp, rel)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copy(os.path.join(root, rel), dst)
    return tmp

def proj(tmp):
    return P.project(tmp, PAPER, MDL, YML)

def claim(proj, cid):
    return next(c for c in proj['claims'] if c['claim'] == cid)

def edit_paper(tmp, old, new):
    p = os.path.join(tmp, PAPER)
    t = open(p, encoding='utf-8').read()
    assert old in t, old[:60]
    open(p, 'w', encoding='utf-8').write(t.replace(old, new, 1))

def edit_node(tmp, nid, fn):
    p = os.path.join(tmp, node_rel(nid))
    n = json.load(open(p))
    fn(n)
    json.dump(n, open(p, 'w'), indent=1, sort_keys=True)

def main():
    root = sys.argv[1] if len(sys.argv) > 1 else '.'
    R = {}
    # T01 baseline
    t = build(root); R['T01_baseline_valid'] = claim(proj(t), 'Q-DUAL')['binding_integrity'] == 'VALIDATED'
    # T02 stale revision
    t = build(root)
    n = json.load(open(os.path.join(root, node_rel('DER-45001'))))
    edit_paper(t, f"sha256={n['statement_sha256']} rev={n['revision']}", f"sha256={n['statement_sha256']} rev={n['revision'] + 5}")
    R['T02_stale_revision_fails'] = claim(proj(t), 'Q-DUAL')['binding_integrity'] == 'INVALID'
    # T03 modified claim span
    t = build(root)
    edit_paper(t, 'Both the infimum and the maximum are attained, and', 'Both the infimum and the maximum are attained, and moreover')
    R['T03_modified_span_fails'] = claim(proj(t), 'Q-DUAL')['binding_integrity'] == 'INVALID'
    # T04 node statement edited, stored hash stale
    t = build(root)
    edit_node(t, 'DER-45001', lambda x: x.update(statement=x['statement'] + ' (edited)'))
    R['T04_stale_node_hash_fails'] = claim(proj(t), 'Q-DUAL')['binding_integrity'] == 'INVALID'
    # T05 unsupported role
    t = build(root)
    edit_paper(t, 'role=direct evidence=atlas/ANA-021-PROJ-OBS/000_projection_obstruction/paper_claim_ledger.md',
                  'role=keyword evidence=atlas/ANA-021-PROJ-OBS/000_projection_obstruction/paper_claim_ledger.md')
    R['T05_unsupported_role_refused'] = claim(proj(t), 'Q-DUAL')['binding_integrity'] == 'INVALID'
    # T06 unrelated node, valid pins: integrity passes, correspondence does not
    t = build(root)
    n155 = json.load(open(os.path.join(root, node_rel('DER-155'))))
    n1 = json.load(open(os.path.join(root, node_rel('DER-45001'))))
    edit_paper(t, f"DER-45001 sha256={n1['statement_sha256']} rev={n1['revision']}",
                  f"DER-155 sha256={n155['statement_sha256']} rev={n155['revision']}")
    c = claim(proj(t), 'Q-DUAL')
    R['T06_keyword_integrity_passes_correspondence_unreviewed'] = (
        c['binding_integrity'] == 'VALIDATED' and c['semantic_correspondence'] == 'UNREVIEWED')
    # T07 missing evidence artifact
    t = build(root)
    os.remove(os.path.join(t, TESTF))
    R['T07_missing_artifact'] = claim(proj(t), 'Q-WITNESS')['evidence_integrity'] == 'MISSING'
    # T08 modified evidence artifact
    t = build(root)
    with open(os.path.join(t, TESTF), 'a') as f: f.write('\n# tampered\n')
    R['T08_modified_artifact'] = claim(proj(t), 'Q-WITNESS')['evidence_integrity'] == 'MISMATCH'
    # T09 doctored status string confers no mechanized authority
    t = build(root)
    def doctor(x):
        x['status_detail'] = 'LEAN4_VERIFIED'
    edit_node(t, 'DER-45002', doctor)
    R['T09_no_authority_promotion'] = claim(proj(t), 'Q-WITNESS')['mechanized_authority'] == 'NONE'
    # T10 unattested edges: no certified route (real-shaped fixture)
    t = build(root)
    R['T10_unattested_route'] = claim(proj(t), 'Q-SAT')['route_validity'] == 'UNATTESTED'
    # T11 missing prerequisite node
    t = build(root)
    os.remove(os.path.join(t, node_rel('DER-45001')))
    R['T11_missing_prerequisite'] = claim(proj(t), 'Q-WITNESS')['route_validity'] == 'UNRESOLVED'
    # T12 cyclic dependency
    t = build(root)
    cyc = {'edge_id': 'EDGE::DER-45003::derives::DER-45001', 'edge_terms_docs': [], 'from_id': 'DER-45003',
           'gate_status': 'LEGACY_UNATTESTED', 'is_deductive': True, 'kind': 'derives',
           'note': 'fixture cycle', 'note_sha256': hashlib.sha256(b'fixture cycle').hexdigest(),
           'schema_version': '2.0.0', 'terms_applied': [], 'to_id': 'DER-45001'}
    dst = os.path.join(t, edge_rel(cyc['edge_id']))
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    json.dump(cyc, open(dst, 'w'), indent=1, sort_keys=True)
    R['T12_cycle_detected'] = claim(proj(t), 'Q-SAT')['route_validity'] == 'CYCLIC'
    # T13 duplicate node ID rejected
    t = build(root)
    dup = os.path.join(t, 'dag/v2/nodes/zz/der-45001.json')
    os.makedirs(os.path.dirname(dup), exist_ok=True)
    shutil.copy(os.path.join(t, node_rel('DER-45001')), dup)
    try:
        proj(t); R['T13_duplicate_node_rejected'] = False
    except Exception:
        R['T13_duplicate_node_rejected'] = True
    # T14 legacy parity: real estate complete + fixture row carried
    real = P.project(root, PAPER, MDL, YML)
    ids = P.legacy_ids(os.path.join(root, MDL), os.path.join(root, YML))
    parity_ids = {p['claim'] for p in real['legacy_parity']}
    t = build(root)
    with open(os.path.join(t, MDL), 'a', encoding='utf-8') as f:
        f.write('\n| ZZ-FIXTURE | A fixture legacy record. | OPEN | None. |\n')
    fx = proj(t)
    R['T14_legacy_parity'] = ids.keys() <= parity_ids and \
        any(p['claim'] == 'ZZ-FIXTURE' and p['disposition'] == 'CARRIED_UNRESOLVED' for p in fx['legacy_parity'])
    # T15 node statement legitimately revised, paper binding stale
    t = build(root)
    def revise(x):
        x['statement'] = x['statement'] + ' Revised.'
        x['statement_sha256'] = hashlib.sha256(x['statement'].encode()).hexdigest()
        x['revision'] += 1
    edit_node(t, 'DER-45001', revise)
    R['T15_stale_binding_after_revision_fails'] = claim(proj(t), 'Q-DUAL')['binding_integrity'] == 'INVALID'
    # T16 determinism on the real estate
    a = json.dumps(P.project(root, PAPER, MDL, YML), indent=1, sort_keys=True)
    b = json.dumps(P.project(root, PAPER, MDL, YML), indent=1, sort_keys=True)
    R['T16_byte_identical_replay'] = a == b
    # --- corrective pass controls (L4 review of PR #2058) ---
    # T17 edge with gate_status removed cannot certify a route
    t = build(root)
    ep = os.path.join(t, edge_rel('EDGE::DER-45002::derives::DER-45003'))
    e = json.load(open(ep)); del e['gate_status']; json.dump(e, open(ep, 'w'), indent=1, sort_keys=True)
    R['T17_missing_gate_status_fails_closed'] = claim(proj(t), 'Q-SAT')['route_validity'] == 'UNATTESTED'
    # T18 edge with an unknown gate_status cannot certify
    t = build(root)
    e = json.load(open(ep)); e['gate_status'] = 'SOME_FUTURE_VALUE'; json.dump(e, open(ep, 'w'), indent=1, sort_keys=True)
    R['T18_unknown_gate_status_fails_closed'] = claim(proj(t), 'Q-SAT')['route_validity'] == 'UNATTESTED'
    # T19 fabricated lean_decl artifact (nonexistent file) confers nothing
    t = build(root)
    def fake_lean(x):
        x['artifacts'].append({'kind': 'lean_decl', 'file': 'fm/lean/DoesNotExist.lean',
                               'source_sha256': 'a' * 64, 'theorems': ['fake'], 'receipt_path': 'dag/nope.json'})
    edit_node(t, 'DER-45002', fake_lean)
    R['T19_fake_lean_artifact_no_authority'] = claim(proj(t), 'Q-WITNESS')['mechanized_authority'] == 'NONE'
    # T20 the paper itself designated an unpinned lean_decl confers nothing
    t = build(root)
    def paper_lean(x):
        x['artifacts'].append({'kind': 'lean_decl', 'file': PAPER, 'theorems': ['fake']})
    edit_node(t, 'DER-45002', paper_lean)
    R['T20_unpinned_lean_designation_no_authority'] = claim(proj(t), 'Q-WITNESS')['mechanized_authority'] == 'NONE'
    # T21 stale review: node statement revised after review -> correspondence lapses
    t = build(root)
    def revise2(x):
        x['statement'] = x['statement'] + ' Revised after review.'
        x['statement_sha256'] = hashlib.sha256(x['statement'].encode()).hexdigest()
        x['revision'] += 1
    edit_node(t, 'DER-45001', revise2)
    R['T21_stale_review_lapses'] = claim(proj(t), 'Q-DUAL')['semantic_correspondence'] == 'UNREVIEWED'
    # T22 emptying the review document lapses every correspondence and changes the output
    t = build(root)
    open(os.path.join(t, 'dag/documentation/010_dag_sprint4_s43_completion.md'), 'w').write('')
    c = claim(proj(t), 'Q-DUAL')
    R['T22_emptied_review_doc_lapses'] = c['semantic_correspondence'] == 'UNREVIEWED'
    # T23 a missing YAML ledger is loud, not silent
    t = build(root)
    os.remove(os.path.join(t, YML))
    try:
        proj(t); R['T23_missing_ledger_is_loud'] = False
    except FileNotFoundError:
        R['T23_missing_ledger_is_loud'] = True
    # T24 transitive closure is pinned: mutating an ancestor node's file changes the DAG pin
    t = build(root)
    base_pin = proj(t)['inputs']['dag_pin']
    edit_node(t, 'DER-45001', lambda x: x.update(title=x['title'] + ' (mutated)'))
    R['T24_transitive_closure_pinned'] = proj(t)['inputs']['dag_pin'] != base_pin
    for k, v in R.items():
        print(f'  {k}: {"PASS" if v else "FAIL"}')
    ok = all(R.values())
    print('S4.4 CONTROLS', f'{sum(R.values())}/{len(R)} PASS' if ok else 'FAIL')
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
