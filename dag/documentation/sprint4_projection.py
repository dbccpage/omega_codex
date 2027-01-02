#!/usr/bin/env python3
"""Sprint 4 stage S4.4: deterministic projection for a bound paper.

Generates a paper's claim projection from its declarations, bindings
and DAG nodes - never from hand-maintained ledgers. Four pinned
inputs determine the output: the paper's content hash, the DAG pin
(content digest of the involved node and edge files), the contract
spec version, and this generator's own hash. No timestamps: two runs
over the same inputs are byte-identical.

Every claim is reported on seven independent dimensions, which are
never flattened into a single verdict:
  binding_integrity        VALIDATED / INVALID / DECLARED_UNBOUND
  evidence_reference       the binding's evidence token, or null
  evidence_integrity       VERIFIED / MISMATCH / MISSING / NO_ARTIFACTS
                           (node artifacts re-hashed against the tree)
  semantic_correspondence  REVIEWED / UNREVIEWED - a written-review
                           fact, imported from the review record;
                           integrity never implies it
  mathematical_verification  derived from the node's status_detail
  mechanized_authority     derived from the node's artifacts only:
                           LEAN_CORE when a lean_decl artifact is
                           present, otherwise NONE. A status string
                           alone never confers it.
  route_validity           CERTIFIED / UNATTESTED / UNRESOLVED /
                           CYCLIC, from the node's deductive ancestor
                           closure and each edge's gate_status.

Legacy parity: every claim identifier in the paper's Markdown and
YAML ledgers appears in the projection, projected or carried.

Usage:
  sprint4_projection.py <repo_root> <paper.md> <ledger.md> <ledger.yaml>
                        [--out PREFIX] [--check PREFIX]
  --check regenerates in memory and compares with the committed
  PREFIX.json / PREFIX.md, exiting 1 on any drift.
Deterministic, stdlib only. Generation writes only the two output
files; --check writes nothing.
"""
import glob, hashlib, json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sprint4_binding_parser import load_nodes, parse_paper, statement_digest

SPEC_VERSION = '006-v3.2/1'
VERIFICATION_MAP = {
    'WRITTEN_PROOF_UNMECHANIZED': 'WRITTEN_PROOF',
    'PYTHON_CHECKED': 'NUMERICAL_CHECK',
    'LEAN4_VERIFIED': 'MECHANIZED_LEAN',
    'LEAN4_AND_RUST_VERIFIED': 'MECHANIZED_LEAN_AND_RUST',
    'RUST_VERIFIED': 'RUST_VERIFIED',
}

def file_hash(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()

def load_edges(root):
    edges = {}
    for p in sorted(glob.glob(os.path.join(root, 'dag/v2/edges/*/*.json'))):
        e = json.load(open(p))
        edges[e['edge_id']] = e
    return edges

ATTESTED_EDGE_STATUSES = {'ATTESTED', 'APPROVED'}

def route_validity(node_id, nodes, edges):
    by_to = {}
    for e in edges.values():
        if e.get('is_deductive'):
            by_to.setdefault(e['to_id'], []).append(e)
    color = {}
    unattested = [False]
    edge_count = [0]
    def visit(cur):
        color[cur] = 1
        if cur not in nodes:
            return 'UNRESOLVED'
        for e in by_to.get(cur, []):
            edge_count[0] += 1
            if e.get('gate_status') not in ATTESTED_EDGE_STATUSES:
                unattested[0] = True
            frm = e['from_id']
            if color.get(frm) == 1:
                return 'CYCLIC'
            if color.get(frm, 0) == 0:
                r = visit(frm)
                if r:
                    return r
        color[cur] = 2
        return None
    bad = visit(node_id)
    if bad:
        return bad
    if edge_count[0] == 0:
        return 'NO_ROUTE'
    return 'UNATTESTED' if unattested[0] else 'CERTIFIED'

def legacy_ids(md_path, yaml_path):
    ids = {}
    for p in (md_path, yaml_path):
        if p and not os.path.exists(p):
            raise FileNotFoundError(f'required legacy ledger missing: {p}')
    if md_path and os.path.exists(md_path):
        md_lines = open(md_path, encoding='utf-8').read().split('\n')
        for i, ln in enumerate(md_lines):
            if i + 1 < len(md_lines) and re.match(r'\|[\s\|:\-]+\|', md_lines[i + 1]):
                continue  # a table header row, not a claim row
            m = re.match(r'\|\s*([A-Za-z0-9][A-Za-z0-9_\-]*)\s*\|', ln)
            if m and not set(m.group(1)) <= {'-'}:
                ids.setdefault(m.group(1), set()).add('md')
    if yaml_path and os.path.exists(yaml_path):
        for m in re.finditer(r'claim_id:\s*"?([A-Za-z0-9\-]+)"?', open(yaml_path, encoding='utf-8').read()):
            ids.setdefault(m.group(1), set()).add('yaml')
    return ids

CORRESPONDENCE_RECORD = 'dag/documentation/sprint4_correspondence_record.json'

def reviewed_pairs(root, report, nodes):
    """Semantic correspondence is REVIEWED only when a structured
    record entry binds the claim's current span hash, the node's
    current statement hash and revision, and the review document's
    current digest. Any drift - edited statement, bumped revision,
    emptied or edited review - returns the pair to UNREVIEWED until
    it is re-reviewed. A missing record reviews nothing."""
    path = os.path.join(root, CORRESPONDENCE_RECORD)
    if not os.path.exists(path):
        return set()
    record = json.load(open(path))
    doc = os.path.join(root, record.get('review_document', ''))
    if not os.path.exists(doc) or file_hash(doc) != record.get('review_document_sha256'):
        return set()
    out = set()
    for e in record.get('entries', []):
        if e.get('outcome') != 'CORRESPONDENCE_ACCEPTED':
            continue
        claim = report['claims'].get(e['claim'])
        node = nodes.get(e['node'])
        if claim is None or node is None:
            continue
        if (claim['span_hash'] == e['claim_span_sha256']
                and node.get('statement_sha256') == e['node_statement_sha256']
                and int(node.get('revision', -1)) == int(e['node_revision'])):
            out.add((e['claim'], e['node']))
    return out

def project(root, paper, md_ledger, yaml_ledger):
    nodes = load_nodes(root)
    edges = load_edges(root)
    report = parse_paper(os.path.join(root, paper) if not os.path.isabs(paper) else paper, nodes)
    reviewed = reviewed_pairs(root, report, nodes)
    involved = set()
    claims = []
    for cid in sorted(report['claims']):
        c = report['claims'][cid]
        rec = {'claim': cid,
               'binding_integrity': {'BOUND_VALIDATED': 'VALIDATED', 'BOUND_INVALID': 'INVALID'}.get(c['condition'], 'DECLARED_UNBOUND'),
               'invalid_reasons': c['invalid_reasons'],
               'evidence_reference': None, 'evidence_integrity': 'NO_ARTIFACTS',
               'semantic_correspondence': 'UNREVIEWED',
               'mathematical_verification': 'UNBOUND', 'mechanized_authority': 'NONE',
               'route_validity': 'UNRESOLVED', 'node': None}
        if c['bindings']:
            b = c['bindings'][0]
            rec['node'] = b['node']
            rec['evidence_reference'] = b.get('evidence')
            if (cid, b['node']) in reviewed:
                rec['semantic_correspondence'] = 'REVIEWED'
            node = nodes.get(b['node'])
            if node is not None:
                involved.add(b['node'])
                for eid in node.get('incoming_edge_ids', []) + node.get('outgoing_edge_ids', []):
                    if eid in edges:
                        involved.add(edges[eid]['from_id']); involved.add(edges[eid]['to_id'])
                stats = []
                for a in node.get('artifacts', []):
                    ap = os.path.join(root, a.get('path') or a.get('file', ''))
                    if not os.path.exists(ap):
                        stats.append('MISSING')
                    elif a.get('content_sha256') and file_hash(ap) != a['content_sha256']:
                        stats.append('MISMATCH')
                    else:
                        stats.append('VERIFIED')
                rec['evidence_integrity'] = ('MISMATCH' if 'MISMATCH' in stats else
                                             'MISSING' if 'MISSING' in stats else
                                             'VERIFIED' if stats else 'NO_ARTIFACTS')
                rec['mathematical_verification'] = VERIFICATION_MAP.get(node.get('status_detail'), 'UNCLASSIFIED')
                rec['mechanized_authority'] = 'NONE'
                for a in node.get('artifacts', []):
                    if a.get('kind') != 'lean_decl':
                        continue
                    ap = os.path.join(root, a.get('file') or a.get('path', ''))
                    digest = a.get('source_sha256') or a.get('content_sha256')
                    receipt = a.get('receipt_path')
                    if (os.path.exists(ap) and digest and file_hash(ap) == digest
                            and a.get('theorems') and receipt
                            and os.path.exists(os.path.join(root, receipt))):
                        rec['mechanized_authority'] = 'LEAN_CORE'
                rec['route_validity'] = route_validity(b['node'], nodes, edges)
        claims.append(rec)
    legacy = legacy_ids(os.path.join(root, md_ledger) if md_ledger else None,
                        os.path.join(root, yaml_ledger) if yaml_ledger else None)
    declared = set(report['claims'])
    parity = [{'claim': cid, 'in_ledgers': sorted(srcs),
               'disposition': 'PROJECTED' if cid in declared else 'CARRIED_UNRESOLVED'}
              for cid, srcs in sorted(legacy.items())]
    dag_files = []
    for nid in sorted(involved):
        d = hashlib.sha256(nid.encode()).hexdigest()[:2]
        p = os.path.join(root, 'dag/v2/nodes', d, nid.lower() + '.json')
        if os.path.exists(p):
            dag_files.append((f'dag/v2/nodes/{d}/{nid.lower()}.json', file_hash(p)))
    for eid in sorted(edges):
        e = edges[eid]
        if e['from_id'] in involved and e['to_id'] in involved:
            d = hashlib.sha256(eid.encode()).hexdigest()[:2]
            fn = f"edge__{e['from_id'].lower()}__{e['kind']}__{e['to_id'].lower()}.json"
            p = os.path.join(root, 'dag/v2/edges', d, fn)
            if os.path.exists(p):
                dag_files.append((f'dag/v2/edges/{d}/{fn}', file_hash(p)))
    # extend the DAG pin over the complete traversed closure: every
    # node visited by any route traversal, every edge traversed, and
    # every artifact file of those nodes.
    closure_nodes = set(involved)
    by_to_all = {}
    for e in edges.values():
        if e.get('is_deductive'):
            by_to_all.setdefault(e['to_id'], []).append(e)
    stack = list(involved)
    traversed_edges = set()
    while stack:
        cur = stack.pop()
        for e in by_to_all.get(cur, []):
            traversed_edges.add(e['edge_id'])
            if e['from_id'] not in closure_nodes:
                closure_nodes.add(e['from_id'])
                stack.append(e['from_id'])
    pin_files = {}
    for nid in sorted(closure_nodes):
        d = hashlib.sha256(nid.encode()).hexdigest()[:2]
        rel = f'dag/v2/nodes/{d}/{nid.lower()}.json'
        p = os.path.join(root, rel)
        if os.path.exists(p):
            pin_files[rel] = file_hash(p)
        node = nodes.get(nid)
        if node:
            for a in node.get('artifacts', []):
                arel = a.get('path') or a.get('file')
                ap = os.path.join(root, arel) if arel else None
                if arel and os.path.exists(ap):
                    pin_files[arel] = file_hash(ap)
    for eid in sorted(traversed_edges):
        e = edges[eid]
        d = hashlib.sha256(eid.encode()).hexdigest()[:2]
        rel = f"dag/v2/edges/{d}/edge__{e['from_id'].lower()}__{e['kind']}__{e['to_id'].lower()}.json"
        p = os.path.join(root, rel)
        if os.path.exists(p):
            pin_files[rel] = file_hash(p)
    dag_pin = hashlib.sha256(json.dumps(sorted(pin_files.items()), sort_keys=True).encode()).hexdigest()
    parser_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sprint4_binding_parser.py')
    record_path = os.path.join(root, CORRESPONDENCE_RECORD)
    inputs = {'paper_sha256': file_hash(os.path.join(root, paper)),
              'generator_sha256': file_hash(os.path.abspath(__file__)),
              'parser_sha256': file_hash(parser_path),
              'md_ledger_sha256': file_hash(os.path.join(root, md_ledger)),
              'yaml_ledger_sha256': file_hash(os.path.join(root, yaml_ledger)),
              'correspondence_record_sha256': file_hash(record_path) if os.path.exists(record_path) else None,
              'dag_pin': dag_pin}
    return {'spec_version': SPEC_VERSION, 'inputs': inputs,
            'paper': paper, 'dag_files': sorted(pin_files),
            'claims': claims, 'legacy_parity': parity}

def render_md(proj):
    lines = ['# Generated projection — PO-000 (Sprint 4 S4.4 pilot)', '',
             f"Spec: {proj['spec_version']} · Generator: {proj['inputs']['generator_sha256'][:16]}… · "
             f"Paper: {proj['inputs']['paper_sha256'][:16]}… · DAG pin: {proj['inputs']['dag_pin'][:16]}…", '',
             'Dimensions are independent by contract; no flattened verdict is computed.', '',
             '| Claim | Node | Integrity | Evidence ref | Evidence integrity | Correspondence | Verification | Mechanized authority | Route |',
             '| --- | --- | --- | --- | --- | --- | --- | --- | --- |']
    for c in proj['claims']:
        lines.append(f"| {c['claim']} | {c['node'] or '—'} | {c['binding_integrity']} | "
                     f"{'recorded' if c['evidence_reference'] else 'none'} | {c['evidence_integrity']} | "
                     f"{c['semantic_correspondence']} | {c['mathematical_verification']} | "
                     f"{c['mechanized_authority']} | {c['route_validity']} |")
    proj_n = sum(1 for p in proj['legacy_parity'] if p['disposition'] == 'PROJECTED')
    lines += ['', f"Legacy parity: {len(proj['legacy_parity'])} legacy identifiers accounted for; "
                  f"{proj_n} projected, {len(proj['legacy_parity']) - proj_n} carried-unresolved.", '']
    return '\n'.join(lines)

def main(argv):
    args = [a for a in argv[1:] if not a.startswith('--')]
    out = argv[argv.index('--out') + 1] if '--out' in argv else None
    check = argv[argv.index('--check') + 1] if '--check' in argv else None
    if len(args) < 4:
        print('usage: sprint4_projection.py <repo_root> <paper.md> <ledger.md> <ledger.yaml> [--out PREFIX | --check PREFIX]', file=sys.stderr)
        return 2
    root, paper, mdl, yml = args[:4]
    proj = project(root, paper, mdl, yml)
    js = json.dumps(proj, indent=1, sort_keys=True) + '\n'
    md = render_md(proj)
    if check:
        ok = True
        for suffix, content in (('.json', js), ('.md', md)):
            p = check + suffix
            if not os.path.exists(p) or open(p, encoding='utf-8').read() != content:
                print(f'DRIFT: {p}', file=sys.stderr); ok = False
        print('PROJECTION CHECK', 'PASS' if ok else 'FAIL')
        return 0 if ok else 1
    if out:
        open(out + '.json', 'w', encoding='utf-8').write(js)
        open(out + '.md', 'w', encoding='utf-8').write(md)
        print(f'wrote {out}.json and {out}.md')
    else:
        print(js)
    return 0

if __name__ == '__main__':
    sys.exit(main(sys.argv))
