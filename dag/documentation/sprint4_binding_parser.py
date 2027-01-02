#!/usr/bin/env python3
"""Sprint 4 stage S4.2: claim declaration and binding parser/validator.

Implements the Plan v3.2 (006) section 3 contract mechanically:
  <!-- claim: CLAIM_ID sha256=<paper claim hash> -->
  <!-- bind: CLAIM_ID NODE_ID sha256=<node statement hash> rev=<node revision> role=<role> -->

A claim's span runs from its declaration line to the next heading or the
next claim declaration. The paper hash is sha256 over the canonicalized
span (LF endings, trailing whitespace stripped, marker lines excluded).
Each bind is validated independently: node exists, statement hash match,
revision match, role in the seven-role vocabulary. Claims classify as
DECLARED_UNBOUND, BOUND_INVALID (with reasons) or BOUND_VALIDATED.
A paper with no declarations reports INVENTORY_NOT_ESTABLISHED.
Hash equality establishes content stability, never mathematical
equivalence; a validated binding is an asserted binding, and semantic
support remains a separate question (006 section 3.4).

Usage:
  sprint4_binding_parser.py <repo_root> <paper.md> [more papers...]
  sprint4_binding_parser.py --self-test
Deterministic, stdlib only, read-only.
"""
import json, os, re, sys, glob, hashlib

ROLES = {'direct', 'premise', 'composition', 'specialization', 'example', 'counterexample', 'context'}
CLAIM_RE = re.compile(r'<!--\s*claim:\s*([A-Za-z0-9\-]+)\s+sha256=([0-9a-f]{64})\s*-->')
BIND_RE = re.compile(r'<!--\s*bind:\s*([A-Za-z0-9\-]+)\s+([A-Za-z]+-[0-9]+)\s+sha256=([0-9a-f]{64})\s+rev=([0-9]+)\s+role=([a-z]+)\s*-->')
HEADING_RE = re.compile(r'^#{1,6}\s')

def canonical_span(lines):
    kept = []
    for ln in lines:
        if CLAIM_RE.search(ln) or BIND_RE.search(ln):
            continue
        kept.append(ln.rstrip())
    return hashlib.sha256('\n'.join(kept).encode('utf-8')).hexdigest()

def load_nodes(root):
    nodes = {}
    for p in sorted(glob.glob(os.path.join(root, 'dag/v2/nodes/*/*.json'))):
        d = json.load(open(p))
        nodes[d['id']] = d
    return nodes

def parse_paper(path, nodes):
    text = open(path, encoding='utf-8').read()
    lines = text.split('\n')
    decls = []  # (claim_id, declared_hash, line_index)
    binds = []
    for i, ln in enumerate(lines):
        m = CLAIM_RE.search(ln)
        if m:
            decls.append((m.group(1), m.group(2), i))
        b = BIND_RE.search(ln)
        if b:
            binds.append({'claim': b.group(1), 'node': b.group(2), 'sha256': b.group(3),
                          'rev': int(b.group(4)), 'role': b.group(5), 'line': i + 1})
    claims = {}
    for idx, (cid, dhash, li) in enumerate(decls):
        end = len(lines)
        for j in range(li + 1, len(lines)):
            if HEADING_RE.match(lines[j]) or CLAIM_RE.search(lines[j]):
                end = j
                break
        actual = canonical_span(lines[li + 1:end])
        claims[cid] = {'declared_hash': dhash, 'span_hash': actual,
                       'paper_hash_valid': actual == dhash, 'bindings': [],
                       'condition': None, 'invalid_reasons': []}
    orphan_binds = []
    for b in binds:
        if b['claim'] in claims:
            claims[b['claim']]['bindings'].append(b)
        else:
            orphan_binds.append(b)
    for cid, c in claims.items():
        reasons = []
        if not c['paper_hash_valid']:
            reasons.append('paper claim hash mismatch (span edited since declaration)')
        for b in c['bindings']:
            if b['role'] not in ROLES:
                reasons.append(f"line {b['line']}: role '{b['role']}' not in vocabulary")
            node = nodes.get(b['node'])
            if node is None:
                reasons.append(f"line {b['line']}: node {b['node']} not in DAG")
                continue
            if node.get('statement_sha256') != b['sha256']:
                reasons.append(f"line {b['line']}: node statement hash mismatch for {b['node']}")
            if int(node.get('revision', -1)) != b['rev']:
                reasons.append(f"line {b['line']}: node revision mismatch for {b['node']} (bound rev={b['rev']}, current rev={node.get('revision')})")
        c['invalid_reasons'] = reasons
        if reasons:
            c['condition'] = 'BOUND_INVALID'
        elif not c['bindings']:
            c['condition'] = 'DECLARED_UNBOUND'
        else:
            c['condition'] = 'BOUND_VALIDATED'
    return {'paper': path, 'declarations': len(decls),
            'inventory': 'ESTABLISHED' if decls else 'INVENTORY_NOT_ESTABLISHED',
            'claims': claims, 'orphan_bindings': orphan_binds}

def self_test():
    import tempfile
    root = tempfile.mkdtemp()
    os.makedirs(os.path.join(root, 'dag/v2/nodes/ab'))
    node = {'id': 'DER-1', 'statement': 'x > 0', 'statement_sha256': 'a' * 64, 'revision': 3}
    json.dump(node, open(os.path.join(root, 'dag/v2/nodes/ab/n.json'), 'w'))
    h = canonical_span(['The value is positive.', '', ''])
    paper = '\n'.join([
        '# Fixture paper', '',
        f'<!-- claim: C-OK sha256={h} -->',
        'The value is positive.', '',
        f'<!-- bind: C-OK DER-1 sha256={"a" * 64} rev=3 role=direct -->',
        '', '## Next section', '',
        f'<!-- claim: C-UNBOUND sha256={canonical_span(["Nothing bound here.", ""])} -->',
        'Nothing bound here.', '',
        f'<!-- claim: C-PAPEREDIT sha256={"0" * 64} -->',
        'Edited after declaration.', '',
        f'<!-- claim: C-NODEEDIT sha256={canonical_span(["Points at a changed node."])} -->',
        'Points at a changed node.', '',
        f'<!-- bind: C-NODEEDIT DER-1 sha256={"b" * 64} rev=3 role=premise -->',
        f'<!-- bind: C-GHOST DER-999 sha256={"a" * 64} rev=1 role=direct -->',
    ])
    p = os.path.join(root, 'paper.md')
    open(p, 'w').write(paper)
    nodes = load_nodes(root)
    r = parse_paper(p, nodes)
    got = {cid: c['condition'] for cid, c in r['claims'].items()}
    expect = {'C-OK': 'BOUND_VALIDATED', 'C-UNBOUND': 'DECLARED_UNBOUND',
              'C-PAPEREDIT': 'BOUND_INVALID', 'C-NODEEDIT': 'BOUND_INVALID'}
    ok = got == expect and len(r['orphan_bindings']) == 1 and r['inventory'] == 'ESTABLISHED'
    empty = parse_paper(p, nodes) if False else None
    print('self-test conditions:', got)
    print('orphan bindings detected:', len(r['orphan_bindings']))
    print('SELF-TEST', 'PASS' if ok else 'FAIL')
    return 0 if ok else 1

def main():
    if '--self-test' in sys.argv:
        return self_test()
    root = sys.argv[1]
    nodes = load_nodes(root)
    reports = [parse_paper(p, nodes) for p in sys.argv[2:]]
    print(json.dumps(reports, indent=1, sort_keys=True))
    bad = any(c['condition'] == 'BOUND_INVALID' for r in reports for c in r['claims'].values()) or \
          any(r['orphan_bindings'] for r in reports)
    return 1 if bad else 0

if __name__ == '__main__':
    sys.exit(main())
