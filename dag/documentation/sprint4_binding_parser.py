#!/usr/bin/env python3
"""Sprint 4 stage S4.2: claim declaration and binding parser/validator (v2).

Implements the Plan v3.2 (006) section 3 contract mechanically:
  <!-- claim: CLAIM_ID sha256=<paper claim hash> -->
  <!-- bind: CLAIM_ID NODE_ID sha256=<node statement hash> rev=<node revision> role=<role> [evidence=<ref>] -->

Rules enforced (corrective pass per the AMBER review of PR #2036):
- Markers must stand alone on their line; a marker sharing a line with
  other content is a diagnostic, never silently hashed away.
- Marker candidates that fail the strict syntax are detected and
  reported as MALFORMED; they never disappear from the inventory.
- Duplicate claim declarations in a paper and duplicate node IDs in the
  DAG are rejected with all locations reported; nothing is overwritten.
- A claim's span runs from its declaration to the next heading or
  declaration; the paper hash is sha256 over the canonicalized span
  (LF endings, trailing whitespace stripped, marker lines excluded).
- Node integrity is verified, not trusted: the DAG's statement digest
  contract is sha256 of the raw statement string (verified estate-wide
  in Sprint 1/2 work), and each bound node's statement is re-digested
  and compared with its stored statement_sha256 before its pin is read.
- Each binding is validated independently (existence, statement pin,
  revision pin, role vocabulary). Bindings may carry an evidence
  reference; evidence AVAILABILITY is reported per binding and is never
  equated with the role or with semantic support.
- Conditions: BOUND_VALIDATED / BOUND_INVALID (with reasons) /
  DECLARED_UNBOUND; orphan bindings and malformed markers are
  diagnostics. A paper with no declarations reports
  INVENTORY_NOT_ESTABLISHED.
- Modes: inventory (default) reports without failing on undeclared or
  unbound claims; --strict (the S4.3 pilot gate) additionally rejects
  empty inventories, unbound claims and bindings without evidence.
Hash equality establishes content stability, never mathematical
equivalence. A validated binding is an asserted binding.

Usage:
  sprint4_binding_parser.py [--strict] <repo_root> <paper.md> [more...]
  sprint4_binding_parser.py --self-test
Deterministic, stdlib only, read-only.
"""
import json, os, re, sys, glob, hashlib

ROLES = {'direct', 'premise', 'composition', 'specialization', 'example', 'counterexample', 'context'}
CLAIM_RE = re.compile(r'^<!--\s*claim:\s*([A-Za-z0-9\-]+)\s+sha256=([0-9a-f]{64})\s*-->$')
BIND_RE = re.compile(r'^<!--\s*bind:\s*([A-Za-z0-9\-]+)\s+([A-Za-z]+-[0-9]+)\s+sha256=([0-9a-f]{64})\s+rev=([0-9]+)\s+role=([a-z]+)(?:\s+evidence=(\S+))?\s*-->$')
CLAIM_RE_EMBED = re.compile(r'<!--\s*claim:\s*([A-Za-z0-9\-]+)\s+sha256=([0-9a-f]{64})\s*-->')
BIND_RE_EMBED = re.compile(r'<!--\s*bind:\s*([A-Za-z0-9\-]+)\s+([A-Za-z]+-[0-9]+)\s+sha256=([0-9a-f]{64})\s+rev=([0-9]+)\s+role=([a-z]+)(?:\s+evidence=(\S+))?\s*-->')
CLAIM_CAND = re.compile(r'<!--\s*claim:')
BIND_CAND = re.compile(r'<!--\s*bind:')
HEADING_RE = re.compile(r'^#{1,6}\s')

class DuplicateNodeError(Exception):
    pass

def statement_digest(statement):
    return hashlib.sha256(statement.encode('utf-8')).hexdigest()

def load_nodes(root):
    nodes, locations = {}, {}
    for p in sorted(glob.glob(os.path.join(root, 'dag/v2/nodes/*/*.json'))):
        d = json.load(open(p))
        if d['id'] in nodes:
            raise DuplicateNodeError(f"duplicate node id {d['id']}: {locations[d['id']]} and {p}")
        nodes[d['id']] = d
        locations[d['id']] = p
    return nodes

def canonical_span(lines):
    kept = [ln.rstrip() for ln in lines
            if not CLAIM_CAND.search(ln) and not BIND_CAND.search(ln)]
    return hashlib.sha256('\n'.join(kept).encode('utf-8')).hexdigest()

def parse_paper(path, nodes):
    lines = open(path, encoding='utf-8').read().split('\n')
    diagnostics = []
    decls = {}   # cid -> (declared_hash, line_index)
    binds = []
    for i, ln in enumerate(lines):
        s = ln.strip()
        is_claim, is_bind = CLAIM_CAND.search(ln), BIND_CAND.search(ln)
        if not (is_claim or is_bind):
            continue
        embedded = CLAIM_RE_EMBED.search(ln) or BIND_RE_EMBED.search(ln)
        if s != ln or not (CLAIM_RE.match(s) or BIND_RE.match(s)):
            if embedded:
                diagnostics.append({'line': i + 1, 'kind': 'MARKER_NOT_STANDALONE',
                                    'text': ln[:100]})
            else:
                diagnostics.append({'line': i + 1, 'kind': 'MALFORMED_MARKER', 'text': ln[:100]})
            continue
        m = CLAIM_RE.match(s)
        if m:
            cid = m.group(1)
            if cid in decls:
                diagnostics.append({'line': i + 1, 'kind': 'DUPLICATE_DECLARATION',
                                    'claim': cid, 'first_line': decls[cid][1] + 1})
            else:
                decls[cid] = (m.group(2), i)
            continue
        b = BIND_RE.match(s)
        binds.append({'claim': b.group(1), 'node': b.group(2), 'sha256': b.group(3),
                      'rev': int(b.group(4)), 'role': b.group(5),
                      'evidence': b.group(6), 'line': i + 1})
    claims = {}
    items = sorted(decls.items(), key=lambda kv: kv[1][1])
    for idx, (cid, (dhash, li)) in enumerate(items):
        end = len(lines)
        for j in range(li + 1, len(lines)):
            if HEADING_RE.match(lines[j]) or CLAIM_CAND.search(lines[j]):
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
            b['evidence_availability'] = 'RECORDED' if b['evidence'] else 'UNVERIFIED'
            if b['role'] not in ROLES:
                reasons.append(f"line {b['line']}: role '{b['role']}' not in vocabulary")
            node = nodes.get(b['node'])
            if node is None:
                reasons.append(f"line {b['line']}: node {b['node']} not in DAG")
                continue
            if statement_digest(node.get('statement', '')) != node.get('statement_sha256'):
                reasons.append(f"line {b['line']}: node {b['node']} record is stale - its statement does not digest to its stored statement_sha256")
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
            'claims': claims, 'orphan_bindings': orphan_binds, 'diagnostics': diagnostics}

def build_fixture(tmp):
    os.makedirs(os.path.join(tmp, 'dag/v2/nodes/ab'))
    stmt = 'x > 0'
    node = {'id': 'DER-1', 'statement': stmt, 'statement_sha256': statement_digest(stmt), 'revision': 3}
    json.dump(node, open(os.path.join(tmp, 'dag/v2/nodes/ab/n.json'), 'w'))
    stale = {'id': 'DER-2', 'statement': 'y < 0', 'statement_sha256': statement_digest('y > 0'), 'revision': 1}
    json.dump(stale, open(os.path.join(tmp, 'dag/v2/nodes/ab/n2.json'), 'w'))
    h_ok = canonical_span(['The value is positive.', '', ''])
    h_unbound = canonical_span(['Nothing bound here.', ''])
    lines = [
        '# Fixture paper', '',
        f'<!-- claim: C-OK sha256={h_ok} -->',
        'The value is positive.', '',
        f'<!-- bind: C-OK DER-1 sha256={statement_digest(stmt)} rev=3 role=direct evidence=receipts/c-ok.json -->',
        '', '## Next section', '',
        f'<!-- claim: C-UNBOUND sha256={h_unbound} -->',
        'Nothing bound here.', '',
        f'<!-- claim: C-PAPEREDIT sha256={"0" * 64} -->',
        'Edited after declaration.', '',
        f'<!-- claim: C-NODEEDIT sha256={canonical_span(["Points at a changed node.", ""])} -->',
        'Points at a changed node.', '',
        f'<!-- bind: C-NODEEDIT DER-1 sha256={"b" * 64} rev=3 role=premise -->',
        f'<!-- claim: C-STALE sha256={canonical_span(["Bound to a stale node record.", ""])} -->',
        'Bound to a stale node record.', '',
        f'<!-- bind: C-STALE DER-2 sha256={statement_digest("y > 0")} rev=1 role=direct -->',
        f'<!-- claim: C-REV sha256={canonical_span(["Bound at the wrong revision.", ""])} -->',
        'Bound at the wrong revision.', '',
        f'<!-- bind: C-REV DER-1 sha256={statement_digest(stmt)} rev=2 role=direct -->',
        f'<!-- claim: C-ROLE sha256={canonical_span(["Bound with a bad role.", ""])} -->',
        'Bound with a bad role.', '',
        f'<!-- bind: C-ROLE DER-1 sha256={statement_digest(stmt)} rev=3 role=sideways -->',
        f'<!-- claim: C-MISSING sha256={canonical_span(["Bound to a missing node.", ""])} -->',
        'Bound to a missing node.', '',
        f'<!-- bind: C-MISSING DER-999 sha256={statement_digest(stmt)} rev=1 role=direct -->',
        f'<!-- claim: C-DUP sha256={canonical_span(["First declaration.", ""])} -->',
        'First declaration.', '',
        f'<!-- claim: C-DUP sha256={canonical_span(["Second declaration."])} -->',
        'Second declaration.', '',
        '<!-- claim: C-MALFORMED sha256=invalid -->',
        'Text after a malformed declaration.', '',
        f'<!-- claim: C-MIXED sha256={canonical_span(["A valid claim with one good and one malformed bind.", ""])} -->',
        'A valid claim with one good and one malformed bind.', '',
        f'<!-- bind: C-MIXED DER-1 sha256={statement_digest(stmt)} rev=3 role=direct -->',
        '<!-- bind: C-MIXED DER-1 sha256=invalid rev=3 role=direct -->',
        'Inline math shares a line. <!-- bind: C-OK DER-1 sha256=' + statement_digest(stmt) + ' rev=3 role=context -->',
        f'<!-- bind: C-GHOST DER-1 sha256={statement_digest(stmt)} rev=3 role=direct -->',
    ]
    p = os.path.join(tmp, 'paper.md')
    open(p, 'w').write('\n'.join(lines))
    empty = os.path.join(tmp, 'empty.md')
    open(empty, 'w').write('# No claims here.\n\nJust prose.\n')
    return p, empty

def self_test():
    import tempfile
    root = tempfile.mkdtemp()
    paper, empty = build_fixture(root)
    nodes = load_nodes(root)
    r = parse_paper(paper, nodes)
    got = {cid: c['condition'] for cid, c in r['claims'].items()}
    expect = {'C-OK': 'BOUND_VALIDATED', 'C-UNBOUND': 'DECLARED_UNBOUND',
              'C-PAPEREDIT': 'BOUND_INVALID', 'C-NODEEDIT': 'BOUND_INVALID',
              'C-STALE': 'BOUND_INVALID', 'C-REV': 'BOUND_INVALID',
              'C-ROLE': 'BOUND_INVALID', 'C-MISSING': 'BOUND_INVALID',
              'C-MIXED': 'BOUND_VALIDATED', 'C-DUP': 'DECLARED_UNBOUND'}
    kinds = {d['kind'] for d in r['diagnostics']}
    checks = {
        'conditions': got == expect,
        'duplicate_diagnostic': 'DUPLICATE_DECLARATION' in kinds,
        'malformed_diagnostics': 'MALFORMED_MARKER' in kinds,
        'not_standalone_diagnostic': 'MARKER_NOT_STANDALONE' in kinds,
        'orphan_binding': len(r['orphan_bindings']) == 1,
        'mixed_claim_still_validated_but_malformed_bind_reported': got.get('C-MIXED') == 'BOUND_VALIDATED' and 'MALFORMED_MARKER' in kinds,
        'empty_inventory': parse_paper(empty, nodes)['inventory'] == 'INVENTORY_NOT_ESTABLISHED',
        'evidence_recorded': r['claims']['C-OK']['bindings'][0]['evidence_availability'] == 'RECORDED',
    }
    # duplicate node id rejection
    os.makedirs(os.path.join(root, 'dag/v2/nodes/cd'), exist_ok=True)
    json.dump({'id': 'DER-1', 'statement': 'z', 'statement_sha256': statement_digest('z'), 'revision': 1},
              open(os.path.join(root, 'dag/v2/nodes/cd/dup.json'), 'w'))
    try:
        load_nodes(root)
        checks['duplicate_node_rejected'] = False
    except DuplicateNodeError:
        checks['duplicate_node_rejected'] = True
    for k, v in checks.items():
        print(f'  {k}: {"PASS" if v else "FAIL"}')
    ok = all(checks.values())
    print('SELF-TEST', 'PASS' if ok else 'FAIL')
    return 0 if ok else 1

def main(argv):
    if '--self-test' in argv:
        return self_test()
    strict = '--strict' in argv
    args = [a for a in argv[1:] if not a.startswith('--')]
    if len(args) < 2:
        print('usage: sprint4_binding_parser.py [--strict] <repo_root> <paper.md> [more...]', file=sys.stderr)
        return 2
    root, papers = args[0], args[1:]
    try:
        nodes = load_nodes(root)
    except DuplicateNodeError as ex:
        print(f'DUPLICATE NODE: {ex}', file=sys.stderr)
        return 1
    reports = [parse_paper(p, nodes) for p in papers]
    print(json.dumps(reports, indent=1, sort_keys=True))
    fail = False
    for r in reports:
        if r['diagnostics'] or r['orphan_bindings']:
            fail = True
        for c in r['claims'].values():
            if c['condition'] == 'BOUND_INVALID':
                fail = True
            if strict and c['condition'] == 'DECLARED_UNBOUND':
                fail = True
            if strict and any(b.get('evidence_availability') != 'RECORDED' for b in c['bindings']):
                fail = True
        if strict and r['inventory'] != 'ESTABLISHED':
            fail = True
    return 1 if fail else 0

if __name__ == '__main__':
    sys.exit(main(sys.argv))
