#!/usr/bin/env python3
"""Sprint 4 S4.3 completion: negative controls for the pilot bindings.

Builds a disposable estate containing the four real pilot nodes
(DER-45001..45004) plus DER-155 (the keyword-adjacent signed-graph
node), and a fixture paper binding Q-DUAL to DER-45001 with the real
pins. Each control mutates exactly one thing and asserts the parser's
verdict. The final control documents the integrity/correspondence
boundary: a binding to DER-155 with DER-155's true pins passes
binding-integrity validation, because integrity is not
correspondence; its rejection lives in the counterpart search receipt
(sprint4_s43_search_receipt.json), which this script verifies.

Usage: sprint4_s43_controls.py <repo_root>   (read-only; uses a temp dir)
Exit 0 iff every control behaves as specified.
"""
import hashlib, json, os, shutil, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sprint4_binding_parser import load_nodes, parse_paper, canonical_span, statement_digest

def node_file(root, nid):
    d = hashlib.sha256(nid.encode()).hexdigest()[:2]
    return os.path.join(root, 'dag/v2/nodes', d, nid.lower() + '.json')

def build(root):
    tmp = tempfile.mkdtemp()
    for nid in ('DER-45001', 'DER-45002', 'DER-45003', 'DER-45004', 'DER-155'):
        dst = node_file(tmp, nid)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copy(node_file(root, nid), dst)
    nodes = load_nodes(tmp)
    stmt_hash = nodes['DER-45001']['statement_sha256']
    span = ['The optimal coefficient equals the duality maximum.', '']
    decl = f'<!-- claim: Q-DUAL sha256={canonical_span(span)} -->'
    rev = nodes['DER-45001']['revision']
    bind = (f'<!-- bind: Q-DUAL DER-45001 sha256={stmt_hash} rev={rev} '
            f'role=direct evidence=receipts/q-dual.json -->')
    return tmp, nodes, decl, bind, span, stmt_hash

def verdict(tmp, nodes, lines):
    p = os.path.join(tmp, 'paper.md')
    open(p, 'w').write('\n'.join(lines))
    r = parse_paper(p, nodes)
    return r['claims'].get('Q-DUAL', {}).get('condition'), r

def main():
    root = sys.argv[1] if len(sys.argv) > 1 else '.'
    tmp, nodes, decl, bind, span, stmt_hash = build(root)
    base = ['# Fixture', '', decl] + span + [bind]
    results = {}
    c, _ = verdict(tmp, nodes, base)
    results['baseline_valid'] = c == 'BOUND_VALIDATED'
    c, _ = verdict(tmp, nodes, base[:-1] + [bind.replace('DER-45001', 'DER-45099')])
    results['wrong_node_identity_rejected'] = c == 'BOUND_INVALID'
    c, _ = verdict(tmp, nodes, base[:-1] + [bind.replace(f"rev={nodes['DER-45001']['revision']}", f"rev={nodes['DER-45001']['revision'] + 97}")])
    results['stale_revision_rejected'] = c == 'BOUND_INVALID'
    c, _ = verdict(tmp, nodes, ['# Fixture', '', decl, 'The optimal coefficient equals something else.', '', bind])
    results['modified_claim_statement_rejected'] = c == 'BOUND_INVALID'
    c, _ = verdict(tmp, nodes, base[:-1] + [bind.replace(stmt_hash, 'a' * 64)])
    results['incorrect_content_hash_rejected'] = c == 'BOUND_INVALID'
    c, _ = verdict(tmp, nodes, base[:-1] + [bind.replace('role=direct', 'role=keyword')])
    results['unsupported_role_rejected'] = c == 'BOUND_INVALID'
    n155 = nodes['DER-155']
    kw = (f"<!-- bind: Q-DUAL DER-155 sha256={n155['statement_sha256']} "
          f"rev={n155['revision']} role=direct evidence=receipts/q-dual.json -->")
    c, _ = verdict(tmp, nodes, base[:-1] + [kw])
    receipt_path = os.path.join(root, 'dag/documentation/sprint4_s43_search_receipt.json')
    receipt = json.load(open(receipt_path)) if os.path.exists(receipt_path) else {}
    rejected = any(cand.get('node') == 'DER-155' and cand.get('disposition') == 'REJECTED'
                   for cand in receipt.get('candidates', []))
    results['keyword_binding_passes_integrity_and_is_rejected_in_receipt'] = (c == 'BOUND_VALIDATED' and rejected)
    for k, v in results.items():
        print(f'  {k}: {"PASS" if v else "FAIL"}')
    ok = all(results.values())
    print('S4.3 CONTROLS', 'PASS' if ok else 'FAIL')
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
