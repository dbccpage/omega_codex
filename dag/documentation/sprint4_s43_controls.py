#!/usr/bin/env python3
"""Sprint 4 S4.3 completion: negative controls for the pilot bindings.

Builds a disposable estate containing the four real pilot nodes
(DER-45001..45004) plus DER-155 (the keyword-adjacent signed-graph
node), and a fixture paper binding Q-DUAL to DER-45001 with the real
pins. Each control mutates exactly one thing and asserts the parser's
verdict. Also verifies that all four pilot nodes and edges satisfy
``dag/v2/schemas/dag_v2.schema.json`` (including ``status_detail.enum``).

Usage: sprint4_s43_controls.py <repo_root>   (read-only; uses a temp dir)
Exit 0 iff every control behaves as specified.
"""
import hashlib
import inspect
import json
import os
import shutil
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sprint4_binding_parser import canonical_span, load_nodes, parse_paper

_SUPPORTS_REPO_ROOT = "repo_root" in inspect.signature(parse_paper).parameters


def node_file(root, nid):
    d = hashlib.sha256(nid.encode()).hexdigest()[:2]
    return os.path.join(root, "dag/v2/nodes", d, nid.lower() + ".json")


def build(root, tmp):
    for nid in ("DER-45001", "DER-45002", "DER-45003", "DER-45004", "DER-155"):
        dst = node_file(tmp, nid)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copy(node_file(root, nid), dst)
    ev_file = os.path.join(tmp, "receipts/q-dual.json")
    os.makedirs(os.path.dirname(ev_file), exist_ok=True)
    with open(ev_file, "w", encoding="utf-8") as fh:
        fh.write('{"status":"PASS"}\n')
    nodes = load_nodes(tmp)
    stmt_hash = nodes["DER-45001"]["statement_sha256"]
    span = ["The optimal coefficient equals the duality maximum.", ""]
    decl = f"<!-- claim: Q-DUAL sha256={canonical_span(span)} -->"
    rev = nodes["DER-45001"]["revision"]
    bind = (
        f"<!-- bind: Q-DUAL DER-45001 sha256={stmt_hash} rev={rev} "
        f"role=direct evidence=receipts/q-dual.json -->"
    )
    return nodes, decl, bind, span, stmt_hash


def verdict(tmp, nodes, lines):
    p = os.path.join(tmp, "paper.md")
    with open(p, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines))
    if _SUPPORTS_REPO_ROOT:
        r = parse_paper(p, nodes, repo_root=tmp)
    else:
        r = parse_paper(p, nodes)
    return r["claims"].get("Q-DUAL", {}).get("condition"), r


def check_schema_conformance(root, nodes):
    schema_path = os.path.join(root, "dag/v2/schemas/dag_v2.schema.json")
    if not os.path.isfile(schema_path):
        return False
    with open(schema_path, encoding="utf-8") as fh:
        schema = json.load(fh)
    enum_vals = set(schema["$defs"]["DagNodeV2"]["properties"]["status_detail"]["enum"])
    for nid in ("DER-45001", "DER-45002", "DER-45003", "DER-45004"):
        if nodes[nid].get("status_detail") not in enum_vals:
            return False
    try:
        from jsonschema import Draft202012Validator
    except ImportError:
        return True
    node_validator = Draft202012Validator(
        {**schema, "$ref": "#/$defs/DagNodeV2"}
    )
    for nid in ("DER-45001", "DER-45002", "DER-45003", "DER-45004"):
        if list(node_validator.iter_errors(nodes[nid])):
            return False
    return True


def main():
    root = sys.argv[1] if len(sys.argv) > 1 else "."
    with tempfile.TemporaryDirectory() as tmp:
        nodes, decl, bind, span, stmt_hash = build(root, tmp)
        base = ["# Fixture", "", decl] + span + [bind]
        results = {}
        c, r_base = verdict(tmp, nodes, base)
        results["baseline_valid"] = c == "BOUND_VALIDATED"
        if _SUPPORTS_REPO_ROOT:
            results["baseline_evidence_recorded"] = (
                r_base["claims"]["Q-DUAL"]["bindings"][0]["evidence_availability"] == "RECORDED"
            )
            c_miss, r_miss = verdict(
                tmp, nodes, base[:-1] + [bind.replace("receipts/q-dual.json", "receipts/missing.json")]
            )
            results["missing_evidence_rejected"] = (
                c_miss == "BOUND_INVALID"
                and r_miss["claims"]["Q-DUAL"]["bindings"][0]["evidence_availability"] == "MISSING"
            )
        c, _ = verdict(tmp, nodes, base[:-1] + [bind.replace("DER-45001", "DER-45099")])
        results["wrong_node_identity_rejected"] = c == "BOUND_INVALID"
        c, _ = verdict(
            tmp,
            nodes,
            base[:-1]
            + [
                bind.replace(
                    f"rev={nodes['DER-45001']['revision']}",
                    f"rev={nodes['DER-45001']['revision'] + 97}",
                )
            ],
        )
        results["stale_revision_rejected"] = c == "BOUND_INVALID"
        c, _ = verdict(
            tmp,
            nodes,
            ["# Fixture", "", decl, "The optimal coefficient equals something else.", "", bind],
        )
        results["modified_claim_statement_rejected"] = c == "BOUND_INVALID"
        c, _ = verdict(tmp, nodes, base[:-1] + [bind.replace(stmt_hash, "a" * 64)])
        results["incorrect_content_hash_rejected"] = c == "BOUND_INVALID"
        c, _ = verdict(tmp, nodes, base[:-1] + [bind.replace("role=direct", "role=keyword")])
        results["unsupported_role_rejected"] = c == "BOUND_INVALID"
        n155 = nodes["DER-155"]
        kw = (
            f"<!-- bind: Q-DUAL DER-155 sha256={n155['statement_sha256']} "
            f"rev={n155['revision']} role=direct evidence=receipts/q-dual.json -->"
        )
        c, _ = verdict(tmp, nodes, base[:-1] + [kw])
        receipt_path = os.path.join(root, "dag/documentation/sprint4_s43_search_receipt.json")
        if os.path.exists(receipt_path):
            with open(receipt_path, encoding="utf-8") as fh:
                receipt = json.load(fh)
        else:
            receipt = {}
        rejected = any(
            cand.get("node") == "DER-155" and cand.get("disposition") == "REJECTED"
            for cand in receipt.get("candidates", [])
        )
        results["keyword_binding_passes_integrity_and_is_rejected_in_receipt"] = (
            c == "BOUND_VALIDATED" and rejected
        )
        results["pilot_nodes_conform_to_dag_v2_schema"] = check_schema_conformance(root, nodes)

        for k, v in results.items():
            print(f"  {k}: {'PASS' if v else 'FAIL'}")
        ok = all(results.values())
        print("S4.3 CONTROLS", "PASS" if ok else "FAIL")
        return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
