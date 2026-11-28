"""Run source-specific checks through one registry and compare their sealed native results."""
import hashlib
import importlib
import json
from functools import lru_cache
from pathlib import Path
import subprocess

from custody import ROOT, EVIDENCE_REVISION, load_context, require, blob_at, bind_paths
from graph_checks import validate as check_graph
from published import PUBLISHED


def first_difference(expected, actual, field=""):
    if isinstance(expected, dict) and isinstance(actual, dict):
        for k in sorted(expected.keys() | actual.keys()):
            if k not in actual or k not in expected or expected[k] != actual[k]:
                return first_difference(expected.get(k), actual.get(k), f"{field}.{k}".strip("."))
    return f"{field}: expected {str(expected)[:180]}, received {str(actual)[:180]}"


def published_record(claim):
    rel = claim["record"]
    file = ROOT / rel
    data = file.read_bytes()
    oid = blob_at(ROOT.parents[1], claim.get("revision", EVIDENCE_REVISION), "experiments/computation/" + rel)
    require(oid and claim["git_blob"] == oid, f"{rel}: published record identity")
    observed = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    record = json.loads(data)
    if observed != oid:
        old = json.loads(subprocess.check_output(["git", "-C", str(ROOT.parents[1]), "cat-file", "blob", oid]))
        raise ValueError(f"{rel}: published evidence changed: {first_difference(old, record)}")
    return record


@lru_cache(maxsize=None)
def review_note_exists(reference):
    path, _, anchor = reference.partition("#")
    note = ROOT / path
    return note.is_file() and (not anchor or f'id="{anchor}"' in note.read_text(encoding="utf8"))


def routes_for(nodes, key):
    return {node["id"]: node["supplemental_evidence"][key] for node in nodes
            if key in node.get("supplemental_evidence", {})}


def validate_claims(graph, sources, claims, records):
    by_path = {r["path"]: r for r in sources}
    registered = {key for claim in claims.values() for key in claim.get("routes", {})}
    for name, claim in claims.items():
        record = records.get(name, {})
        if "authority_effect" in record:
            require(record["authority_effect"] == "None", name)
        for key, expected in claim.get("routes", {}).items():
            routes = {n: r for n, r in routes_for(graph["nodes"], key).items() if r.get("receipt") == name}
            require(set(routes) == set(expected), f"{name}: affected nodes")
            encoded = json.dumps(routes, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
            require(hashlib.sha256(encoded).hexdigest() == claim["route_sha256"][key], f"{name}: {key} route changed")
            for node, route in routes.items():
                require(route.get("authority_effect") == "None" and route.get("review_note") == expected[node]
                        and review_note_exists(expected[node]),
                        f"{node}: {key}")
        for check in claim.get("checks", []):
            package, member = check["check"].split(":")
            fn = getattr(importlib.import_module(package), member)
            try:
                if check["kind"] == "audit":
                    fn(PUBLISHED, graph, sources)
                else:
                    data = by_path if check["kind"] == "mapped_inputs" else sources
                    actual = fn(PUBLISHED, graph, data)
                    if actual != record["inputs"]:
                        raise ValueError(f"{name}: {first_difference(record['inputs'], actual)}")
            except (KeyError, ValueError, TypeError, OSError) as exc:
                raise ValueError(f"{check['check']}: {exc}") from exc
    for node in graph["nodes"]:
        for key, route in node.get("supplemental_evidence", {}).items():
            if route.get("receipt"):
                require(route["receipt"] in claims, f"unregistered receipt on {node['id']}: {key}")
                require(key in registered and node["id"] in claims[route["receipt"]].get("routes", {}).get(key, {}),
                        f"unregistered {node['id']} route {key}")


def run(mode, check_pdf_blobs=False):
    claims = json.loads((ROOT / "code/claims.json").read_bytes())
    historical = {p.relative_to(ROOT).as_posix() for p in (ROOT / "derivations").glob("*.json")}
    native_path = claims["@native"]["result"]
    historical.discard(native_path)
    require(historical == {k for k, c in claims.items() if c.get("record") == k},
            "unregistered or missing claim receipt")
    # Reject altered historical evidence before resolving large source collections.
    bind_paths(ROOT.parents[1], EVIDENCE_REVISION, ("experiments/computation/" + c["record"]
               for c in claims.values() if "record" in c))
    records = {name: published_record(claim) for name, claim in claims.items() if "record" in claim}
    graph, sources = load_context()
    requested = check_graph(ROOT, graph, sources)
    from native_imports import validate as check_native_imports
    check_native_imports(graph, sources)
    from checkout_sources import validate as check_checkout_sources
    checkout_counts = check_checkout_sources(graph, sources, check_blobs=mode != "validate")
    validate_claims(graph, sources, claims, records)
    if check_pdf_blobs:
        from claims.openai_overview import validate
        validate(PUBLISHED, graph, sources, check_pdf_blobs=True)
    from native_replay import verify
    native = verify(mode, graph, sources)
    return {"nodes": len(graph["nodes"]), "edges": len(graph["edges"]), "sources": len(sources),
            "mode": mode, "native": native, "checkout_versions": checkout_counts, "requested_source_review": requested,
            "semantic_review": "complete" if all(row["review_status"] == "reviewed_in_full"
                                                 for row in sources) else "incomplete"}
