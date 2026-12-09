"""Trace an imported TFQM derivation record in its cited Atlas and graph editions."""
import csv
import io
import json
import posixpath
import re
from urllib.parse import urlsplit

from anomalon.omega_engine.operations.operations.dag.taxonomy.tfqm_source_homes import registered_homes


IMPORTS = "atlas/reconstruction_tfqm.tsv"
LAYOUT = "dag/derivation_layout.tsv"
LANDING = "dag/derivations/tfqm/"
COMMIT = re.compile(r"[0-9a-f]{40}")
LINK = re.compile(r"\[`([^`]+)`\]\(([^)]+)\)")
GITHUB_BLOB = re.compile(r"/dbccpage/(omega_codex|theory_of_finite_quantum_mechanics)/blob/([0-9a-f]{40})/(.+)")


def _rows(tree, path):
    return csv.DictReader(io.StringIO(tree.read(path).decode(), newline=""), delimiter="\t")


def _one(rows, label):
    matches = list(rows)
    if len(matches) != 1:
        raise ValueError(f"Expected one {label}, found {len(matches)}")
    return matches[0]


def _oid_at(repo, revision, path):
    if not repo or not repo.resolve_commit(revision).is_ok:
        return None
    entries = repo.list_tree_blobs(revision, (path,))
    if not entries.is_ok:
        raise ValueError(f"Could not inspect {revision}:{path}")
    entry = entries.unwrap().get(path)
    if entry is None:
        return None
    if entry[0] not in ("100644", "100755"):
        raise ValueError(f"Historical citation is not a regular Git file: {revision}:{path}")
    return entry[1]


def _regular_at(repo, revision, path):
    if _oid_at(repo, revision, path) is None:
        return None
    result = repo.read_blob(revision, path)
    if not result.is_ok:
        raise ValueError(f"Could not read {revision}:{path}")
    return result.unwrap()


def _ledger_row(raw, path, revision, anchor, recorded_line, record, node_anchors):
    info = {"path": path, "revision": revision, "anchor": anchor, "recorded_line": recorded_line}
    if type(recorded_line) is not int or recorded_line < 1:
        raise ValueError(f"Invalid ledger coordinate for {record['record_id']} in {path}")
    if raw is None:
        return {**info, "line": None, "status": "historical_blob_unavailable"}, None
    text = raw.decode()
    token = f'<a id="{anchor}"></a>'
    if text.count(token) != 1:
        raise ValueError(f"Missing or ambiguous ledger anchor {anchor} in {path}")
    pos = text.index(token)
    physical = text.count("\n", 0, pos) + 1
    end = text.find("\n", pos)
    line = text[text.rfind("\n", 0, pos) + 1:end if end != -1 else len(text)].rstrip("\r")
    # The map was generated with str.splitlines(), which also counts Unicode
    # separators. GitHub line numbers count LF. Accept either exact coordinate.
    if physical != recorded_line:
        indexed = text.splitlines()
        if recorded_line > len(indexed) or indexed[recorded_line - 1] != line:
            raise ValueError(f"Wrong recorded line {recorded_line} for {anchor} in {path}; physical line {physical}")
    cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
    expected = [token + f"`{record['record_id']}`", *(f"`{record[key]}`" for key in ("local_id", "stage", "ledger_status"))]
    if len(cells) != 6 or cells[:4] != expected or re.findall(r"`([^`]+)`", cells[4]) != record["linked_nodes"]:
        raise ValueError(f"Ledger row disagrees with imported record {record['record_id']} in {path}")
    expected_nodes = [
        f"[`{node}`](#{node_anchors[node]})" if node in node_anchors else f"`{node}`"
        for node in record["linked_nodes"]
    ]
    if [token.strip() for token in cells[4].split(",") if token.strip()] != expected_nodes:
        raise ValueError(f"Wrong linked-node anchor in {path} for {record['record_id']}")
    link = LINK.fullmatch(cells[5])
    if not link or link[1] != record["file"]:
        raise ValueError(f"Derivation label disagrees with {record['record_id']} in {path}")
    return {**info, "line": physical, "status": "matched" if physical == recorded_line else "line_drift"}, link[2]


def _imported(tree, record):
    ids = record["linked_nodes"]
    wanted = {("record", record["record_id"]), *(("node", key) for key in ids)}
    selected = {}
    for row in _rows(tree, IMPORTS):
        key = row["type"], row["id"]
        if key not in wanted:
            continue
        if key in selected:
            raise ValueError(f"Duplicate {key} in {IMPORTS}")
        payload = json.loads(row["full_source_record"])
        status = payload["record_status" if key[0] == "record" else "status"]
        if (payload["id"], payload["stage"], status) != (key[1], row["stage"], row["status"]):
            raise ValueError(f"Inconsistent structured {key} in {IMPORTS}")
        selected[key] = row["source_revision"], payload
    key = ("record", record["record_id"])
    if key not in selected:
        raise ValueError(f"Missing imported derivation record {key[1]} in {IMPORTS}")
    rev, payload = selected[key]
    if not COMMIT.fullmatch(rev) or (
        payload["local_id"], payload["stage"], payload["record_status"], payload["existing_derivation_dag_ids"]
    ) != (record["local_id"], record["stage"], record["ledger_status"], ids):
        raise ValueError(f"Atlas and structured TFQM record disagree for {key[1]}")
    nodes = []
    for node_id in ids:
        node = selected.get(("node", node_id))
        if node is None:
            nodes.append({"id": node_id, "status": "unresolved_imported_reference"})
        elif node[0] != rev:
            raise ValueError(f"Conflicting imported revisions for {node_id}")
        else:
            nodes.append({"id": node_id, "status": "imported_node", "stage": node[1]["stage"],
                          "source_status": node[1]["status"], "statement": node[1]["statement"]})
    return rev, payload, nodes


def _pinned_link(href, recorded, upstream):
    url = urlsplit(href)
    match = GITHUB_BLOB.fullmatch(url.path)
    if url.scheme != "https" or url.netloc != "github.com" or url.query or url.fragment or not match or match[3] != recorded:
        raise ValueError(f"Unexpected pinned derivation citation {href}")
    if match[1] == "theory_of_finite_quantum_mechanics" and match[2] != upstream:
        raise ValueError(f"Unexpected upstream derivation revision {match[2]}")
    return match[1], match[2]


def _original_document(href, ledger, recorded, upstream, integrated_href):
    if urlsplit(href).scheme or urlsplit(href).netloc:
        repo, cited = _pinned_link(href, recorded, upstream)
        if repo == "omega_codex" and href != integrated_href:
            raise ValueError(f"Original and integrated Omega document pins disagree for {recorded}")
        return {"link": href, "repository": repo, "revision": cited, "path": recorded, "status": "pinned_reference"}
    # Some historical rows use a stage directory from an older Omega layout.
    # Retain its actual target without equating two paths on their filename.
    path = posixpath.normpath(posixpath.join(posixpath.dirname(ledger), href))
    return {"link": href, "path": path, "status": "recorded_relative_path" if path == recorded else "unverified_relative_target"}


def _document(tree, recorded, integrated_ledger, href, upstream, git_repo):
    parsed = urlsplit(href)
    if parsed.query or parsed.fragment or not recorded.startswith("dag/derivations/"):
        raise ValueError(f"Unrecognized derivation citation {href}")
    held = LANDING + recorded.removeprefix("dag/")
    cited_revision = pinned_blob = None
    local_pin = False
    if parsed.netloc or parsed.scheme:
        repo, cited_revision = _pinned_link(href, recorded, upstream)
        target = held if repo == "theory_of_finite_quantum_mechanics" else recorded
        if repo == "omega_codex":
            local_pin = True
            pinned_blob = _oid_at(git_repo, cited_revision, recorded)
    else:
        if href.startswith("/") or "\\" in href:
            raise ValueError(f"Expected a relative derivation citation: {href}")
        target = posixpath.normpath(posixpath.join(posixpath.dirname(integrated_ledger), href))
    layout = {}
    for row in _rows(tree, LAYOUT):
        old = row["previous_path"]
        if old in layout:
            raise ValueError(f"Duplicate derivation placement for {old}")
        layout[old] = row
    # Only the preserved upstream tree, an explicit Omega citation, and exact
    # registered moves can establish a local document. A basename proves nothing.
    starts = [held, recorded] if cited_revision or recorded in layout else [held]
    for start in starts:
        path, seen, moves = start, set(), []
        route = [path]
        while path in layout:
            if path in seen:
                raise ValueError(f"Cycle in derivation layout for {path}")
            seen.add(path)
            row = layout[path]
            moves.append({k: row[k] for k in ("previous_path", "current_path", "previous_git_blob", "kind")})
            path = row["current_path"]
            route.append(path)
        if target in route:
            break
    else:
        raise ValueError(f"Integrated citation does not resolve to the recorded derivation: {href}")
    oid = tree.paths.get(path)
    changed = any(move["previous_git_blob"] != oid for move in moves)
    doc = {"recorded_path": recorded, "integrated_link": href, "cited_revision": cited_revision,
           "current_path": path if oid else None, "git_blob": oid, "layout": moves,
           "status": "missing" if not oid else "changed" if changed else "relocated" if moves else "present"}
    if local_pin:
        doc["cited_git_blob"] = pinned_blob
        doc["cited_edition_status"] = ("historical_blob_unavailable" if pinned_blob is None else
                                       "current_document_missing" if oid is None else "matches" if pinned_blob == oid else "changed")
    return doc


def _locator(tree, bindings, language, value):
    path, _, declaration = value.partition("::")
    result = {"language": language, "reference": value, "declaration": declaration or None}
    if path.startswith("external:"):
        return {**result, "status": "external_reference"}
    if not path.endswith(".lean" if language == "lean" else ".rs"):
        return {**result, "status": "unresolved_reference"}
    current = bindings.current_path(path)
    role = "test_source" if "tests" in path.split("/") else "source"
    result.update(role=role, recorded_path=path, current_path=current if current in tree.paths else None)
    if current not in tree.paths:
        return {**result, "status": "missing"}
    status = "present_without_upstream_digest"
    if path != current:
        status = "placed_without_upstream_digest" if bindings.matches_edition(path, current) else "custody_mismatch"
    return {**result, "status": status, "git_blob": tree.paths[current], "current_sha256": tree.sha256(current),
            "governance": bindings.lookup(current)}


def trace_record(tree, section, bindings, selector, repo=None):
    record = _one((r for r in section["derivation_records"] if r["record_id"] == selector), f"TFQM derivation record {selector}")
    anchor = "tfqrec-" + selector.lower()
    source_rev = section["source_revision"]
    if not COMMIT.fullmatch(source_rev) or record["anchor"] != "tfqm-" + anchor:
        raise ValueError(f"Invalid TFQM revision or record anchor for {selector}")
    upstream, payload, nodes = _imported(tree, record)
    source = section["source_ledger"]
    linked = set(record["linked_nodes"])
    node_anchors = {}
    for node in section["part_i_nodes"]:
        if node["claim_id"] in linked:
            if node["claim_id"] in node_anchors or not node["anchor"].startswith("tfqm-"):
                raise ValueError(f"Ambiguous imported node anchor for {node['claim_id']}")
            node_anchors[node["claim_id"]] = node["anchor"]
    original_anchors = {node: label.removeprefix("tfqm-") for node, label in node_anchors.items()}
    original, original_href = _ledger_row(_regular_at(repo, source_rev, source), source, source_rev, anchor,
                                         record["archive_line"], record, original_anchors)
    integrated = section["integrated_ledger"]
    ledger, href = _ledger_row(tree.read(integrated), integrated, tree.revision, record["anchor"],
                              record["ledger_line"], record, node_anchors)
    if original_href:
        original["derivation_reference"] = _original_document(original_href, source, record["file"], upstream, href)
    return {"record_id": selector, "namespace": "tfqm_source_claims.derivation_records", "local_id": record["local_id"],
            "stage": record["stage"], "ledger_status": record["ledger_status"], "summary": payload["summary"],
            "obligation": payload["obligation"], "source_ledger": original, "integrated_ledger": ledger,
            "reconstruction": {"path": IMPORTS, "source_revision": upstream}, "imported_nodes": nodes,
            "derivation_document": _document(tree, record["file"], integrated, href, upstream, repo),
            "source_homes": registered_homes(tree, bindings, selector, linked),
            "source_locators": [_locator(tree, bindings, language, value)
                                for language, field in (("lean", "lean4"), ("rust", "rust")) for value in payload[field]]}
