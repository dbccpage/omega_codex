# code bundle for loose/experiments/chalmers_gr_sr_qm_qualia_review/omega_codex_taxonomy_design

Part 1. Unique sources: 4.

## `experiments/chalmers_gr_sr_qm_qualia_review/omega_codex_taxonomy_design/omega_taxonomy_design_v0_2/catalog/rebuild_catalog.py.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/omega_codex_taxonomy_design/omega_taxonomy_design_v0_2/catalog/rebuild_catalog.py`
- sha256: `59ca4a542f2a97046f252342d440cc04ad49606e97a7808785d8d43d0dfe842d`
- words: 1274

```python
#!/usr/bin/env python3
"""Rebuild an inventory-only Omega Codex catalog from 18 supplied exports.

Usage:
  python3 rebuild_catalog.py --input-dir /path/to/upload --output-dir /path/to/catalog

Only the Python standard library is used. Inputs are never changed. Output has
no wall-clock timestamps and is deterministic for identical input bytes and
script bytes. The script does not inspect repository sources, infer graph edges,
verify proofs, merge source IDs, or promote any reported status.
"""

from __future__ import annotations

import argparse
import collections
import csv
import hashlib
import io
import json
import pathlib
import re
import sys


SOURCE_FILES = (
    "artifact_references.tsv", "atlas_relocations.tsv", "dag_subjects.tsv",
    "derivation_folders.tsv", "estate_folders.tsv", "file_estate.tsv",
    "inherited_discharges.json", "inventory_comparison.json",
    "inventory_path_differences.tsv", "lean_migration_binding_audit.tsv",
    "lean_source_bindings.tsv", "normal_form_sources.tsv", "reviews.json",
    "source_ids.tsv", "source_stage_topics.json", "subject_claims.tsv",
    "summary.json", "vocabulary.json",
)
EXPECTED_COUNTS = {
    "dag_subjects.tsv": 4796,
    "reviews.json": 4461,
    "inherited_discharges.json": 335,
    "subject_claims.tsv": 11085,
    "vocabulary.json": 89,
    "artifact_references.tsv": 4663,
    "source_ids.tsv": 1026,
    "lean_source_bindings.tsv": 967,
}
SUBJECT_FIELDS = (
    "system", "code", "subject_key", "label", "subject_role", "topic_review",
)
SCOPE = "inventory-only"
SCHEMA_VERSION = "omega-inventory-0.1"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_index(records, key, filename):
    index = {}
    for ordinal, row in enumerate(records, start=1):
        value = row[key]
        require(value and value not in index, f"Duplicate/empty {key} in {filename}: {value!r}")
        index[value] = (ordinal, row)
    return index


def split_ids(value):
    return value.split(",") if value else []


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def json_bytes(value, *, pretty=False):
    if pretty:
        return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode("utf-8")
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")


def write_json(path, value):
    path.write_bytes(json_bytes(value, pretty=True))


def write_jsonl(path, rows):
    with path.open("wb") as handle:
        for row in rows:
            handle.write(json_bytes(row))


def revision_mentions(value):
    """Report source metadata fields; never designate a common dataset revision."""
    found = collections.defaultdict(set)

    def walk(obj):
        if isinstance(obj, dict):
            for key, val in obj.items():
                if ("revision" in key or key.endswith("commit")) and isinstance(val, str) and val:
                    found[key].add(val)
                walk(val)
        elif isinstance(obj, list):
            for val in obj:
                walk(val)

    walk(value)
    return {key: sorted(values) for key, values in sorted(found.items())}


def build(input_dir, output_dir):
    data, source_manifest = {}, []
    for filename in SOURCE_FILES:
        path = input_dir / filename
        raw = path.read_bytes()
        text = raw.decode("utf-8")
        entry = {"filename": filename, "bytes": len(raw), "sha256": sha256(raw)}
        if filename.endswith(".tsv"):
            reader = csv.DictReader(io.StringIO(text), delimiter="\t")
            value = list(reader)
            require(reader.fieldnames is not None, f"Missing TSV header: {filename}")
            for ordinal, row in enumerate(value, start=1):
                require(None not in row and None not in row.values(), f"Ragged TSV row {ordinal}: {filename}")
            entry.update({"format": "tsv", "record_count": len(value), "columns": reader.fieldnames})
        else:
            value = json.loads(text)
            entry.update({"format": "json", "top_level_type": type(value).__name__})
            if isinstance(value, list):
                entry["record_count"] = len(value)
            else:
                entry["record_count"] = None
                entry["top_level_key_count"] = len(value)
                entry["top_level_keys"] = sorted(value)
        if filename in EXPECTED_COUNTS:
            require(len(value) == EXPECTED_COUNTS[filename], f"Unexpected snapshot count for {filename}: {len(value)}")
        entry["reported_revision_fields"] = revision_mentions(value)
        source_manifest.append(entry)
        data[filename] = value

    nodes = unique_index(data["dag_subjects.tsv"], "dag_id", "dag_subjects.tsv")
    reviews = unique_index(data["reviews.json"], "dag_id", "reviews.json")
    inherited = unique_index(data["inherited_discharges.json"], "dag_id", "inherited_discharges.json")
    vocabulary = unique_index(data["vocabulary.json"], "key", "vocabulary.json")
    node_ids = set(nodes)
    require(not (set(reviews) & set(inherited)), "Review and inherited record sets overlap")
    require(set(reviews) | set(inherited) == node_ids, "Review and inherited records do not exactly cover canonical IDs")
    digest_by_node = {}
    for filename, records in (("reviews.json", reviews), ("inherited_discharges.json", inherited)):
        for dag_id, (ordinal, row) in records.items():
            digest = row["statement_sha256"]
            require(re.fullmatch(r"[0-9a-f]{64}", digest) is not None, f"Malformed reported digest: {dag_id}")
            digest_by_node[dag_id] = {
                "sha256": digest,
                "source_file": filename,
                "source_record_number": ordinal,
                "binding": "reported-digest-only; statement bytes unavailable",
            }
    inherited_source_digest_matches = 0
    inherited_source_digest_mismatches = []
    for dag_id, (_, row) in inherited.items():
        require(row["source_id"] in node_ids, f"Unknown inherited source ID: {dag_id}")
        if row["source_statement_sha256"] == digest_by_node[row["source_id"]]["sha256"]:
            inherited_source_digest_matches += 1
        else:
            inherited_source_digest_mismatches.append(dag_id)

    assignments_by_node = collections.defaultdict(list)
    assignments_by_subject = collections.defaultdict(list)
    assignment_keys = set()
    for ordinal, row in enumerate(data["subject_claims.tsv"], start=1):
        dag_id, subject = row["dag_id"], row["subject_key"]
        require(dag_id in node_ids, f"Unknown subject-assignment DAG ID: {dag_id}")
        require(subject in vocabulary, f"Unknown subject key: {subject}")
        require(row["subject_role"] in ("primary", "secondary"), f"Unknown subject role: {row['subject_role']}")
        key = (dag_id, subject, row["subject_role"])
        require(key not in assignment_keys, f"Duplicate subject assignment: {key}")
        assignment_keys.add(key)
        assignment = {field: row[field] for field in SUBJECT_FIELDS}
        assignment.update({"source_file": "subject_claims.tsv", "source_record_number": ordinal})
        assignments_by_node[dag_id].append(assignment)
        assignments_by_subject[subject].append({
            "dag_id": dag_id, "subject_role": row["subject_role"],
            "source_record_number": ordinal,
        })
    for dag_id, (_, row) in nodes.items():
        actual = {(a["subject_key"], a["subject_role"]) for a in assignments_by_node[dag_id]}
        expected = {(row["primary"], "primary")} if row["primary"] else set()
        expected.update((subject, "secondary") for subject in split_ids(row["secondary"]))
        require(actual == expected, f"Subject assignments disagree with dag_subjects row: {dag_id}")

    artifacts_by_node = collections.defaultdict(list)
    artifact_catalog = []
    artifact_join_count = 0
    for ordinal, row in enumerate(data["artifact_references.tsv"], start=1):
        referenced = split_ids(row["dag_ids"])
        require(len(referenced) == int(row["id_count"]), f"Artifact ID count mismatch: row {ordinal}")
        require(len(referenced) == len(set(referenced)), f"Repeated ID within artifact row {ordinal}")
        require(set(referenced) <= node_ids, f"Unknown artifact DAG IDs: row {ordinal}")
        artifact_catalog.append({
            "schema_version": SCHEMA_VERSION,
            "source_file": "artifact_references.tsv", "source_record_number": ordinal,
            "artifact_reference_row": row, "referencing_dag_ids": referenced,
            "exact_symbol_binding": None, "binding_scope": "reported-file-role",
            "verification_scope": SCOPE,
        })
        for dag_id in referenced:
            artifacts_by_node[dag_id].append({
                "source_file": "artifact_references.tsv", "source_record_number": ordinal,
                "path": row["path"], "current_path": row["current_path"],
                "artifact_role": row["artifact_role"], "resolution": row["resolution"],
                "exact_symbol_binding": None, "binding_scope": "reported-file-role",
            })
            artifact_join_count += 1

    modules_by_node = collections.defaultdict(list)
    module_join_count = 0
    for ordinal, row in enumerate(data["lean_source_bindings.tsv"], start=1):
        referenced = split_ids(row["referencing_dag_ids"])
        require(set(referenced) <= node_ids, f"Unknown module-binding DAG IDs: row {ordinal}")
        for dag_id in referenced:
            modules_by_node[dag_id].append({
                "source_file": "lean_source_bindings.tsv", "source_record_number": ordinal,
                "reported_binding_row": row, "exact_symbol_binding": None,
                "binding_scope": "reported-module-and-source-digest",
                "verification_scope": SCOPE,
            })
            module_join_count += 1

    node_catalog = []
    for dag_id in sorted(node_ids):
        ordinal, row = nodes[dag_id]
        node_catalog.append({
            "schema_version": SCHEMA_VERSION, "namespace": "omega_codex",
            "dag_id": dag_id, "source_file": "dag_subjects.tsv",
            "source_record_number": ordinal, "dag_subjects_row": row,
            "reported_statement_digest": digest_by_node[dag_id],
            "review_record": reviews[dag_id][1] if dag_id in reviews else None,
            "inherited_discharge_record": inherited[dag_id][1] if dag_id in inherited else None,
            "subject_assignments": assignments_by_node[dag_id],
            "artifact_bindings": artifacts_by_node[dag_id],
            "reported_lean_module_bindings": modules_by_node[dag_id],
            "Terms": None, "holds_on": None, "dependency_rank": None,
            "typed_transition_ids": None, "verification_scope": SCOPE,
            "unknown_fields_note": "Null means absent from these metadata exports, not empty or discharged.",
        })

    subjects = []
    for subject in sorted(vocabulary):
        ordinal, row = vocabulary[subject]
        assignments = assignments_by_subject[subject]
        assigned_ids = sorted({a["dag_id"] for a in assignments})
        subjects.append({
            "subject_key": subject, "vocabulary_record": row,
            "vocabulary_source_file": "vocabulary.json", "vocabulary_source_record_number": ordinal,
            "assigned_dag_ids": assigned_ids, "assigned_dag_id_count": len(assigned_ids),
            "assignment_count": len(assignments),
            "assignments_by_role": dict(sorted(collections.Counter(a["subject_role"] for a in assignments).items())),
            "assignments": assignments, "verification_scope": SCOPE,
        })

    source_catalog, source_keys = [], set()
    same_id_reference_count = 0
    for ordinal, row in enumerate(data["source_ids.tsv"], start=1):
        key = (row["namespace"], row["source_id"])
        require(all(key) and key not in source_keys, f"Duplicate/empty qualified source identity: {key}")
        source_keys.add(key)
        same_id = row["same_id_in_canonical_graph"]
        require(not same_id or same_id in node_ids, f"Unknown reported canonical same-ID: {same_id}")
        same_id_reference_count += bool(same_id)
        source_catalog.append({
            "schema_version": SCHEMA_VERSION,
            "qualified_source_id": row["namespace"] + ":" + row["source_id"],
            "identity": {"namespace": row["namespace"], "source_id": row["source_id"]},
            "source_file": "source_ids.tsv", "source_record_number": ordinal,
            "source_ids_row": row, "canonical_identity_merge": None,
            "identity_note": "Namespace-qualified source identity; no canonical identity or semantic equivalence inferred.",
            "verification_scope": SCOPE,
        })
    source_catalog.sort(key=lambda row: (row["identity"]["namespace"], row["identity"]["source_id"]))

    require(data["summary.json"]["canonical_nodes"] == len(nodes), "Summary node count mismatch")
    no_subject_nodes = sorted(node_ids - set(a["dag_id"] for a in data["subject_claims.tsv"]))
    validation = {
        "schema_version": SCHEMA_VERSION,
        "status": "PASS", "verification_scope": SCOPE,
        "checks": {
            "source_file_count": len(SOURCE_FILES), "node_count": len(node_catalog),
            "unique_canonical_ids": len(node_ids), "review_record_count": len(reviews),
            "inherited_record_count": len(inherited), "reported_digest_coverage": len(digest_by_node),
            "inherited_source_digest_matches": inherited_source_digest_matches,
            "inherited_source_digest_mismatch_ids": inherited_source_digest_mismatches,
            "vocabulary_entries": len(subjects), "subject_assignment_rows": len(assignment_keys),
            "nodes_without_subject_assignments": len(no_subject_nodes),
            "artifact_role_reference_rows": len(artifact_catalog), "artifact_node_joins": artifact_join_count,
            "lean_module_source_binding_rows": len(data["lean_source_bindings.tsv"]),
            "lean_module_node_joins": module_join_count,
            "namespace_qualified_source_records": len(source_catalog),
            "source_same_id_references_without_merge": same_id_reference_count,
            "inferred_edges": 0, "promoted_statuses": 0, "inferred_exact_symbols": 0,
        },
        "notes": [
            "PASS concerns parsing, IDs, counts, and metadata joins only.",
            "All dag_subjects rows and reported status strings are preserved unchanged.",
            "Reported digests are not recomputed statement digests: statement source bytes are absent.",
            "Recorded source-digest equality is a metadata comparison, not a replay or proof check.",
            "Source-only and same-id-only records remain separate namespace-qualified records.",
        ],
        "unassigned_subject_dag_ids": no_subject_nodes,
    }
    manifest = {
        "schema_version": SCHEMA_VERSION, "verification_scope": SCOPE,
        "scope": {
            "description": "Eighteen supplied TSV/JSON metadata exports; not an inspected repository checkout.",
            "single_git_revision_established": False,
            "revision_policy": "Keep each file's reported revisions separately. Do not assign one revision to the whole dataset.",
            "canonical_graph_source_bytes_present": False,
            "graph_edge_records_present": False,
            "reported_canonical_node_count": data["summary.json"]["canonical_nodes"],
            "reported_canonical_edge_count": data["summary.json"]["canonical_edges"],
            "reported_dag_sha256_lf": data["summary.json"]["dag_sha256_lf"],
            "proof_source_inspection": False, "verification_runs_executed": False,
        },
        "source_files": source_manifest,
        "importer": {"filename": "rebuild_catalog.py", "sha256": sha256(pathlib.Path(__file__).read_bytes())},
        "record_number_convention": "One-based data record number; TSV header is not counted.",
        "source_vocabulary_policy": "Preserve original entries and regexes; do not rerun title-pattern classification.",
        "outputs": [
            "node_catalog.jsonl", "subjects.json", "artifact_catalog.jsonl",
            "source_catalog.jsonl", "source_manifest.json", "build_validation.json",
        ],
    }

    output_dir.mkdir(parents=True, exist_ok=True)
    write_jsonl(output_dir / "node_catalog.jsonl", node_catalog)
    write_json(output_dir / "subjects.json", {"schema_version": SCHEMA_VERSION, "verification_scope": SCOPE, "subjects": subjects})
    write_jsonl(output_dir / "artifact_catalog.jsonl", artifact_catalog)
    write_jsonl(output_dir / "source_catalog.jsonl", source_catalog)
    write_json(output_dir / "source_manifest.json", manifest)
    write_json(output_dir / "build_validation.json", validation)
    print(json.dumps({"status": validation["status"], **validation["checks"]}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-dir", type=pathlib.Path, required=True)
    parser.add_argument("--output-dir", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parent)
    args = parser.parse_args()
    try:
        build(args.input_dir, args.output_dir)
    except (OSError, ValueError, KeyError) as error:
        print(f"Catalog build failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

```

## `experiments/chalmers_gr_sr_qm_qualia_review/omega_codex_taxonomy_design/omega_taxonomy_design_v0_2/reviews/first_implementation_data/build_audit.py.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/omega_codex_taxonomy_design/omega_taxonomy_design_v0_2/reviews/first_implementation_data/build_audit.py`
- sha256: `79ddc5b321f412ab1e50820080101ea52e9f7819f505de8dc0deb47b2c0afbab`
- words: 2055

```python
"""Portable read-only audit. Dependency: PyYAML (see requirements.txt)."""
from pathlib import Path
import argparse
import collections
import csv
import hashlib
import json
import re
import subprocess
import sys
try:
    import yaml
except ImportError as error:
    raise SystemExit('PyYAML is required; install the accompanying requirements.txt in your Python environment.') from error

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--input-dir', type=Path, required=True,
                    help='Directory containing the first-implementation exports (the TSV/YAML/Markdown inputs are read; HTML/SVG remain untouched).')
parser.add_argument('--original-input-dir', type=Path, required=True,
                    help='Directory containing the prior 18 exports, including dag_subjects.tsv, source_ids.tsv and summary.json.')
parser.add_argument('--output-dir', type=Path, required=True,
                    help='Destination for audit artifacts; input files are never modified.')
parser.add_argument('--ui-decoded-dir', type=Path,
                    help='Optional directory containing snapshot_decoded.json and edition_decoded.json; runs crosscheck_ui.py after extraction.')
args = parser.parse_args()
SOURCE = args.input_dir.resolve()
ORIGINAL = args.original_input_dir.resolve()
OUT = args.output_dir.resolve()
if OUT == SOURCE or OUT == ORIGINAL:
    parser.error('--output-dir must differ from both input directories')
OUT.mkdir(parents=True, exist_ok=True)

def table(name, base=None):
    with ((base or SOURCE) / name).open(encoding='utf-8', newline='') as stream:
        return list(csv.DictReader(stream, delimiter='\t'))

def parsed(value):
    return json.loads(value) if value else None

def digest(value):
    if not isinstance(value, bytes):
        value = value.encode('utf-8')
    return hashlib.sha256(value).hexdigest()

def canon(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':'))

def counts(rows, key):
    return dict(sorted(collections.Counter(row[key] for row in rows).items()))

def save(name, value):
    (OUT / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')

def jsonl(name, rows):
    with (OUT / name).open('w', encoding='utf-8') as stream:
        for row in rows:
            stream.write(json.dumps(row, ensure_ascii=False) + '\n')

names = [
    'reconstruction_steps.tsv', 'reconstruction_floor.tsv',
    'reconstruction_distinction.tsv', 'reconstruction_succession.tsv',
    'reconstruction_information.tsv', 'reconstruction_tfqm.tsv',
    'reconstruction_open.tsv', 'atlas_claim_map.yaml',
    'atlas_claim_ledger.md', 'atlas.md', 'derivation_files.tsv',
]
tables = {name: table(name) for name in names if name.endswith('.tsv')}
steps = tables['reconstruction_steps.tsv']
open_rows = tables['reconstruction_open.tsv']
tfqm = tables['reconstruction_tfqm.tsv']
files = tables['derivation_files.tsv']
claim_map = yaml.safe_load((SOURCE / 'atlas_claim_map.yaml').read_text(encoding='utf-8'))
old_nodes = {row['dag_id']: row for row in table('dag_subjects.tsv', ORIGINAL)}
old_sources = table('source_ids.tsv', ORIGINAL)
old_summary = json.loads((ORIGINAL / 'summary.json').read_text(encoding='utf-8'))
step_ids = {row['dag_id'] for row in steps}
open_ids = {row['dag_id'] for row in open_rows}
selected_ids = step_ids | open_ids
dag_revisions = sorted({row['dag_revision'] for row in steps} | {row['revision'] for row in open_rows})

# These are exported typed relations, not reconstructed proof hyperedges.
edge_records = {}
edge_channel_occurrences = collections.Counter()
for filename, rows, columns, revision_key in [
    ('reconstruction_steps.tsv', steps,
     ['all_incoming_edges', 'edges_from_previous_pictured_step',
      'shortest_proof_or_terms_path_from_previous'], 'dag_revision'),
    ('reconstruction_open.tsv', open_rows, ['incoming_edges'], 'revision'),
]:
    for row_number, row in enumerate(rows, start=2):
        for column in columns:
            for index, edge in enumerate(parsed(row[column]) or []):
                identity_payload = {
                    'repository': 'dbccpage/omega_codex',
                    'dag_revision': row[revision_key],
                    'edge': edge,
                }
                key = canon(identity_payload)
                record = edge_records.setdefault(key, {
                    **identity_payload,
                    'audit_content_key_sha256': digest(key),
                    'canonical_edge_id': None,
                    'sources': [],
                })
                record['sources'].append({
                    'filename': filename, 'row_number_including_header': row_number,
                    'record_dag_id': row['dag_id'], 'column': column,
                    'array_index_zero_based': index,
                })
                edge_channel_occurrences[column] += 1

incoming = [row for row in edge_records.values() if any(
    s['column'] in ('all_incoming_edges', 'incoming_edges') for s in row['sources'])]
path_only = [row for row in edge_records.values() if row not in incoming]
incoming_nodes = {row['edge'][key] for row in incoming for key in ('from', 'to')}
all_edge_nodes = {row['edge'][key] for row in edge_records.values() for key in ('from', 'to')}
jsonl('canonical_relation_exports.jsonl', sorted(edge_records.values(), key=lambda x: (
    x['dag_revision'], x['edge']['to'], x['edge']['from'], x['edge']['kind'])))
jsonl('path_only_relation_exports.jsonl', sorted(path_only, key=lambda x: (
    x['edge']['to'], x['edge']['from'], x['edge']['kind'])))

# Full statement strings remain in original exports; keep per-row hashes and provenance here.
coverage = {}
for filename, rows, statement_key, revision_key in [
    ('reconstruction_steps.tsv', steps, 'full_statement', 'dag_revision'),
    ('reconstruction_open.tsv', open_rows, 'statement', 'revision'),
]:
    for row_number, row in enumerate(rows, start=2):
        entry = coverage.setdefault(row['dag_id'], {'dag_id': row['dag_id'], 'records': []})
        entry['records'].append({
            'filename': filename, 'row_number_including_header': row_number,
            'dag_revision': row[revision_key],
            'claim_map_revision': row.get('claim_map_revision'),
            'claim_source_revision': row.get('claim_source_revision'),
            'statement_sha256_utf8': digest(row[statement_key]),
            'statement_field': statement_key,
            'recorded_dag_status': row['dag_status'],
            'direct_terms_and_suppliers': parsed(row['direct_terms_and_suppliers']),
            'has_recorded_lean_theorem_names': bool((parsed(row.get('evidence', '')) or {}).get('lean_theorems')),
        })
jsonl('selected_node_coverage.jsonl', sorted(coverage.values(), key=lambda x: x['dag_id']))

term_occurrences = []
for filename, rows in [('reconstruction_steps.tsv', steps), ('reconstruction_open.tsv', open_rows)]:
    for row_number, row in enumerate(rows, start=2):
        for column in ['direct_terms_and_suppliers', 'inherited_terms_and_suppliers']:
            for term, supplier in parsed(row.get(column, '')) or []:
                term_occurrences.append({
                    'dag_id': row['dag_id'], 'term_key': term, 'supplier_dag_id': supplier,
                    'role': 'direct' if column.startswith('direct') else 'inherited',
                    'filename': filename, 'row_number_including_header': row_number,
                    'dag_revision': row.get('dag_revision', row.get('revision')),
                })
jsonl('term_supplier_occurrences.jsonl', term_occurrences)

tf_nodes = [row for row in tfqm if row['type'] == 'node']
tf_routes = [row for row in tfqm if row['type'] == 'route']
tf_records = [row for row in tfqm if row['type'] == 'record']
tf_node_ids = {row['id'] for row in tf_nodes}
route_exports = []
for row_number, row in enumerate(tfqm, start=2):
    if row['type'] != 'route':
        continue
    source_record = parsed(row['full_source_record'])
    route_exports.append({
        'repository': 'dbccpage/theory_of_finite_quantum_mechanics',
        'source_revision': row['source_revision'], 'source_object_type': 'route',
        'source_id': row['id'], 'recorded_status': row['status'],
        'joint_inputs': source_record['inputs'], 'output': source_record['output'],
        'full_source_record': source_record,
        'filename': 'reconstruction_tfqm.tsv', 'row_number_including_header': row_number,
        'proof_replayed_in_this_audit': False,
    })
jsonl('tfqm_route_exports.jsonl', route_exports)

relation_occurrences = []
for claim in claim_map['claims']:
    for link in claim['dag']:
        relations = link.get('relations') or ([{
            k: v for k, v in link.items() if k not in ('dag_id', 'code', 'title')
        }] if 'relation' in link else [])
        for relation in relations:
            relation_occurrences.append({
                'claim_id': claim['claim_id'], 'dag_id': link['dag_id'],
                'claim_map_revision': claim_map['revision'], **relation,
            })
jsonl('atlas_claim_relation_exports.jsonl', relation_occurrences)

# Map line numbers belong to its own pinned edition. Compare separately to uploaded bytes.
ledger_text = (SOURCE / 'atlas_claim_ledger.md').read_text(encoding='utf-8')
atlas_text = (SOURCE / 'atlas.md').read_text(encoding='utf-8')
ledger_lines = ledger_text.splitlines()
atlas_lines = atlas_text.splitlines()
uploaded_ledger_sha256 = digest((SOURCE / 'atlas_claim_ledger.md').read_bytes())
headings = {}
for line_number, line in enumerate(ledger_lines, start=1):
    match = re.match(r'^## ((?:DER|OWE|IMG|TFQ)-[\w-]+)\s', line)
    if match:
        headings[match.group(1)] = line_number
anchor_rows = []
for claim in claim_map['claims']:
    if claim['ledger_kind'] != 'node_entry':
        continue
    old_line = int(str(claim['ledger_lines']).split('-')[0])
    current_line = headings.get(claim['claim_id'])
    anchor_rows.append({
        'claim_id': claim['claim_id'], 'map_revision': claim_map['revision'],
        'historical_ledger_line': old_line, 'uploaded_ledger_line': current_line,
        'delta': current_line - old_line if current_line else None,
        'uploaded_file_sha256': uploaded_ledger_sha256,
        'historical_line_matches_uploaded_heading': current_line == old_line,
    })
jsonl('ledger_anchor_reconciliation.jsonl', anchor_rows)
atlas_anchor_rows = []
for line_number, entry in claim_map['atlas_passages'].items():
    text = entry['text']
    quoted_line_count = len(text.splitlines())
    observed = '\n'.join(atlas_lines[int(line_number)-1:int(line_number)-1+quoted_line_count])
    atlas_anchor_rows.append({
        'historical_start_line': int(line_number), 'map_revision': claim_map['revision'],
        'source_url': entry.get('url'), 'quoted_text_sha256': digest(text),
        'exact_match_at_historical_line_in_upload': observed == text,
        'quoted_text_occurs_verbatim_in_upload': text in atlas_text,
        'matching_start_lines_in_upload': [i + 1 for i, line in enumerate(atlas_lines)
                                          if line == text.splitlines()[0]
                                          and '\n'.join(atlas_lines[i:i+quoted_line_count]) == text],
    })
jsonl('atlas_anchor_reconciliation.jsonl', atlas_anchor_rows)

direct_pairs = {(row['term_key'], row['supplier_dag_id']) for row in term_occurrences if row['role']=='direct'}
step_evidence = [parsed(row['evidence']) for row in steps]
evidence_fields = sorted({key for evidence in step_evidence for key in evidence})
old_open_ids = {key for key, row in old_nodes.items() if row['status_detail']=='OPEN_PROOF_OBLIGATION'}
inverse = claim_map['dag_to_ledger']
inverse_claim_sets = {role: {cid for row in inverse.values() for cid in row.get(role, [])}
                      for role in ['primary', 'claim_specific', 'context']}
primary = inverse_claim_sets['primary']
specific = inverse_claim_sets['claim_specific']
all_claim_ids = {row['claim_id'] for row in claim_map['claims']}
full_type_count = sum(bool(row.get('lean_type')) for row in claim_map['claims'])

audit = {
    'scope': {
        'kind': 'local-file metadata and content audit', 'theorem_verification': False,
        'repository_mutations': False, 'lean_rust_replay': False,
        'uploaded_sources_modified': False,
        'full_current_canonical_dag_independently_reconciled': False,
        'boundary_change': 'Selected full statements, named declarations, terms/supplier lists, endpoint-level typed relations and TFQM joint-input routes are now present. Embedded UI snapshot/overlay graph data are audited separately; equivalence to the entire canonical graph at the overlay revision and proof replay remain unestablished.',
    },
    'table_rows': {name: len(rows) for name, rows in tables.items()},
    'steps': {
        'rows': len(steps), 'unique_ids': len(step_ids), 'by_rung': counts(steps, 'rung'),
        'by_status': counts(steps, 'dag_status'), 'by_record_view': counts(steps, 'record_view'),
        'dag_revisions': counts(steps, 'dag_revision'),
        'claim_map_revisions': counts(steps, 'claim_map_revision'),
        'claim_source_revisions': counts(steps, 'claim_source_revision'),
        'claim_source_revision_exceptions': [{k: row[k] for k in ['dag_id', 'dag_revision', 'claim_map_revision', 'claim_source_revision']}
                                             for row in steps if row['claim_map_revision'] != row['claim_source_revision']],
        'nonblank_full_statements': sum(bool(row['full_statement']) for row in steps),
        'previous_pictured_slots': sum(bool(row['previous_pictured_step']) for row in steps),
        'slots_with_nonempty_direct_relation': sum(bool(parsed(row['edges_from_previous_pictured_step'])) for row in steps),
        'slots_with_nonempty_proof_or_terms_path': sum(bool(parsed(row['shortest_proof_or_terms_path_from_previous'])) for row in steps),
        'nonempty_ledger_gap': sum(bool(row['ledger_gap']) for row in steps),
        'evidence_fields_nonempty_node_counts': {key: sum(bool(evidence.get(key)) for evidence in step_evidence) for key in evidence_fields},
        'priced_substeps': sum(len(parsed(row['priced_intermediate_steps']) or []) for row in steps),
        'nodes_with_priced_substeps': sum(bool(parsed(row['priced_intermediate_steps'])) for row in steps),
    },
    'open_register': {
        'rows': len(open_rows), 'unique_ids': len(open_ids), 'by_status': counts(open_rows, 'dag_status'),
        'revisions': counts(open_rows, 'revision'), 'overlap_with_steps': sorted(step_ids & open_ids),
        'selected_statement_id_union': len(selected_ids),
        'overlap_records_agree_on_statement_status_incoming_edges': all(
            row['full_statement'] == {x['dag_id']:x for x in open_rows}[row['dag_id']]['statement']
            and row['dag_status'] == {x['dag_id']:x for x in open_rows}[row['dag_id']]['dag_status']
            and row['all_incoming_edges'] == {x['dag_id']:x for x in open_rows}[row['dag_id']]['incoming_edges']
            for row in steps if row['dag_id'] in open_ids),
    },
    'edge_exports': {
        'dag_revisions': dag_revisions, 'channel_occurrence_counts': dict(edge_channel_occurrences),
        'distinct_incoming_relations': len(incoming),
        'incoming_kind_counts': dict(collections.Counter(row['edge']['kind'] for row in incoming)),
        'incoming_endpoint_ids': len(incoming_nodes),
        'incoming_endpoint_ids_without_selected_statement_row': len(incoming_nodes-selected_ids),
        'incoming_targets': len({row['edge']['to'] for row in incoming}),
        'additional_path_only_relations': len(path_only),
        'all_exported_distinct_relations': len(edge_records),
        'all_exported_kind_counts': dict(collections.Counter(row['edge']['kind'] for row in edge_records.values())),
        'all_exported_endpoint_ids': len(all_edge_nodes),
        'all_exported_ids_absent_from_old_inventory': sorted(all_edge_nodes-old_nodes.keys()),
        'deduplication_basis': 'Exact repository + declared DAG revision + full edge payload including note; source rows retained. Endpoint triples are not treated as joint proof packets.',
        'coverage_limit': 'Complete only for the exported fields, not the canonical DAG; all_incoming_edges is an export assertion, not independently checked completeness.',
    },
    'terms': {
        'direct_term_supplier_pairs': len(direct_pairs),
        'direct_term_keys': len({x[0] for x in direct_pairs}),
        'direct_supplier_ids': len({x[1] for x in direct_pairs}),
        'occurrences_by_role': dict(collections.Counter(row['role'] for row in term_occurrences)),
        'full_formal_term_definitions_extracted': False,
        'caution': 'Named terms and suppliers are available, including an embedded UI term-to-supplier dictionary audited separately; pair incidence alone does not supply a formal predicate, precise instance, or proven discharge.',
    },
    'claim_map': {
        'revision': claim_map['revision'], 'reported_coverage': claim_map['coverage'],
        'claim_records': len(claim_map['claims']), 'unique_claim_ids': len(all_claim_ids),
        'ledger_kind_counts': counts(claim_map['claims'], 'ledger_kind'),
        'inverse_dag_node_count': len(inverse),
        'claim_to_dag_link_records': sum(len(row['dag']) for row in claim_map['claims']),
        'expanded_relation_occurrences': len(relation_occurrences),
        'expanded_relation_counts': counts(relation_occurrences, 'relation'),
        'inverse_node_counts_by_role': {role: sum(bool(row.get(role)) for row in inverse.values()) for role in inverse_claim_sets},
        'inverse_link_counts_by_role': {role: sum(len(row.get(role, [])) for row in inverse.values()) for role in inverse_claim_sets},
        'claims_with_primary': len(primary), 'claims_with_only_specific': len(specific-primary),
        'claims_without_primary_or_specific': len(all_claim_ids-primary-specific),
        'nodes_with_primary_or_specific': sum(bool(row.get('primary') or row.get('claim_specific')) for row in inverse.values()),
        'nodes_with_neither_primary_nor_specific': [key for key,row in inverse.items() if not row.get('primary') and not row.get('claim_specific')],
        'claim_records_with_atlas_prose': sum(bool(row['atlas_prose']) for row in claim_map['claims']),
        'claim_records_without_atlas_prose': sum(not row['atlas_prose'] for row in claim_map['claims']),
        'dag_differences_records': sum('dag_differences' in row for row in claim_map['claims']),
        'transcribed_formal_type_records': full_type_count,
        'caution': 'Primary, scoped and contextual relationships are deliberately separate; context, shared declaration, package membership, and paper references do not transport proofs.',
    },
    'anchor_drift': {
        'map_revision': claim_map['revision'],
        'ledger_node_heading_anchors_checked': len(anchor_rows),
        'ledger_node_heading_anchors_matching_uploaded_line': sum(row['historical_line_matches_uploaded_heading'] for row in anchor_rows),
        'uploaded_ledger_node_heading_count': len(headings),
        'uploaded_ledger_added_node_ids_relative_to_map_node_entries': sorted(set(headings)-{row['claim_id'] for row in claim_map['claims'] if row['ledger_kind']=='node_entry'}),
        'example_ledger_anchors': anchor_rows[:4],
        'atlas_passage_anchors_checked': len(atlas_anchor_rows),
        'atlas_passage_anchors_exact_at_historical_line': sum(row['exact_match_at_historical_line_in_upload'] for row in atlas_anchor_rows),
        'atlas_passage_texts_found_verbatim_anywhere': sum(row['quoted_text_occurs_verbatim_in_upload'] for row in atlas_anchor_rows),
        'example_atlas_anchors': atlas_anchor_rows[:2],
        'caution': 'Historical pinned URLs remain meaningful for their declared revision; do not apply their line numbers to different uploaded bytes. Regenerate current anchors from identity plus content checks.',
    },
    'tfqm': {
        'source_revisions': counts(tfqm, 'source_revision'), 'record_type_counts': counts(tfqm, 'type'),
        'unique_node_ids': len(tf_node_ids), 'unique_route_ids': len({row['id'] for row in tf_routes}),
        'unique_record_ids': len({row['id'] for row in tf_records}),
        'node_record_id_spelling_overlap': len(tf_node_ids & {row['id'] for row in tf_records}),
        'node_id_set_matches_old_source_ids_export': tf_node_ids == {row['source_id'] for row in old_sources},
        'old_source_revisions': counts(old_sources, 'source_revision'),
        'node_status_counts': counts(tf_nodes, 'status'), 'route_status_counts': counts(tf_routes, 'status'),
        'source_record_status_counts': counts(tf_records, 'status'),
        'route_input_arity_counts': dict(collections.Counter(len(row['joint_inputs']) for row in route_exports)),
        'routes_with_multiple_joint_inputs': sum(len(row['joint_inputs'])>1 for row in route_exports),
        'route_input_incidences': sum(len(row['joint_inputs']) for row in route_exports),
        'route_endpoint_ids_absent_from_source_nodes': sorted({x for row in route_exports for x in row['joint_inputs']+[row['output']]}-tf_node_ids),
        'caution': 'A supplied source hypergraph is now available. Keep source node, route and record types distinct; labels DERIVED_LEAN, COMPUTED and GAP_NO_DERIVATION are preserved source claims, not fresh verification.',
    },
    'derivation_file_register': {
        'rows': len(files), 'unique_paths': len({row['path'] for row in files}),
        'unique_git_blobs': len({row['git_blob'] for row in files}),
        'unique_preferred_paths': len({row['preferred_path'] for row in files}),
        'kind_counts': counts(files, 'kind'),
        'path_first_component_counts': dict(collections.Counter(row['path'].split('/')[0] for row in files)),
        'under_dag_derivations': sum(row['path'].startswith('dag/derivations/') for row in files),
        'outside_dag_derivations': sum(not row['path'].startswith('dag/derivations/') for row in files),
        'explicit_revision_column_present': False,
        'caution': 'This register includes preferred paths and same-blob groups and has a different scope from the old whole-estate inventory. Do not interpret count differences as lost or added mathematical results.',
    },
    'cross_snapshot_comparison': {
        'old_inventory_node_count': len(old_nodes), 'old_inventory_dag_sha256_lf': old_summary['dag_sha256_lf'],
        'old_inventory_commit_not_supplied_by_summary': True,
        'new_selected_ids_absent_from_old_inventory': sorted(selected_ids-old_nodes.keys()),
        'new_selected_id_count': len(selected_ids),
        'old_open_status_count': len(old_open_ids), 'new_open_status_count': len(open_ids),
        'new_open_records_with_different_old_status': [{
            'dag_id': row['dag_id'], 'new_status': row['dag_status'],
            'new_revision': row['revision'], 'old_status': old_nodes.get(row['dag_id'],{}).get('status_detail'),
            'old_snapshot_identity': 'summary.json dag_sha256_lf',
        } for row in open_rows if old_nodes.get(row['dag_id'],{}).get('status_detail') != row['dag_status']],
        'caution': 'These are record comparisons across separately identified snapshots, not an inferred Git chronology or permission to overwrite old/new statuses.',
    },
}
save('first_try_audit_findings.json', audit)

manifest = []
for name in names:
    data = (SOURCE / name).read_bytes()
    entry = {'filename': name, 'bytes': len(data), 'sha256': digest(data)}
    if name in tables:
        entry['rows'] = len(tables[name])
        entry['revision_columns'] = {key: counts(tables[name],key) for key in
                                     ['dag_revision','claim_map_revision','claim_source_revision','revision','source_revision']
                                     if key in tables[name][0]}
    elif name == 'atlas_claim_map.yaml':
        entry['declared_revision'] = claim_map['revision']
    elif name == 'atlas_claim_ledger.md':
        entry['header_reference'] = 'including main at 2cd1e562a; this is textual provenance, not proof the uploaded whole file equals that commit'
    manifest.append(entry)
original_inputs = [{
    'filename': name, 'bytes': (ORIGINAL / name).stat().st_size,
    'sha256': digest((ORIGINAL / name).read_bytes()),
} for name in ['dag_subjects.tsv', 'source_ids.tsv', 'summary.json']]
save('revision_manifest.json', {
    'files': manifest, 'original_comparison_inputs': original_inputs,
    'global_single_revision_asserted': False,
    'runtime_dependencies': {'python': '3.10+', 'PyYAML': yaml.__version__},
})

(OUT / 'README.md').write_text('''# First-implementation audit\n\nThis read-only audit reads the supplied exports. It checks parsing, identity joins, recorded graph endpoints, snapshot labels and content anchors. It does not execute Lean or Rust or validate mathematical implication.\n\n- `first_try_audit_findings.json`: counts, boundaries and concrete mismatches.\n- `canonical_relation_exports.jsonl`: distinct recorded binary relations with original per-row provenance; these are not invented joint proofs.\n- `path_only_relation_exports.jsonl`: additional relations recorded inside route paths, outside the selected incoming-edge export.\n- `selected_node_coverage.jsonl`: statement digest and provenance for the selected canonical IDs.\n- `term_supplier_occurrences.jsonl`: direct and inherited term/supplier incidences.\n- `tfqm_route_exports.jsonl`: source-native joint-input routes retained with their status and revision.\n- `atlas_claim_relation_exports.jsonl`: expanded primary/scoped/context relation records, preserving the source names.\n- `ledger_anchor_reconciliation.jsonl` and `atlas_anchor_reconciliation.jsonl`: historical line anchors compared against the uploaded document bytes.\n- `revision_manifest.json`: source file byte hashes and explicitly supplied revision labels.\n\nThe old claim that no endpoint edges or full statements were provided no longer applies. The selected reconstruction now contains both. Whole-current-graph coverage, exact formal applicability, complete term definitions and replay validity remain separate demands.\n''', encoding='utf-8')
if args.ui_decoded_dir is not None:
    subprocess.run([
        sys.executable, str(Path(__file__).with_name('crosscheck_ui.py')),
        '--input-dir', str(SOURCE), '--original-input-dir', str(ORIGINAL),
        '--output-dir', str(OUT), '--ui-decoded-dir', str(args.ui_decoded_dir.resolve()),
    ], check=True)
print(json.dumps({
    'output_dir': str(OUT), 'selected_node_ids': len(selected_ids),
    'incoming_relations':len(incoming), 'all_exported_relations':len(edge_records),
    'tfqm_routes':len(route_exports), 'atlas_relation_occurrences':len(relation_occurrences),
    'files_written':sorted(path.name for path in OUT.iterdir()),
}))

```

## `experiments/chalmers_gr_sr_qm_qualia_review/omega_codex_taxonomy_design/omega_taxonomy_design_v0_2/reviews/first_implementation_data/crosscheck_ui.py.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/omega_codex_taxonomy_design/omega_taxonomy_design_v0_2/reviews/first_implementation_data/crosscheck_ui.py`
- sha256: `7706c352f7051cae80134fee037d70e3893c4df0e68641c486002a871d222fd1`
- words: 758

```python
"""Reconcile extracted TSV relations with the UI's declared base-plus-overlay merge.

Standard library only. Run build_audit.py first, or pass its --ui-decoded-dir option.
The decoded payloads are inputs from the separate UI extractor; no browser/network
or canonical repository access is attempted here.
"""
from pathlib import Path
import argparse
import collections
import csv
import difflib
import hashlib
import json
import re

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input-dir', type=Path, required=True)
    parser.add_argument('--original-input-dir', type=Path, required=True)
    parser.add_argument('--output-dir', type=Path, required=True)
    parser.add_argument('--ui-decoded-dir', type=Path, required=True)
    args = parser.parse_args()
    source, original, out, ui = (x.resolve() for x in (
        args.input_dir, args.original_input_dir, args.output_dir, args.ui_decoded_dir))
    if out in (source, original, ui):
        parser.error('--output-dir must differ from input directories')
    required = out / 'canonical_relation_exports.jsonl'
    if not required.exists():
        parser.error('Run build_audit.py first: canonical_relation_exports.jsonl is required in --output-dir')

    def read_json(path):
        return json.loads(path.read_text(encoding='utf-8'))

    def table(name, directory=source):
        with (directory / name).open(encoding='utf-8', newline='') as stream:
            return list(csv.DictReader(stream, delimiter='\t'))

    def canonical(value):
        return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':'))

    def write_json(name, value):
        (out / name).write_text(json.dumps(value, indent=2, ensure_ascii=False)+'\n', encoding='utf-8')

    def write_jsonl(name, values):
        with (out / name).open('w', encoding='utf-8') as stream:
            for value in values:
                stream.write(json.dumps(value, ensure_ascii=False)+'\n')

    snapshot = read_json(ui / 'snapshot_decoded.json')
    edition = read_json(ui / 'edition_decoded.json')
    if edition['claim_revision'] != snapshot['revision']:
        parser.error('Edition claim_revision does not match snapshot revision; refusing the documented merge')
    edges = list(snapshot['edges'])
    origins = [{'payload': 'snapshot', 'payload_revision': snapshot['revision'], 'edge_index': index}
               for index in range(len(edges))]
    for index, edge in edition['discharged_edges']:
        if not 0 <= index < len(snapshot['edges']):
            parser.error('Edition edge replacement index is outside the base snapshot')
        edges[index] = edge
        origins[index] = {
            'payload': 'edition.discharged_edges', 'payload_revision': edition['revision'],
            'replaced_snapshot_edge_index': index, 'snapshot_revision': snapshot['revision'],
        }
    for index, edge in enumerate(edition['edges']):
        edges.append(edge)
        origins.append({'payload': 'edition.edges', 'payload_revision': edition['revision'], 'edge_index': index})
    nodes = {**snapshot['nodes'], **edition['nodes']}
    lookup = collections.defaultdict(list)
    for edge, origin in zip(edges, origins):
        lookup[canonical(edge)].append(origin)
    selected = [json.loads(line) for line in required.read_text(encoding='utf-8').splitlines()]
    reconciled = [{
        'audit_content_key_sha256': row['audit_content_key_sha256'],
        'tsv_declared_dag_revision': row['dag_revision'], 'edge': row['edge'],
        'matches_ui_full_payload': canonical(row['edge']) in lookup,
        'ui_occurrence_origins': lookup[canonical(row['edge'])],
    } for row in selected]
    write_jsonl('selected_relations_vs_ui_composite.jsonl', reconciled)

    status_mismatches, statement_mismatches = [], []
    mismatch_counts = collections.Counter()
    examples, path_records, unresolved_records = [], [], []
    lean_path_pattern = r'lean4/[A-Za-z0-9_./-]+\.lean'
    bare_lean_path_pattern = r'lean4/[A-Za-z0-9_./-]+'
    dotted_path_only, bare_path_only = 0, 0
    for filename, statement_key in [('reconstruction_steps.tsv', 'full_statement'),
                                     ('reconstruction_open.tsv', 'statement')]:
        for row in table(filename):
            if row['dag_id'] not in nodes:
                status_mismatches.append([filename, row['dag_id'], row['dag_status'], '<missing-ui-node>'])
                continue
            node = nodes[row['dag_id']]
            if row['dag_status'] != node['status_detail']:
                status_mismatches.append([filename, row['dag_id'], row['dag_status'], node['status_detail']])
            left, right = row[statement_key], node['statement']
            if left == right:
                continue
            statement_mismatches.append([filename, row['dag_id']])
            mismatch_counts[filename] += 1
            mismatch_counts['whitespace_only'] += ' '.join(left.split()) == ' '.join(right.split())
            dotted_equal = re.sub(lean_path_pattern, '<LEAN_SOURCE_PATH>', left) == re.sub(lean_path_pattern, '<LEAN_SOURCE_PATH>', right)
            bare_equal = re.sub(bare_lean_path_pattern, '<LEAN_SOURCE_PATH>', left) == re.sub(bare_lean_path_pattern, '<LEAN_SOURCE_PATH>', right)
            dotted_path_only += dotted_equal
            bare_path_only += not dotted_equal and bare_equal
            difference = {
                'filename': filename, 'dag_id': row['dag_id'],
                'tsv_paths': re.findall(bare_lean_path_pattern, left),
                'ui_paths': re.findall(bare_lean_path_pattern, right),
                'equal_after_lean_path_token_masking': bare_equal,
            }
            path_records.append(difference)
            if not bare_equal:
                unresolved_records.append(difference)
            if len(examples) < 6 or row['dag_id'] in ('OWE-3042', 'OWE-4252'):
                spans = [{'op': op, 'tsv': left[a:b][:200], 'ui': right[c:d][:200]}
                         for op,a,b,c,d in difflib.SequenceMatcher(a=left,b=right).get_opcodes()
                         if op != 'equal']
                examples.append({
                    'id': row['dag_id'], 'source': filename, 'tsv_len': len(left), 'ui_len': len(right),
                    'edition_overrides_node': row['dag_id'] in edition['nodes'], 'differing_spans': spans[:6],
                })
    write_jsonl('selected_statement_path_differences.jsonl', path_records)
    old = {row['dag_id']: row for row in table('dag_subjects.tsv', original)}
    summary = {
        'scope': 'Exact reconciliation of selected TSV relation payloads and node fields against the UI-displayed composite; not independent verification of canonical graph equality at the overlay revision.',
        'snapshot_revision': snapshot['revision'], 'overlay_revision': edition['revision'],
        'overlay_claim_revision': edition['claim_revision'],
        'merge_algorithm': 'Copy base nodes; overlay edition nodes by ID; replace declared base edge indices; append edition edges; retain absent base nodes; do not assert a single revision for resulting nodes/edges.',
        'snapshot_nodes': len(snapshot['nodes']), 'snapshot_edges': len(snapshot['edges']),
        'overlay_nodes': len(edition['nodes']), 'overlay_appended_edges': len(edition['edges']),
        'overlay_edge_replacements': len(edition['discharged_edges']),
        'displayed_composite_nodes': len(nodes), 'displayed_composite_edges': len(edges),
        'snapshot_term_to_supplier_entries': len(snapshot['terms']),
        'snapshot_terms_value_types': dict(collections.Counter(type(value).__name__ for value in snapshot['terms'].values())),
        'selected_relations': len(selected),
        'exact_selected_relation_matches': sum(row['matches_ui_full_payload'] for row in reconciled),
        'selected_node_status_mismatches': status_mismatches,
        'selected_node_statement_mismatches': statement_mismatches,
        'previously_supplied_metadata_node_count': len(old),
        'metadata_only_ids': sorted(set(old)-set(nodes)), 'ui_only_ids': sorted(set(nodes)-set(old)),
        'artifact_source_files': ['snapshot_decoded.json', 'edition_decoded.json'],
        'artifact_source_sha256': {name: hashlib.sha256((ui/name).read_bytes()).hexdigest()
                                  for name in ['snapshot_decoded.json', 'edition_decoded.json']},
        'statement_mismatch_counts': dict(mismatch_counts), 'statement_mismatch_examples': examples,
        'statement_mismatch_path_classification': {
            'path_only_after_masking_lean_source_path_tokens': dotted_path_only,
            'additional_bare_path_only_cases': bare_path_only,
            'other_differences': len(unresolved_records),
            'dotted_path_mask_regex': lean_path_pattern, 'bare_path_mask_regex': bare_lean_path_pattern,
            'all_mismatches_are_path_spelling_changes': not unresolved_records,
            'unresolved_records': unresolved_records,
            'inference': 'Equality after path masking does not prove equivalence of referenced source artifacts.',
        },
        'statement_mismatch_interpretation': 'Classify path-spelling differences separately from proposition text; source equivalence still requires relocation/hash evidence.',
    }
    write_json('ui_composite_crosscheck.json', summary)
    findings = read_json(out/'first_try_audit_findings.json')
    findings['terms']['embedded_ui_term_supplier_dictionary_count'] = len(snapshot['terms'])
    findings['ui_composite_crosscheck'] = {
        'file': 'ui_composite_crosscheck.json',
        'selected_exact_relation_matches': summary['exact_selected_relation_matches'],
        'displayed_composite_nodes': len(nodes), 'displayed_composite_edges': len(edges),
        'composite_not_certified_canonical_snapshot': True,
    }
    write_json('first_try_audit_findings.json', findings)
    readme = out/'README.md'
    readme.write_text(readme.read_text(encoding='utf-8') + (
        '\n## Embedded UI reconciliation\n\n'
        '`ui_composite_crosscheck.json` and `selected_relations_vs_ui_composite.jsonl` '
        'reconcile the extracted TSV relations against the declared base-plus-overlay UI merge. '
        f"{summary['exact_selected_relation_matches']} of {len(selected)} selected relation payloads match. "
        f'The displayed composite has {len(nodes)} nodes and {len(edges)} edges. '
        'This does not independently certify equality to the canonical graph at the overlay revision. '
        'Cross-export ID differences are recorded without inferring Git chronology.\n'
    ), encoding='utf-8')
    print(json.dumps({'ui_crosscheck': 'completed', 'selected_relation_matches': summary['exact_selected_relation_matches'],
                      'selected_relations': len(selected), 'statement_path_differences': dotted_path_only+bare_path_only,
                      'other_statement_differences': len(unresolved_records)}))

if __name__ == '__main__':
    main()

```

## `experiments/chalmers_gr_sr_qm_qualia_review/omega_codex_taxonomy_design/omega_taxonomy_design_v0_2/reviews/first_implementation_ui/extract_ui_manifest.py.md`

- original: `experiments/chalmers_gr_sr_qm_qualia_review/omega_codex_taxonomy_design/omega_taxonomy_design_v0_2/reviews/first_implementation_ui/extract_ui_manifest.py`
- sha256: `424f838672a60f3b879a38b7c39826666f0bc33bc86e745aa8596f04dd6e54f2`
- words: 751

```python
#!/usr/bin/env python3
"""Inspect static atlas payloads as data; never execute uploaded JavaScript.

python3 extract_ui_manifest.py --input-dir /path/to/upload --output-dir /path/to/review
Use --write-decoded only when full decoded payloads are wanted for inspection.
"""

import argparse
import base64
import collections
import csv
import gzip
import hashlib
from html.parser import HTMLParser
import io
import json
from pathlib import Path


FILES = [
    "reconstruction_map.html", "derivation_files.html", "reconstruction_map.svg",
    "reconstruction_wall.svg", "reconstruction_succession_wall.svg",
    "reconstruction_information_wall.svg", "reconstruction_steps.tsv",
    "reconstruction_floor.tsv", "reconstruction_distinction.tsv",
    "reconstruction_succession.tsv", "reconstruction_information.tsv",
    "reconstruction_tfqm.tsv", "reconstruction_open.tsv", "derivation_files.tsv",
]


class PayloadParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.current = None
        self.parts = {}

    def handle_starttag(self, tag, attrs):
        if tag != "script":
            return
        attrs = dict(attrs)
        self.current = attrs.get("id") if attrs.get("type") == "application/octet-stream" else None
        if self.current:
            if self.current in self.parts:
                raise ValueError("Repeated payload script ID: " + self.current)
            self.parts[self.current] = []

    def handle_data(self, data):
        if self.current:
            self.parts[self.current].append(data)

    def handle_endtag(self, tag):
        if tag == "script":
            self.current = None


def dump(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-dir", required=True, type=Path)
    parser.add_argument("--output-dir", required=True, type=Path)
    parser.add_argument("--previous-inventory", type=Path, help="Optional earlier dag_subjects.tsv from a separately identified intake")
    parser.add_argument("--write-decoded", action="store_true")
    args = parser.parse_args()
    raw_files = {name: (args.input_dir / name).read_bytes() for name in FILES}
    args.output_dir.mkdir(parents=True, exist_ok=True)
    payloads, payload_shapes = {}, {}
    for name in ["reconstruction_map.html", "derivation_files.html"]:
        html = PayloadParser()
        html.feed(raw_files[name].decode("utf-8"))
        for tag, chunks in html.parts.items():
            encoded = "".join(chunks).strip()
            compressed = base64.b64decode(encoded, validate=True)
            raw = gzip.decompress(compressed)
            value = json.loads(raw)
            payloads[tag] = value
            shape = {
                "base64_bytes": len(encoded), "gzip_bytes": len(compressed),
                "json_bytes": len(raw), "type": type(value).__name__,
                "keys_or_rows": list(value) if isinstance(value, dict) else len(value),
            }
            if isinstance(value, dict):
                shape["collection_counts"] = {
                    key: len(val) for key, val in value.items() if isinstance(val, (list, dict))
                }
            payload_shapes[name + "#" + tag] = shape
            if args.write_decoded:
                (args.output_dir / (tag + "_decoded.json")).write_bytes(raw)

    snapshot, edition = payloads["snapshot"], payloads["edition"]
    if edition["claim_revision"] != snapshot["revision"]:
        raise ValueError("UI overlay does not name this historical claim snapshot")
    # Reproduce only the explicitly observed data overlay, not the JavaScript.
    nodes = {**snapshot["nodes"], **edition["nodes"]}
    edges = list(snapshot["edges"])
    for index, edge in edition.get("discharged_edges", []):
        edges[index] = edge
    edges.extend(edition["edges"])
    claims = {**snapshot["claims"], **edition.get("spine_claims", {})}
    snapshot_ids, edition_ids = set(snapshot["nodes"]), set(edition["nodes"])
    steps = list(csv.DictReader(io.StringIO(raw_files["reconstruction_steps.tsv"].decode("utf-8")), delimiter="\t"))
    file_rows = payloads["files"]
    blobs = collections.Counter(row[2] for row in file_rows)
    manifest = {
        "schema_version": "omega-ui-review-0.2",
        "inspection": "Static HTML source inspection and base64/gzip JSON decoding only. Uploaded JavaScript is not executed; browser performance is not measured.",
        "revisions": {
            "ui_edition_field": edition["revision"],
            "historical_claim_snapshot_revision": snapshot["revision"],
            "required_claim_revision": edition["claim_revision"],
            "tfqm_wrapper_source_revision": edition["tfqm"]["revision"],
            "tfqm_embedded_graph_source_commit": edition["tfqm"]["graph"]["source_commit"],
        },
        "source_files": [
            {"filename": name, "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
            for name, raw in raw_files.items()
        ],
        "extractor_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "embedded_payloads": payload_shapes,
        "displayed_composite_algorithm": {
            "source_evidence": "reconstruction_map.html init(), source lines 1235-1245",
            "node_operation": "Historical snapshot nodes overwritten/extended by edition.nodes",
            "snapshot_node_count": len(snapshot_ids), "overlay_node_count": len(edition_ids),
            "overwritten_node_count": len(snapshot_ids & edition_ids),
            "added_node_count": len(edition_ids - snapshot_ids),
            "historical_nodes_retained_without_overlay": len(snapshot_ids - edition_ids),
            "edge_operation": "Replace listed historical edge indices; append edition.edges",
            "historical_edge_count": len(snapshot["edges"]),
            "edge_replacements": len(edition.get("discharged_edges", [])),
            "appended_edge_count": len(edition["edges"]),
            "claim_operation": "Historical claims overwritten/extended by edition.spine_claims",
            "deletion_or_tombstone_protocol_present": False,
            "certified_complete_graph_at_edition_revision": False,
            "qualification": "These counts reconstruct the displayed composite. No full native DAG source file was supplied here to certify complete equality with the edition revision. Retained historical nodes/edges are not checked for upstream deletion.",
        },
        "merged_native_ui": {
            "nodes": len(nodes), "edges": len(edges), "ledger_claims": len(claims),
            "same_spelling_node_claim_ids": len(set(nodes) & set(claims)),
            "term_catalog_entries": len(snapshot["terms"]),
            "missing_term_keys": sorted({term for node in nodes.values() for term in node["holds_on"] if term not in snapshot["terms"]}),
            "missing_supplier_ids": sorted({value for value in snapshot["terms"].values() if value not in nodes}),
            "dangling_edge_count": sum(edge["from"] not in nodes or edge["to"] not in nodes for edge in edges),
            "status_counts": dict(collections.Counter(node["status_detail"] for node in nodes.values())),
        },
        "pictured_route": {
            "records": len(steps),
            "by_rung": dict(sorted(collections.Counter(row["rung"] for row in steps).items())),
            "by_record_view": dict(collections.Counter(row["record_view"] for row in steps)),
        },
        "tfqm_source_graph": {key: len(edition["tfqm"]["graph"][key]) for key in ["nodes", "routes", "records"]},
        "file_index": {
            "tracked_paths": len(file_rows), "distinct_git_blob_groups": len(blobs),
            "groups_with_multiple_current_paths": sum(count > 1 for count in blobs.values()),
            "rows_with_earlier_paths": sum(row[9] != "[]" for row in file_rows),
            "page_size": 50,
        },
        "count_scope_note": "4,769 is the reconstructed displayed UI composite. The previous supplied metadata catalog has 4,796 nodes. These are separate artifacts; neither is silently substituted for the other.",
    }
    previous_path = args.previous_inventory or (args.input_dir / "dag_subjects.tsv")
    if previous_path.exists():
        previous_raw = previous_path.read_bytes()
        previous = {
            row["dag_id"]: row
            for row in csv.DictReader(io.StringIO(previous_raw.decode("utf-8")), delimiter="\t")
        }
        difference = {
            "comparison_scope": "Identifier sets only. No revision chronology, deletion, or proof-status conclusion is inferred.",
            "previous_inventory_input": {
                "filename": previous_path.name, "bytes": len(previous_raw),
                "sha256": hashlib.sha256(previous_raw).hexdigest(),
            },
            "old_inventory_count": len(previous), "ui_composite_count": len(nodes),
            "old_inventory_only": [
                {"dag_id": key, "status": previous[key]["status_detail"], "title": previous[key]["title"]}
                for key in sorted(set(previous) - set(nodes))
            ],
            "ui_composite_only": [
                {"dag_id": key, "status": nodes[key]["status_detail"], "title": nodes[key]["title"]}
                for key in sorted(set(nodes) - set(previous))
            ],
        }
        manifest["optional_previous_inventory_comparison"] = {
            "input": difference["previous_inventory_input"],
            "previous_inventory_count": len(previous),
            "previous_only_count": len(difference["old_inventory_only"]),
            "ui_only_count": len(difference["ui_composite_only"]),
            "output": "ui_previous_inventory_id_difference.json",
        }
        dump(args.output_dir / "ui_previous_inventory_id_difference.json", difference)
    dump(args.output_dir / "ui_embedded_manifest.json", manifest)
    print(json.dumps({"status": "INSPECTED_AS_DATA", "displayed_nodes": len(nodes), "displayed_edges": len(edges), "displayed_claims": len(claims), "certified_full_graph": False, "decoded_files_written": args.write_decoded}, sort_keys=True))


if __name__ == "__main__":
    main()

```
