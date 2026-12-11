"""Locate Lean sources registered to IDs in the imported TFQM graph."""
import csv
import io
import re
from collections import Counter

from anomalon.omega_engine.operations.operations.dag.taxonomy.contract_bindings import LEAN_CUSTODY


_COLUMNS = {"source", "source_blob", "source_sha256", "tfqm_source_ids", "current_home",
            "current_blob", "proposed_home", "role", "placement"}
_OID = re.compile(r"[0-9a-f]{40}")
_SHA = re.compile(r"[0-9a-f]{64}")


def _source_home(tree, bindings, row, matched, duplicate):
    source, home = row["source"], row["current_home"]
    placement = row["placement"]
    blob = tree.paths.get(home)
    digest = tree.sha256(home) if blob else None
    result = {
        "matched_tfqm_source_ids": matched, "original_path": source,
        "source_blob": row["source_blob"], "source_sha256": row["source_sha256"],
        "registered_home": home, "registered_current_blob": row["current_blob"],
        "proposed_home": row["proposed_home"] or None, "role": row["role"], "placement": placement,
        "observed_blob": blob, "observed_sha256": digest, "current_path": None,
    }
    if blob and home.endswith(".lean"):
        # This binding concerns the observed file, even if the register is stale.
        result["governance"] = bindings.lookup(home)
    if duplicate:
        return {**result, "status": "ambiguous_placement"}
    if not (source.startswith("lean4/") and source.endswith(".lean") and home.endswith(".lean")
            and _OID.fullmatch(row["source_blob"]) and _OID.fullmatch(row["current_blob"])
            and _SHA.fullmatch(row["source_sha256"])):
        return {**result, "status": "stale_placement"}
    if placement == "removed_external_archive":
        if blob is not None or not home.startswith("fm/lean/Archive/"):
            return {**result, "status": "stale_placement"}
        return {**result, "status": "removed_external_archive"}

    # The generator adds these suffixes when the reviewed cohort differs from the
    # Slice 2 checkpoint or its registered current edition, respectively.
    current_changed = placement.endswith("_current_edition_changed")
    base = placement.removesuffix("_current_edition_changed").removesuffix("_edited_since_slice2")
    if base == "placed":
        if home == source or not home.startswith("fm/lean/") or current_changed:
            return {**result, "status": "stale_placement"}
    elif base != "at_original" or home != source:
        return {**result, "status": "stale_placement"}
    if blob is None:
        return {**result, "status": "missing"}
    if bindings.current_path(source) != home:
        return {**result, "status": "ambiguous_placement"}
    if row["current_blob"] != blob:
        return {**result, "status": "stale_placement"}
    if current_changed:
        if row["source_blob"] == blob or row["source_sha256"] == digest:
            return {**result, "status": "stale_placement"}
        return {**result, "status": "changed_edition", "current_path": home}
    if row["source_blob"] != blob or row["source_sha256"] != digest or not bindings.matches_edition(source, home):
        return {**result, "status": "stale_placement"}
    return {**result, "status": "exact", "current_path": home}


def registered_homes(tree, bindings, record_id, linked_ids):
    """Join exact imported IDs to their owned sources in the selected Git tree.

    A proposed home is informational. Only an exact row verifies that the
    observed bytes match the historical source digest and blob. A changed
    edition reports the current file and retains the separate historical pins.
    """
    result = {"register": LEAN_CUSTODY, "sources": []}
    if LEAN_CUSTODY not in tree.paths:
        return {**result, "status": "register_unavailable"}
    rows = csv.DictReader(io.StringIO(tree.read(LEAN_CUSTODY).decode(), newline=""), delimiter="\t")
    fields = rows.fieldnames or ()
    if not _COLUMNS.issubset(fields) or len(set(fields)) != len(fields):
        raise ValueError(f"Missing or duplicate source ownership columns in {LEAN_CUSTODY}")
    wanted = {record_id, *linked_ids}
    occurrences = Counter()
    selected = []
    for row in rows:
        if None in row or any(row[key] is None for key in _COLUMNS):
            raise ValueError(f"Malformed source ownership row at {LEAN_CUSTODY}:{rows.line_num}")
        occurrences[row["source"]] += 1
        matched = sorted(wanted.intersection(row["tfqm_source_ids"].split(",")))
        if matched:
            selected.append((row, matched))
    result["sources"] = [_source_home(tree, bindings, row, matched, occurrences[row["source"]] > 1)
                         for row, matched in selected]
    return {**result, "status": "available"}
