"""select() + update() + gap computation over the sweep/ENC join.

SELECT joins three sources for one paper:
  * the sweep-index (committed ``paper_NNN.sweep.json`` or normalized on the fly)
  * the crosswalk (``paper_NNN.crosswalk.json``)
  * the ENC paper view (``indexes/ledgers/paper_NNN.md``; read-only)

UPDATE writes ONLY the sweep layer: a crosswalk link, or a lean-target's
``lean_status`` in the sweep.json. It is physically incapable of writing under
``entries/`` and refuses any ENC-entry / ``status`` / frontmatter target.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Optional

from . import paths
from .enc_read import read_paper_entries
from .normalize import normalize
from .schema import SweepIndex, Crosswalk, CrosswalkLink


class EncWriteRefused(Exception):
    """Raised when an update would touch the canonical ENC entry layer."""


# Fields update() is permitted to write. Anything else is refused. Note the
# ABSENCE of ``status`` / ``lean_status``(ENC) / ``aliases`` / ``name`` —
# those belong to the ENC entry layer and are off-limits.
WRITABLE_FIELDS = {"enc_ref", "claim_id", "note", "lean_status"}

# Targets that must NEVER be written by this interface (the firewall).
FORBIDDEN_FIELDS = {"status", "aliases", "name", "kind", "frontmatter"}

# Strength considered "certified-grade" for the strength-vs-status mismatch check.
_STRONG = {"Certificate", "EMBED", "EQUIV", "ISO"}
# ENC statuses that are NOT yet proven (a strong sweep packet on one of these
# is a review flag: the sweep is ahead of the canonical entry).
_WEAK_ENC_STATUS = {"SKETCH", "CONDITIONAL", "DEFINED", "STANDARD"}


# --------------------------------------------------------------------------- #
# loaders
# --------------------------------------------------------------------------- #
def _sweep_path(paper: str) -> Path:
    return paths.sweep_dir() / f"paper_{paper}.sweep.json"


def _crosswalk_path(paper: str) -> Path:
    return paths.sweep_dir() / f"paper_{paper}.crosswalk.json"


def load_sweep(paper: str) -> SweepIndex:
    """Load the committed sweep.json, or normalize the run on the fly."""
    p = _sweep_path(paper)
    if p.is_file():
        idx = SweepIndex.from_dict(json.loads(p.read_text(encoding="utf-8")))
    else:
        idx = normalize(paths.run_dir_for_paper(paper))
    idx.validate()
    return idx


def load_crosswalk(paper: str) -> Crosswalk:
    p = _crosswalk_path(paper)
    if p.is_file():
        return Crosswalk.from_dict(json.loads(p.read_text(encoding="utf-8")))
    return Crosswalk(paper=paper, links=())


def _write_json(path: Path, data: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


# --------------------------------------------------------------------------- #
# select
# --------------------------------------------------------------------------- #
def select(
    paper: str, theorem: Optional[str] = None, category: Optional[str] = None
) -> dict:
    """Return the unified per-paper report (ENC ∪ sweep) with a gaps section."""
    idx = load_sweep(paper)
    cw = load_crosswalk(paper)
    enc_entries = read_paper_entries(paper)

    # crosswalk: sweep_id -> enc_id
    sweep_to_enc = {ln.sweep_id: ln.enc_id for ln in cw.links if ln.enc_id}
    linked_enc_ids = {ln.enc_id for ln in cw.links if ln.enc_id}
    enc_ids = {e["id"] for e in enc_entries}

    def attach(records):
        out = []
        for r in records:
            d = r.to_dict()
            ref = sweep_to_enc.get(r.id)
            if ref is not None:
                d["enc_ref"] = ref
            out.append(d)
        return out

    packets = attach(idx.packets)
    obligations = attach(idx.obligations)
    lean_targets = attach(idx.lean_targets)
    objects = attach(idx.objects)
    axioms = attach(idx.axioms)
    killed = [k.to_dict() for k in idx.killed]

    # ----- filters -----
    if theorem is not None:
        packets = [p for p in packets if p["id"] == theorem]
        obligations = [o for o in obligations if o["id"] == theorem]
        lean_targets = [lt for lt in lean_targets if lt["id"] == theorem]
    if category is not None:
        cat = category.lower()
        # narrow the report to one sweep category
        keep = {
            "objects",
            "axioms",
            "packets",
            "obligations",
            "lean_targets",
            "killed",
        }
        if cat in keep:
            objects = objects if cat == "objects" else []
            axioms = axioms if cat == "axioms" else []
            packets = packets if cat == "packets" else []
            obligations = obligations if cat == "obligations" else []
            lean_targets = lean_targets if cat == "lean_targets" else []
            killed = killed if cat == "killed" else []

    # ----- gaps -----
    # sweep ids (packets + obligations) with no ENC crosswalk link
    sweep_ids = [p["id"] for p in packets] + [o["id"] for o in obligations]
    sweep_without_enc = sorted(
        sid for sid in sweep_ids if sweep_to_enc.get(sid) is None
    )
    # ENC entries with no crosswalk back-link
    enc_without_sweep = sorted(eid for eid in enc_ids if eid not in linked_enc_ids)
    # stale links: crosswalk points at an ENC id that is absent from the view
    stale_links = sorted(
        ln.enc_id for ln in cw.links if ln.enc_id and ln.enc_id not in enc_ids
    )

    # strength-vs-status mismatches: a strong (certified) sweep packet linked to
    # an ENC entry that is still weak (SKETCH/CONDITIONAL/DEFINED/…).
    enc_by_id = {e["id"]: e for e in enc_entries}
    status_mismatches = []
    for p in packets:
        ref = p.get("enc_ref")
        if ref and p.get("strength") in _STRONG and ref in enc_by_id:
            enc_status = enc_by_id[ref]["status"]
            if enc_status in _WEAK_ENC_STATUS:
                status_mismatches.append(
                    {
                        "sweep_id": p["id"],
                        "strength": p["strength"],
                        "enc_id": ref,
                        "enc_status": enc_status,
                    }
                )

    return {
        "paper": paper,
        "run_id": idx.run_id,
        "bundle_sha256": idx.bundle_sha256,
        "enc_entries": enc_entries,
        "objects": objects,
        "axioms": axioms,
        "packets": packets,
        "obligations": obligations,
        "lean_targets": lean_targets,
        "killed": killed,
        "gaps": {
            "sweep_without_enc": sweep_without_enc,
            "enc_without_sweep": enc_without_sweep,
            "stale_links": stale_links,
            "status_mismatches": status_mismatches,
        },
    }


# --------------------------------------------------------------------------- #
# update (sweep-layer only)
# --------------------------------------------------------------------------- #
def update(
    paper: str,
    *,
    sweep_id: Optional[str] = None,
    lean_target: Optional[str] = None,
    enc_ref: Optional[str] = None,
    claim_id: Optional[str] = None,
    lean_status: Optional[str] = None,
    note: Optional[str] = None,
    field: Optional[str] = None,
    value=None,
) -> dict:
    """Write the sweep layer only.

    Two write modes:
      * crosswalk link  — ``sweep_id`` (+ optional ``enc_ref``/``claim_id``/``note``)
      * lean-target     — ``lean_target`` + ``lean_status``

    Any attempt to target an ENC-entry field (via ``field=...``) or a forbidden
    field name raises :class:`EncWriteRefused`. This function never opens a file
    under ``entries/``.
    """
    # ---- firewall guardrail ----
    if field is not None:
        # an explicit field target is only acceptable if it is on the allowlist
        if field in FORBIDDEN_FIELDS or field not in WRITABLE_FIELDS:
            raise EncWriteRefused(
                f"refusing to write ENC-entry field {field!r}; "
                f"only the sweep layer is writable {sorted(WRITABLE_FIELDS)}"
            )
        if field == "enc_ref":
            enc_ref = value
        elif field == "claim_id":
            claim_id = value
        elif field == "note":
            note = value
        elif field == "lean_status":
            lean_status = value

    if lean_target is not None:
        return _update_lean_target(paper, lean_target, lean_status)
    if sweep_id is not None:
        return _update_crosswalk(paper, sweep_id, enc_ref, claim_id, note)
    raise ValueError("update needs either sweep_id (crosswalk) or lean_target")


def _update_crosswalk(
    paper: str,
    sweep_id: str,
    enc_ref: Optional[str],
    claim_id: Optional[str],
    note: Optional[str],
) -> dict:
    cw = load_crosswalk(paper)
    links = list(cw.links)
    # upsert by sweep_id
    found = False
    for i, ln in enumerate(links):
        if ln.sweep_id == sweep_id:
            links[i] = CrosswalkLink(
                sweep_id=sweep_id,
                enc_id=enc_ref if enc_ref is not None else ln.enc_id,
                claim_id=claim_id if claim_id is not None else ln.claim_id,
                note=note if note is not None else ln.note,
            )
            found = True
            break
    if not found:
        links.append(
            CrosswalkLink(
                sweep_id=sweep_id,
                enc_id=enc_ref,
                claim_id=claim_id,
                note=note or "",
            )
        )
    links.sort(key=lambda item: item.sweep_id)
    new_cw = Crosswalk(paper=paper, links=tuple(links))
    _write_json(_crosswalk_path(paper), new_cw.to_dict())
    return {"wrote": str(_crosswalk_path(paper)), "links": len(links)}


def _update_lean_target(
    paper: str, lean_target: str, lean_status: Optional[str]
) -> dict:
    if lean_status is None:
        raise ValueError("lean_target update requires lean_status")
    # materialize the sweep.json (normalize on the fly if not committed yet)
    idx = load_sweep(paper)
    d = idx.to_dict()
    hit = False
    for lt in d["lean_targets"]:
        if lt["id"] == lean_target:
            lt["lean_status"] = lean_status
            hit = True
    if not hit:
        raise KeyError(f"no lean_target {lean_target!r} in paper {paper}")
    # re-validate before persisting
    SweepIndex.from_dict(d).validate()
    _write_json(_sweep_path(paper), d)
    return {
        "wrote": str(_sweep_path(paper)),
        "lean_target": lean_target,
        "lean_status": lean_status,
    }
