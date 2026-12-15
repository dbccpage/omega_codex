"""Python normalizer: ``run_*/state/*.yaml`` -> :class:`SweepIndex`.

Mirrors the Rust ``omega_sweeper`` emitter (``emit_enc_index``). The mapping
follows the plan's provenance table:

  object_inventory.rows[].object_id/object_name/defined_or_asserted -> objects
  axiom_inventory.rows[].axiom_id/axiom_statement/local_to_layer     -> axioms
  ledger_survived (packets) + gated/declared_verdict (strength)      -> packets(survived)
  ledger_killed   (packets) + DEAD failure point                    -> killed
  proof_obligations.rows[]                                           -> obligations
  lean4_targets.rows[]                                              -> lean_targets

``enc_ref`` is always null at emit (filled only by the crosswalk at query time).
All lists are sorted by id for deterministic output bytes.
"""

from __future__ import annotations

import re
from pathlib import Path

import yaml

from .schema import (
    SweepIndex,
    ObjectRec,
    AxiomRec,
    PacketRec,
    ObligationRec,
    LeanTargetRec,
    KilledRec,
)

_PACKET_KIND = "structure_correspondence_packet"
# valid sweep packet strengths (anything else is normalized to "survived")
_STRENGTHS = {"Certificate", "EMBED", "EQUIV", "ISO", "ANALOGY_ONLY"}


def _load_yaml(path: Path) -> dict:
    if not path.is_file():
        return {}
    with path.open("r", encoding="utf-8") as fh:
        data = yaml.safe_load(fh)
    return data or {}


def _front_matter(run_dir: Path) -> dict:
    """Parse the YAML front-matter block of final_synthesis.md (run_id, sha)."""
    fs = run_dir / "final_synthesis.md"
    if not fs.is_file():
        return {}
    text = fs.read_text(encoding="utf-8")
    m = re.match(r"^---\s*\n(.*?)\n---\s*\n", text, re.DOTALL)
    if not m:
        return {}
    return yaml.safe_load(m.group(1)) or {}


def _paper_from_run_id(run_id: str) -> str:
    # run_003_paper_001 -> 001 ; run_004_paper_000 -> 000
    m = re.search(r"paper_(\d+)", run_id)
    return m.group(1) if m else ""


def _strength_of(row: dict) -> str:
    """Survived-packet strength = gated_verdict, falling back to declared_verdict.

    The verdict may be empty; the structural strength is the gated verdict when
    present. Out-of-domain values (e.g. a DEAD@.. on a survivor — should not
    happen) fall back to ``survived`` so validate() stays meaningful.
    """
    for key in ("gated_verdict", "declared_verdict"):
        val = (row.get(key) or "").strip()
        if val in _STRENGTHS:
            return val
    return "survived"


def _failure_mode_of(row: dict) -> str:
    """Killed-packet failure mode = the clean failure reason.

    The ``DEAD@`` prefix is stripped (it is noise — every kill carries it), so a
    ``DEAD@monoidal_unit`` verdict yields ``monoidal_unit``. A downgraded-but-not-
    dead verdict recorded in the killed ledger (e.g. ``EMBED``/``ISO``) is kept
    verbatim. This is the canonical form the Rust emitter must match (parity).
    """
    for key in ("gated_verdict", "declared_verdict"):
        val = (row.get(key) or "").strip()
        if val:
            return val[len("DEAD@") :] if val.startswith("DEAD@") else val
    # some kills carry the point only inside required_witness.kind; fall back
    rw = row.get("required_witness") or {}
    return rw.get("kind", "killed")


def _kill_axioms_of(row: dict) -> list:
    """Axiom ids participating in the kill (the AX-* among dependency_ids)."""
    deps = row.get("dependency_ids")
    if not isinstance(deps, list):
        return []
    return sorted(d for d in deps if isinstance(d, str) and d.startswith("AX-"))


def _essence_of(row: dict) -> str:
    """One-line essence for a survived packet."""
    src = (row.get("source_structure") or "").strip()
    tgt = (row.get("target_structure") or "").strip()
    if src and tgt:
        return f"{src} -> {tgt}"
    return src or tgt


def normalize(run_dir) -> SweepIndex:
    run_dir = Path(run_dir)
    state = run_dir / "state"

    fm = _front_matter(run_dir)
    run_id = fm.get("run_id") or run_dir.name
    bundle_sha256 = fm.get("bundle_sha256", "")
    paper = _paper_from_run_id(run_id) or _paper_from_run_id(run_dir.name)

    # objects
    obj_rows = _load_yaml(state / "object_inventory.yaml").get("rows", []) or []
    objects = [
        ObjectRec(
            id=r["object_id"],
            name=r.get("object_name", ""),
            kind=r.get("defined_or_asserted", ""),
            enc_ref=None,
        )
        for r in obj_rows
        if r.get("object_id")
    ]

    # axioms
    ax_rows = _load_yaml(state / "axiom_inventory.yaml").get("rows", []) or []
    axioms = [
        AxiomRec(
            id=r["axiom_id"],
            statement=(r.get("axiom_statement", "") or "").strip(),
            layer=r.get("local_to_layer", ""),
            enc_ref=None,
        )
        for r in ax_rows
        if r.get("axiom_id")
    ]

    # survived packets
    surv_rows = _load_yaml(state / "ledger_survived.yaml").get("rows", []) or []
    packets = [
        PacketRec(
            id=r["packet_id"],
            status="survived",
            strength=_strength_of(r),
            essence=_essence_of(r),
            enc_ref=None,
        )
        for r in surv_rows
        if r.get("kind") == _PACKET_KIND and r.get("packet_id")
    ]

    # killed packets
    kill_rows = _load_yaml(state / "ledger_killed.yaml").get("rows", []) or []
    killed = [
        KilledRec(
            id=r["packet_id"],
            failure_mode=_failure_mode_of(r),
            kill_axioms=tuple(_kill_axioms_of(r)),
        )
        for r in kill_rows
        if r.get("kind") == _PACKET_KIND and r.get("packet_id")
    ]

    # lean4 targets (built first so obligations can reference real targets only)
    lt_rows = _load_yaml(state / "lean4_targets.yaml").get("rows", []) or []
    lean_targets = [
        LeanTargetRec(
            id=r["obligation_id"],
            lean_status=r.get("lean_status", ""),
            lean_file=r.get("lean_file", ""),
            requires_finite=bool(r.get("requires_finite", False)),
            blocking=tuple(sorted(r.get("blocking_undefined_terms", []) or [])),
            enc_ref=None,
        )
        for r in lt_rows
        if r.get("kind") == "lean4_target" and r.get("obligation_id")
    ]
    lean_target_ids = {lt.id for lt in lean_targets}

    # proof obligations (rows with kind == proof_obligation only).
    # lean_target = the obligation id IFF a lean4_target row exists for it, else None.
    po_rows = _load_yaml(state / "proof_obligations.yaml").get("rows", []) or []
    obligations = [
        ObligationRec(
            id=r["obligation_id"],
            type=r.get("proof_obligation_type", ""),
            informal=(r.get("informal_statement", "") or "").strip(),
            lean_target=(
                r["obligation_id"] if r["obligation_id"] in lean_target_ids else None
            ),
            enc_ref=None,
        )
        for r in po_rows
        if r.get("kind") == "proof_obligation" and r.get("obligation_id")
    ]

    # Determinism: sort every list by id.
    objects.sort(key=lambda r: r.id)
    axioms.sort(key=lambda r: r.id)
    packets.sort(key=lambda r: r.id)
    killed.sort(key=lambda r: r.id)
    obligations.sort(key=lambda r: r.id)
    lean_targets.sort(key=lambda r: r.id)

    return SweepIndex(
        paper=paper,
        run_id=run_id,
        bundle_sha256=bundle_sha256,
        generated_by="python-normalizer",
        objects=tuple(objects),
        axioms=tuple(axioms),
        packets=tuple(packets),
        obligations=tuple(obligations),
        lean_targets=tuple(lean_targets),
        killed=tuple(killed),
    )
