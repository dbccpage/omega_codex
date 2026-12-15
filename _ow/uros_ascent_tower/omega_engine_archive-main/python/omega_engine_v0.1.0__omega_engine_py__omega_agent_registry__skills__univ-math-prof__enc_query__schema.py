"""The sweep.json + crosswalk data model — single source of the format.

These frozen dataclasses define the on-disk JSON shape for
``encyclopedia/indexes/sweep/paper_NNN.sweep.json`` and
``paper_NNN.crosswalk.json``. The Rust emitter (``omega_sweeper``) mirrors
these field names exactly; keep them in lockstep (Rust↔Python parity).

Field names are LOAD-BEARING. Do not rename without changing the Rust side.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

SCHEMA_VERSION = 1

# Enum domains (validated by SweepIndex.validate()).
STRENGTHS = {"Certificate", "EMBED", "EQUIV", "ISO", "ANALOGY_ONLY"}
LEAN_STATUSES = {"theorem_stub", "informal", "by_infer_instance", "compiled"}
PACKET_STATUSES = {"survived", "killed"}


@dataclass(frozen=True)
class ObjectRec:
    id: str
    name: str
    kind: str  # DEFINED / ASSERTED
    enc_ref: Optional[str] = None

    @classmethod
    def from_dict(cls, d: dict) -> "ObjectRec":
        return cls(id=d["id"], name=d["name"], kind=d["kind"], enc_ref=d.get("enc_ref"))

    def to_dict(self) -> dict:
        return {
            "id": self.id,
            "name": self.name,
            "kind": self.kind,
            "enc_ref": self.enc_ref,
        }


@dataclass(frozen=True)
class AxiomRec:
    id: str
    statement: str
    layer: str
    enc_ref: Optional[str] = None

    @classmethod
    def from_dict(cls, d: dict) -> "AxiomRec":
        return cls(
            id=d["id"],
            statement=d["statement"],
            layer=d["layer"],
            enc_ref=d.get("enc_ref"),
        )

    def to_dict(self) -> dict:
        return {
            "id": self.id,
            "statement": self.statement,
            "layer": self.layer,
            "enc_ref": self.enc_ref,
        }


@dataclass(frozen=True)
class PacketRec:
    id: str
    status: str  # survived / killed
    strength: str  # Certificate / EMBED / EQUIV / ISO / ANALOGY_ONLY
    essence: str
    enc_ref: Optional[str] = None

    @classmethod
    def from_dict(cls, d: dict) -> "PacketRec":
        return cls(
            id=d["id"],
            status=d["status"],
            strength=d["strength"],
            essence=d.get("essence", ""),
            enc_ref=d.get("enc_ref"),
        )

    def to_dict(self) -> dict:
        return {
            "id": self.id,
            "status": self.status,
            "strength": self.strength,
            "essence": self.essence,
            "enc_ref": self.enc_ref,
        }


@dataclass(frozen=True)
class ObligationRec:
    id: str
    type: str
    informal: str
    lean_target: Optional[str] = None
    enc_ref: Optional[str] = None

    @classmethod
    def from_dict(cls, d: dict) -> "ObligationRec":
        return cls(
            id=d["id"],
            type=d["type"],
            informal=d.get("informal", ""),
            lean_target=d.get("lean_target"),
            enc_ref=d.get("enc_ref"),
        )

    def to_dict(self) -> dict:
        return {
            "id": self.id,
            "type": self.type,
            "informal": self.informal,
            "lean_target": self.lean_target,
            "enc_ref": self.enc_ref,
        }


@dataclass(frozen=True)
class LeanTargetRec:
    id: str
    lean_status: str
    lean_file: str
    requires_finite: bool = False
    blocking: tuple = ()
    enc_ref: Optional[str] = None

    @classmethod
    def from_dict(cls, d: dict) -> "LeanTargetRec":
        return cls(
            id=d["id"],
            lean_status=d["lean_status"],
            lean_file=d.get("lean_file", ""),
            requires_finite=bool(d.get("requires_finite", False)),
            blocking=tuple(d.get("blocking", []) or []),
            enc_ref=d.get("enc_ref"),
        )

    def to_dict(self) -> dict:
        return {
            "id": self.id,
            "lean_status": self.lean_status,
            "lean_file": self.lean_file,
            "requires_finite": self.requires_finite,
            "blocking": list(self.blocking),
            "enc_ref": self.enc_ref,
        }


@dataclass(frozen=True)
class KilledRec:
    id: str
    failure_mode: str
    kill_axioms: tuple = ()

    @classmethod
    def from_dict(cls, d: dict) -> "KilledRec":
        return cls(
            id=d["id"],
            failure_mode=d.get("failure_mode", ""),
            kill_axioms=tuple(d.get("kill_axioms", []) or []),
        )

    def to_dict(self) -> dict:
        return {
            "id": self.id,
            "failure_mode": self.failure_mode,
            "kill_axioms": list(self.kill_axioms),
        }


@dataclass(frozen=True)
class SweepIndex:
    paper: str
    run_id: str
    bundle_sha256: str
    objects: tuple = ()
    axioms: tuple = ()
    packets: tuple = ()
    obligations: tuple = ()
    lean_targets: tuple = ()
    killed: tuple = ()
    schema_version: int = SCHEMA_VERSION
    generated_by: str = "python-normalizer"

    @classmethod
    def from_dict(cls, d: dict) -> "SweepIndex":
        return cls(
            paper=d["paper"],
            run_id=d["run_id"],
            bundle_sha256=d.get("bundle_sha256", ""),
            schema_version=d.get("schema_version", SCHEMA_VERSION),
            generated_by=d.get("generated_by", "python-normalizer"),
            objects=tuple(ObjectRec.from_dict(x) for x in d.get("objects", [])),
            axioms=tuple(AxiomRec.from_dict(x) for x in d.get("axioms", [])),
            packets=tuple(PacketRec.from_dict(x) for x in d.get("packets", [])),
            obligations=tuple(
                ObligationRec.from_dict(x) for x in d.get("obligations", [])
            ),
            lean_targets=tuple(
                LeanTargetRec.from_dict(x) for x in d.get("lean_targets", [])
            ),
            killed=tuple(KilledRec.from_dict(x) for x in d.get("killed", [])),
        )

    def to_dict(self) -> dict:
        # Order matches the plan's data-model block for stable, parity-checkable JSON.
        return {
            "paper": self.paper,
            "run_id": self.run_id,
            "bundle_sha256": self.bundle_sha256,
            "schema_version": self.schema_version,
            "generated_by": self.generated_by,
            "objects": [r.to_dict() for r in self.objects],
            "axioms": [r.to_dict() for r in self.axioms],
            "packets": [r.to_dict() for r in self.packets],
            "obligations": [r.to_dict() for r in self.obligations],
            "lean_targets": [r.to_dict() for r in self.lean_targets],
            "killed": [r.to_dict() for r in self.killed],
        }

    def validate(self) -> None:
        """Raise ValueError on any out-of-domain enum value."""
        for p in self.packets:
            if p.status not in PACKET_STATUSES:
                raise ValueError(f"packet {p.id}: bad status {p.status!r}")
            if p.strength not in STRENGTHS:
                raise ValueError(f"packet {p.id}: bad strength {p.strength!r}")
        for lt in self.lean_targets:
            if lt.lean_status not in LEAN_STATUSES:
                raise ValueError(
                    f"lean_target {lt.id}: bad lean_status {lt.lean_status!r}"
                )


@dataclass(frozen=True)
class CrosswalkLink:
    sweep_id: str
    enc_id: Optional[str] = None
    claim_id: Optional[str] = None
    note: str = ""

    @classmethod
    def from_dict(cls, d: dict) -> "CrosswalkLink":
        return cls(
            sweep_id=d["sweep_id"],
            enc_id=d.get("enc_id"),
            claim_id=d.get("claim_id"),
            note=d.get("note", ""),
        )

    def to_dict(self) -> dict:
        return {
            "sweep_id": self.sweep_id,
            "enc_id": self.enc_id,
            "claim_id": self.claim_id,
            "note": self.note,
        }


@dataclass(frozen=True)
class Crosswalk:
    paper: str
    links: tuple = ()

    @classmethod
    def from_dict(cls, d: dict) -> "Crosswalk":
        return cls(
            paper=d["paper"],
            links=tuple(CrosswalkLink.from_dict(x) for x in d.get("links", [])),
        )

    def to_dict(self) -> dict:
        return {"paper": self.paper, "links": [ln.to_dict() for ln in self.links]}
