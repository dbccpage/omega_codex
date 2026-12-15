"""Pure council actor-to-skill competence binding.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Sequence

from .social_graph import Actor, _pick

SCHEMA_VERSION = "omega.actor_skill_binding.v1"


HOSTS = (".agents", ".claude", ".codex", ".grok")


UNBOUND_FAMILIES: dict[str, tuple[str, ...]] = {
    "techne": ("technitai", "technologos", "sadc"),
    "rip": (),
    "auto": (),
    "ow": (),
    "theoria": ("noesis", "gnosis", "epignosis"),
    "nomos": ("dikaiosyne", "logos"),
    "omega": (),
}


class ActorSkillBindingError(RuntimeError):
    """The binding could not be built from the corpus as it stands."""


@dataclass(frozen=True)
class Binding:
    skill: str
    actor_id: str
    council: str
    role: str
    basis: str

    def as_dict(self) -> dict[str, str]:
        return {
            "skill": self.skill,
            "actor_id": self.actor_id,
            "council": self.council,
            "role": self.role,
            "basis": self.basis,
        }


@dataclass(frozen=True)
class Unbound:
    skill: str
    family: str
    candidate_councils: tuple[str, ...]

    def as_dict(self) -> dict[str, object]:
        return {
            "skill": self.skill,
            "family": self.family,
            "candidate_councils": list(self.candidate_councils),
        }


def _family(skill: str) -> str:
    return skill.split("-", 1)[0]


def build_bindings(
    actors: Sequence[Actor], skills: Sequence[str]
) -> tuple[list[Binding], list[Unbound]]:
    councils = {actor.council for actor in actors}
    by_council: dict[str, list[Actor]] = {}
    for actor in actors:
        by_council.setdefault(actor.council, []).append(actor)

    bound: list[Binding] = []
    unbound: list[Unbound] = []

    for skill in skills:
        council = skill if skill in councils else None
        if council is None:
            # Longest council name first, so `metronomos` is preferred over
            # `metron` when a skill name begins with both.
            for candidate in sorted(councils, key=len, reverse=True):
                if skill.startswith(candidate + "-"):
                    council = candidate
                    break

        if council is None:
            family = _family(skill)
            unbound.append(
                Unbound(
                    skill=skill,
                    family=family,
                    candidate_councils=UNBOUND_FAMILIES.get(family, ()),
                )
            )
            continue

        holders = _pick(by_council[council], ("skill", skill), 1)
        if not holders:
            raise ActorSkillBindingError(f"council {council!r} has no members")
        holder = holders[0]
        bound.append(
            Binding(
                skill=skill,
                actor_id=holder.actor_id,
                council=council,
                role=holder.role,
                basis="skill name is a council name",
            )
        )

    bound.sort(key=lambda b: b.skill)
    unbound.sort(key=lambda u: u.skill)
    return bound, unbound


def validate(
    bound: Sequence[Binding],
    unbound: Sequence[Unbound],
    actors: Sequence[Actor],
    skills: Sequence[str],
) -> list[str]:
    """Findings that must be empty before the artifact is written."""
    findings: list[str] = []
    actor_ids = {actor.actor_id for actor in actors}
    skill_set = set(skills)

    for binding in bound:
        if binding.actor_id not in actor_ids:
            findings.append(f"{binding.skill}: actor {binding.actor_id!r} is not in the corpus")
        if binding.skill not in skill_set:
            findings.append(f"{binding.skill}: no such skill on disk")

    covered = [b.skill for b in bound] + [u.skill for u in unbound]
    if sorted(covered) != sorted(skills):
        missing = sorted(skill_set - set(covered))
        findings.append(f"{len(missing)} skills neither bound nor recorded unbound: {missing[:5]}")

    seen: set[str] = set()
    for binding in bound:
        if binding.skill in seen:
            findings.append(f"{binding.skill}: bound more than once")
        seen.add(binding.skill)

    return findings


def document(
    bound: Sequence[Binding],
    unbound: Sequence[Unbound],
    actors: Sequence[Actor],
    skills: Sequence[str],
    *,
    derived_from: str,
    skills_from: str,
) -> dict:
    families: dict[str, int] = {}
    for entry in unbound:
        families[entry.family] = families.get(entry.family, 0) + 1

    document = {
        "schema_version": SCHEMA_VERSION,
        "kind": "actor_skill_binding",
        "provenance": {
            "fictional": True,
            "generated": True,
            "derived_from": derived_from,
            "skills_from": skills_from,
            "determinism": "every choice seeded from sha256 of the actor id",
            "authority_effect": "None",
        },
        "use_policy": {
            "purpose": [
                "answer which actor is competent at a skill",
                "give a wrong binding somewhere to be a red test",
            ],
            "authority": {
                "authority_effect": "none",
                "model_may_propose": True,
                "model_may_mint_real_world_authority": False,
            },
            "note": (
                "A binding records competence. It never records permission: an "
                "actor bound to a skill may not authorize its use."
            ),
        },
        "summary": {
            "actors": len(actors),
            "skills": len(skills),
            "bound": len(bound),
            "unbound": len(unbound),
            "unbound_by_family": dict(sorted(families.items())),
        },
        "binding_basis": {
            "skill name is a council name": (
                "The skill names its council outright, so the council is read "
                "from the estate rather than chosen. The holder within that "
                "council is seeded from sha256."
            ),
        },
        "bindings": [b.as_dict() for b in bound],
        "unbound": [u.as_dict() for u in unbound],
    }
    return document
