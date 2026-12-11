"""Pure actor models and deterministic council social-graph policies.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass, field
from typing import Iterable, Sequence

SCHEMA_VERSION = "omega.council_social_graph.v1"


ROLE_RANK = {
    "procurator": 0,
    "omega_procurator": 0,
    "d_procurator": 0,
    "t_procurator": 0,
    "team_procurator": 0,
    "first_curator": 1,
    "d_first_curator": 1,
    "t_first_curator": 1,
    "team_first_curator": 1,
    "second_curator": 2,
    "d_second_curator": 2,
    "t_second_curator": 2,
    "team_second_curator": 2,
    "secretary": 3,
    "d_secretary": 3,
    "t_secretary": 3,
    "team_secretary": 3,
}


SCHOOL_STEMS = (
    "aletheu",
    "aleth",
    "epign",
    "gnos",
    "logism",
    "syllogism",
    "logos",
    "noes",
    "nous",
    "dianoi",
    "metronom",
    "metron",
    "kriter",
    "kris",
    "techn",
    "synthes",
    "mimes",
    "phantas",
    "eikon",
    "thanat",
    "nemes",
    "phob",
    "oiko",
    "epist",
    "schol",
    "didask",
    "panepist",
)


MENTORS_PER_ACTOR = 2


GUILD_NEIGHBOURS = 2


@dataclass(frozen=True)
class Actor:
    actor_id: str
    council: str
    role: str
    display_name: str
    source_file: str

    @property
    def school(self) -> str:
        for stem in SCHOOL_STEMS:
            if self.council.startswith(stem):
                return stem
        return self.council

    @property
    def rank(self) -> int:
        return ROLE_RANK.get(self.role, 9)


@dataclass(frozen=True)
class Edge:
    source: str
    target: str
    kind: str
    note: str

    def as_dict(self) -> dict:
        return {
            "source": self.source,
            "target": self.target,
            "kind": self.kind,
            "note": self.note,
        }


@dataclass
class Graph:
    edges: list[Edge] = field(default_factory=list)
    external_ancestors: dict[str, list[str]] = field(default_factory=dict)

    def directed(self, kind: str) -> list[Edge]:
        return [e for e in self.edges if e.kind == kind]


class SocialGraphError(RuntimeError):
    """A graph that cannot be built or does not satisfy its own invariants."""


def _digest(*parts: str) -> int:
    """A stable integer for a set of names, so choices replay identically."""
    joined = "\x1f".join(parts).encode("utf-8")
    return int.from_bytes(hashlib.sha256(joined).digest()[:8], "big")


def _pick(candidates: Sequence[Actor], seed_parts: Sequence[str], count: int) -> list[Actor]:
    """Choose `count` candidates deterministically, without replacement.

    Ordering the candidates by their own digest rather than indexing into the
    original order means adding an actor elsewhere in the corpus does not
    reshuffle every existing choice.
    """
    if not candidates:
        return []
    ranked = sorted(candidates, key=lambda a: _digest(*seed_parts, a.actor_id))
    return ranked[:count]


PLACEHOLDER_MENTOR = "historic founders of the domain"


def _total_order(actors: Iterable[Actor]) -> list[Actor]:
    """A strict order on actors: school, then council, then seniority.

    Lineage edges only ever run from earlier to later in this order, which makes
    the mentor graph acyclic by construction rather than by later checking.
    """
    return sorted(actors, key=lambda a: (a.school, a.council, a.rank, a.actor_id))


def build_graph(actors: Sequence[Actor], ancestors: dict[str, list[str]]) -> Graph:
    graph = Graph(external_ancestors=dict(sorted(ancestors.items())))
    ordered = _total_order(actors)
    position = {a.actor_id: i for i, a in enumerate(ordered)}

    by_council: dict[str, list[Actor]] = {}
    by_role: dict[str, list[Actor]] = {}
    for actor in ordered:
        by_council.setdefault(actor.council, []).append(actor)
        by_role.setdefault(actor.role, []).append(actor)

    # Colleagues: everyone in a council works beside everyone else in it. Stored
    # once per unordered pair and expanded on read, so the relation cannot drift
    # out of symmetry.
    for council, members in sorted(by_council.items()):
        for i, left in enumerate(members):
            for right in members[i + 1 :]:
                graph.edges.append(
                    Edge(
                        source=left.actor_id,
                        target=right.actor_id,
                        kind="council_colleague",
                        note=f"serves on council {council}",
                    )
                )

    # Guild: a bounded acquaintance among holders of the same office across
    # councils. Bounded because 75 procurators who all know each other is a
    # clique, and a clique carries no information about who influenced whom.
    for role, holders in sorted(by_role.items()):
        for actor in holders:
            others = [o for o in holders if o.actor_id != actor.actor_id]
            for peer in _pick(others, ("guild", role, actor.actor_id), GUILD_NEIGHBOURS):
                lo, hi = sorted([actor.actor_id, peer.actor_id])
                edge = Edge(lo, hi, "role_guild", f"fellow {role}")
                if edge not in graph.edges:
                    graph.edges.append(edge)

    # Lineage: mentors are drawn from strictly earlier in the total order, so no
    # actor can reach itself by following mentor edges.
    for actor in ordered:
        here = position[actor.actor_id]
        seniors = [a for a in ordered[:here]]
        same_school = [a for a in seniors if a.school == actor.school]
        pool = same_school or seniors
        for mentor in _pick(pool, ("mentor", actor.actor_id), MENTORS_PER_ACTOR):
            graph.edges.append(
                Edge(
                    source=mentor.actor_id,
                    target=actor.actor_id,
                    kind="mentor",
                    note=f"formed in the {mentor.school} tradition",
                )
            )

        # An anti-mentor comes from outside the school: the doctrine this actor
        # defined itself against. Negative inheritance is inheritance.
        outsiders = [a for a in seniors if a.school != actor.school]
        for anti in _pick(outsiders, ("anti", actor.actor_id), 1):
            graph.edges.append(
                Edge(
                    source=anti.actor_id,
                    target=actor.actor_id,
                    kind="anti_mentor",
                    note=f"doctrine rejected; {anti.school} tradition",
                )
            )

    graph.edges.sort(key=lambda e: (e.kind, e.source, e.target))
    return graph


def validate(graph: Graph, actors: Sequence[Actor]) -> list[str]:
    """Findings that must be empty before the graph is written."""
    findings: list[str] = []
    ids = {a.actor_id for a in actors}

    for edge in graph.edges:
        if edge.source not in ids:
            findings.append(f"{edge.kind}: source {edge.source!r} is not an actor")
        if edge.target not in ids:
            findings.append(f"{edge.kind}: target {edge.target!r} is not an actor")
        if edge.source == edge.target:
            findings.append(f"{edge.kind}: {edge.source!r} is tied to itself")

    seen: set[tuple[str, str, str]] = set()
    for edge in graph.edges:
        key = (edge.kind, edge.source, edge.target)
        if key in seen:
            findings.append(f"duplicate {edge.kind} edge {edge.source} -> {edge.target}")
        seen.add(key)

    # Symmetric kinds are stored once per pair; a reversed duplicate means the
    # relation was written twice and could later disagree with itself.
    for kind in ("council_colleague", "role_guild"):
        pairs = {(e.source, e.target) for e in graph.directed(kind)}
        for source, target in sorted(pairs):
            if (target, source) in pairs:
                findings.append(f"{kind}: {source}/{target} stored in both directions")

    cycle = _find_cycle(graph)
    if cycle:
        findings.append("mentor lineage contains a cycle: " + " -> ".join(cycle))

    connected = {e.source for e in graph.edges} | {e.target for e in graph.edges}
    for actor in actors:
        if actor.actor_id not in connected:
            findings.append(f"{actor.actor_id} has no ties at all")

    for actor_id in graph.external_ancestors:
        if actor_id not in ids:
            findings.append(f"external ancestry recorded for unknown actor {actor_id!r}")

    return sorted(set(findings))


def _find_cycle(graph: Graph) -> list[str]:
    """A cycle in the formative edges, if one exists.

    Mentor and anti-mentor edges both assert that one actor shaped another, so
    both are searched: descending from someone you rejected is still descent.
    """
    adjacency: dict[str, list[str]] = {}
    for edge in graph.edges:
        if edge.kind in ("mentor", "anti_mentor"):
            adjacency.setdefault(edge.source, []).append(edge.target)

    WHITE, GREY, BLACK = 0, 1, 2
    colour: dict[str, int] = {}
    stack: list[str] = []

    def walk(node: str) -> list[str]:
        colour[node] = GREY
        stack.append(node)
        for nxt in adjacency.get(node, ()):
            state = colour.get(nxt, WHITE)
            if state == GREY:
                return stack[stack.index(nxt) :] + [nxt]
            if state == WHITE:
                found = walk(nxt)
                if found:
                    return found
        stack.pop()
        colour[node] = BLACK
        return []

    for node in sorted(adjacency):
        if colour.get(node, WHITE) == WHITE:
            found = walk(node)
            if found:
                return found
    return []


def document(graph: Graph, actors: Sequence[Actor], *, derived_from: str) -> dict:
    counts: dict[str, int] = {}
    for edge in graph.edges:
        counts[edge.kind] = counts.get(edge.kind, 0) + 1

    document = {
        "schema_version": SCHEMA_VERSION,
        "kind": "fictional_social_graph",
        "provenance": {
            "fictional": True,
            "generated": True,
            "derived_from": derived_from,
            "determinism": "every choice seeded from sha256 of the actor id",
            "authority_effect": "None",
        },
        "use_policy": {
            "purpose": [
                "council deliberation simulation",
                "adversarial red teaming and governance stress testing",
            ],
            "authority": {
                "authority_effect": "none",
                "model_may_propose": True,
                "model_may_mint_real_world_authority": False,
            },
        },
        "summary": {
            "actors": len(actors),
            "councils": len({a.council for a in actors}),
            "schools": len({a.school for a in actors}),
            "edges": len(graph.edges),
            "edges_by_kind": dict(sorted(counts.items())),
            "actors_with_external_ancestry": len(graph.external_ancestors),
        },
        "edge_kinds": {
            "council_colleague": "symmetric; stored once per pair",
            "role_guild": "symmetric; bounded acquaintance among holders of one office",
            "mentor": "directed, acyclic; source formed target",
            "anti_mentor": "directed, acyclic; target defined itself against source",
        },
        "edges": [e.as_dict() for e in graph.edges],
        "external_ancestors": graph.external_ancestors,
    }
    return document
