"""YAML actor dossier readers and social-graph artifact encoder.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Sequence

import yaml

from omega_engine_cognitive_operations.infrastructure.corpus_paths import (
    FORMS_SUBPATH,
)
from omega_engine_governance.domain.actor_corpus.social_graph import (
    PLACEHOLDER_MENTOR,
    Actor,
    Graph,
    SocialGraphError,
    document,
)

_SAFE_LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)


def _read_model(path: Path) -> dict | None:
    try:
        raw = yaml.load(path.read_text(encoding="utf-8", errors="replace"), Loader=_SAFE_LOADER)
    except yaml.YAMLError as err:
        raise SocialGraphError(f"{path.name}: unreadable YAML: {err}") from err
    model = (raw or {}).get("anomalon_actor_model")
    return model if isinstance(model, dict) else None


def parse_actor(path: Path) -> Actor | None:
    """Read one dossier. Returns None when the file is not an actor model."""
    model = _read_model(path)
    if model is None:
        return None
    return _actor_from_model(model, path)


def _actor_from_model(model: dict, path: Path) -> Actor:
    meta = model.get("metadata") or {}
    actor_id = meta.get("actor_id")
    if not actor_id:
        raise SocialGraphError(f"{path.name}: actor model with no actor_id")

    stem = path.stem
    for suffix in ("_v1.0", "_v1"):
        if stem.endswith(suffix):
            stem = stem[: -len(suffix)]
            break
    council, _, role = stem.partition("_")
    return Actor(
        actor_id=actor_id,
        council=council,
        role=role or "member",
        display_name=meta.get("display_name") or actor_id,
        source_file=path.name,
    )


def load_corpus(forms_dir: Path) -> tuple[list[Actor], dict[str, list[str]]]:
    """Actors and their external ancestry, from a single pass over the dossiers.

    One pass rather than two: the corpus is 317 files and the graph is rebuilt
    on every check, so parsing each dossier twice doubled the cost of every
    verification for no benefit.
    """
    actors: list[Actor] = []
    ancestors: dict[str, list[str]] = {}
    seen: dict[str, str] = {}

    for path in sorted(forms_dir.glob("*.yaml")):
        model = _read_model(path)
        if model is None:
            continue
        actor = _actor_from_model(model, path)
        if actor.actor_id in seen:
            raise SocialGraphError(
                f"duplicate actor_id {actor.actor_id!r} in "
                f"{seen[actor.actor_id]} and {actor.source_file}"
            )
        seen[actor.actor_id] = actor.source_file
        actors.append(actor)

        names = [
            text
            for entry in (model.get("biography") or {}).get("education") or []
            for mentor in ((entry.get("intellectual_effect") or {}).get("mentors") or [])
            if (text := str(mentor).strip()) and text.lower() != PLACEHOLDER_MENTOR
        ]
        if names:
            ancestors[actor.actor_id] = names

    if not actors:
        raise SocialGraphError(f"no actor dossiers under {forms_dir}")
    return actors, ancestors


def load_actors(forms_dir: Path) -> list[Actor]:
    return load_corpus(forms_dir)[0]


def external_ancestors(forms_dir: Path) -> dict[str, list[str]]:
    """Named intellectual forebears who are not themselves actors.

    Carnap, Church, Godel and the rest are inheritance, not cast: they can shape
    a council's doctrine but nothing can propagate back to them at runtime.
    """
    return load_corpus(forms_dir)[1]


def render(graph: Graph, actors: Sequence[Actor]) -> str:
    record = document(graph, actors, derived_from=FORMS_SUBPATH.as_posix())
    header = (
        "# Council social graph -- generated, do not hand-edit.\n"
        "#\n"
        "# Rebuild with:\n"
        "#   python -m omega_engine_governance.frontend.cli.council_social_graph_cli --write\n"
        "#\n"
        "# The actor dossiers are the source of truth for who exists; this file is\n"
        "# the source of truth for who formed whom. AuthorityEffect: None.\n"
    )
    body = yaml.safe_dump(record, sort_keys=False, allow_unicode=True, width=100)
    return header + body
