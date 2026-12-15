"""Load representation_level_registry.yaml (doctrine §3 / acceptance A1)."""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Any, Mapping

import yaml

from .kinds import AuthorityKind


@dataclass(frozen=True)
class LevelSpec:
    id: str
    native_product: str
    admitted_kinds: frozenset[AuthorityKind]
    forbidden_coercions: frozenset[str]
    notes: str = ""

    def admits(self, kind: AuthorityKind) -> bool:
        return kind in self.admitted_kinds


# Friendly aliases for registry ids
class RepresentationLevel(str):
    """String id matching registry levels.*.id."""

    FOC = "FOC"
    FDA = "FDA"
    MUR = "MUR"
    OR = "OR"
    CS = "CS"
    A = "A"
    LIC046 = "LIC046"
    AUTHINFO021 = "AUTHINFO021"
    AUTH022 = "AUTH022"
    Q = "Q"
    GTOC = "GTOC"
    GTLA = "GTLA"
    OBS011 = "OBS011"
    OMEGA_HOST = "OMEGA_HOST"


def _registry_path() -> Path:
    return (
        Path(__file__).resolve().parent / "data" / "representation_level_registry.yaml"
    )


def _parse_kind(name: str) -> AuthorityKind:
    return AuthorityKind(name)


@lru_cache(maxsize=1)
def load_level_registry() -> dict[str, Any]:
    path = _registry_path()
    with path.open(encoding="utf-8") as f:
        data = yaml.safe_load(f)
    if not isinstance(data, dict):
        raise ValueError("registry root must be a mapping")
    if data.get("schema_version") != "representation_level_registry.v1":
        raise ValueError(f"unsupported registry schema: {data.get('schema_version')}")
    return data


@lru_cache(maxsize=1)
def level_specs() -> Mapping[str, LevelSpec]:
    data = load_level_registry()
    out: dict[str, LevelSpec] = {}
    for row in data["levels"]:
        kinds = frozenset(_parse_kind(k) for k in row["admitted_kinds"])
        forbidden = frozenset(row.get("forbidden_coercions") or [])
        out[row["id"]] = LevelSpec(
            id=row["id"],
            native_product=row["native_product"],
            admitted_kinds=kinds,
            forbidden_coercions=forbidden,
            notes=row.get("notes") or "",
        )
    return out


def get_level(level_id: str) -> LevelSpec:
    specs = level_specs()
    if level_id not in specs:
        raise KeyError(f"unknown representation level: {level_id!r}")
    return specs[level_id]


def kind_allowed_at_level(level_id: str, kind: AuthorityKind) -> bool:
    return get_level(level_id).admits(kind)
