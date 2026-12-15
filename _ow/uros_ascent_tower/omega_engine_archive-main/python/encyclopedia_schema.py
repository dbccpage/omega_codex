"""encyclopedia_schema.py — Canonical Encyclopedia Schema & Vocabulary Loader.

Loads the declarative specification from `encyclopedia_schema.yaml` at:
  `omega_engine/research/encyclopedia/schema/encyclopedia_schema.yaml`

Eliminates hardcoded magic strings and enum sets across skills and tools.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any
import yaml

SCHEMA_RELATIVE_PATH = Path(
    "omega_engine/research/encyclopedia/schema/encyclopedia_schema.yaml"
)

# Fallback default values if YAML cannot be located
_DEFAULT_KINDS = {
    "theorem",
    "lemma",
    "proposition",
    "corollary",
    "definition",
    "axiom",
    "conjecture",
    "obligation",
    "example",
    "counterexample",
}
_DEFAULT_STATUSES = {
    "PROVED",
    "PROVED-PROSE",
    "MECHANIZED",
    "CONDITIONAL",
    "SKETCH",
    "OPEN",
    "CONJECTURE",
    "DEFINED",
    "STANDARD",
    "INTERPRETIVE",
    "RETIRED",
}
_DEFAULT_PROVED_STATUSES = {"PROVED", "PROVED-PROSE", "MECHANIZED"}
_DEFAULT_LAYERS = {
    "foundations",
    "gtla",
    "gtfoc",
    "gtfda",
    "gtmur",
    "gtor",
    "gttc",
    "gtta",
    "operad",
    "epk",
    "symbol-game",
    "quantum",
    "q",
}
_DEFAULT_LEAN_STATUSES = {
    "NOT-STARTED",
    "TARGETED",
    "IN-PROGRESS",
    "MECHANIZED-PARTIAL",
    "MECHANIZED",
    "BLOCKED-UPSTREAM",
    "NOT-PLANNED",
}
_DEFAULT_TOWER_LEVELS = {"L1", "L2", "L3", "L4", "L5", "L6", "global", "null"}
_DEFAULT_PRIMITIVES = {
    "difference",
    "descent",
    "impossibility",
    "permission",
    "repair",
    "quotient",
    "closure",
    "authority",
    "null",
}
_DEFAULT_MIGRATION_STATES = {"EXTRACTED", "VERIFIED"}
_DEFAULT_ALIAS_NAMESPACES = {"spine", "paper", "pl", "po", "gt"}
_DEFAULT_LIST_FIELDS = {
    "aliases",
    "sources",
    "uses",
    "lean_refs",
    "conditional_on",
    "impl_refs",
}
_DEFAULT_PROGRAMME_MNEMONICS = {
    "000_witnessed_difference": "wd",
    "001_coda": "gt",
    "002_finite_obstruction_calculus": "foc",
    "003_quantum_foundations": "qf",
    "004_projection_obstruction": "po",
    "005_gauge_selection": "gs",
    "006_ai_evaluation": "ae",
    "007_authority_firewall": "af",
    "008_engine_runtime": "er",
    "010_general_relativity": "gr",
    "011_mind_and_consciousness": "mc",
    "012_mutually_unbiased_bases": "mub",
}
_DEFAULT_LEGACY_FIELD_MAP = {
    "kind": {
        "doctrine": "proposition",
        "theorem-package": "theorem",
        "concept": "definition",
    },
    "status": {"IMPLEMENTATION-CHECKED": "INTERPRETIVE"},
    "lean_status": {"NOT-NEEDED": "NOT-PLANNED"},
    "migration": {
        "MANUAL": "VERIFIED",
        "NEW": "EXTRACTED",
    },
    "primitive": {"PrimitiveDifference": "difference"},
}


@dataclass(frozen=True)
class EncyclopediaSchema:
    kinds: set[str]
    statuses: set[str]
    proved_statuses: set[str]
    layers: set[str]
    lean_statuses: set[str]
    tower_levels: set[str]
    primitives: set[str]
    migration_states: set[str]
    alias_namespaces: set[str]
    list_fields: set[str]
    programme_mnemonics: dict[str, str]
    legacy_field_map: dict[str, dict[str, str]]
    schema_path: Path | None = None


def find_repo_root(start_path: Path | None = None) -> Path:
    start = (start_path or Path(__file__)).resolve()
    for parent in [start] + list(start.parents):
        if (parent / SCHEMA_RELATIVE_PATH).exists():
            return parent
    return start.parents[3] if len(start.parents) > 3 else start.root


def load_encyclopedia_schema(repo_root: Path | None = None) -> EncyclopediaSchema:
    root = repo_root or find_repo_root()
    yaml_path = root / SCHEMA_RELATIVE_PATH
    if not yaml_path.exists():
        return EncyclopediaSchema(
            kinds=_DEFAULT_KINDS,
            statuses=_DEFAULT_STATUSES,
            proved_statuses=_DEFAULT_PROVED_STATUSES,
            layers=_DEFAULT_LAYERS,
            lean_statuses=_DEFAULT_LEAN_STATUSES,
            tower_levels=_DEFAULT_TOWER_LEVELS,
            primitives=_DEFAULT_PRIMITIVES,
            migration_states=_DEFAULT_MIGRATION_STATES,
            alias_namespaces=_DEFAULT_ALIAS_NAMESPACES,
            list_fields=_DEFAULT_LIST_FIELDS,
            programme_mnemonics=_DEFAULT_PROGRAMME_MNEMONICS,
            legacy_field_map=_DEFAULT_LEGACY_FIELD_MAP,
            schema_path=None,
        )

    try:
        with open(yaml_path, "r", encoding="utf-8") as f:
            data: dict[str, Any] = yaml.safe_load(f) or {}
    except Exception:
        return EncyclopediaSchema(
            kinds=_DEFAULT_KINDS,
            statuses=_DEFAULT_STATUSES,
            proved_statuses=_DEFAULT_PROVED_STATUSES,
            layers=_DEFAULT_LAYERS,
            lean_statuses=_DEFAULT_LEAN_STATUSES,
            tower_levels=_DEFAULT_TOWER_LEVELS,
            primitives=_DEFAULT_PRIMITIVES,
            migration_states=_DEFAULT_MIGRATION_STATES,
            alias_namespaces=_DEFAULT_ALIAS_NAMESPACES,
            list_fields=_DEFAULT_LIST_FIELDS,
            programme_mnemonics=_DEFAULT_PROGRAMME_MNEMONICS,
            legacy_field_map=_DEFAULT_LEGACY_FIELD_MAP,
            schema_path=yaml_path,
        )

    return EncyclopediaSchema(
        kinds=set(data.get("kinds", _DEFAULT_KINDS)),
        statuses=set(data.get("statuses", _DEFAULT_STATUSES)),
        proved_statuses=set(data.get("proved_statuses", _DEFAULT_PROVED_STATUSES)),
        layers=set(data.get("layers", _DEFAULT_LAYERS)),
        lean_statuses=set(data.get("lean_statuses", _DEFAULT_LEAN_STATUSES)),
        tower_levels=set(data.get("tower_levels", _DEFAULT_TOWER_LEVELS)),
        primitives=set(data.get("primitives", _DEFAULT_PRIMITIVES)),
        migration_states=set(data.get("migration_states", _DEFAULT_MIGRATION_STATES)),
        alias_namespaces=set(data.get("alias_namespaces", _DEFAULT_ALIAS_NAMESPACES)),
        list_fields=set(data.get("list_fields", _DEFAULT_LIST_FIELDS)),
        programme_mnemonics=dict(
            data.get("programme_mnemonics", _DEFAULT_PROGRAMME_MNEMONICS)
        ),
        legacy_field_map=dict(data.get("legacy_field_map", _DEFAULT_LEGACY_FIELD_MAP)),
        schema_path=yaml_path,
    )
