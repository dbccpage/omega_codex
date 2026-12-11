"""Repo-relative corpus paths. AuthorityEffect: None."""

from __future__ import annotations

from pathlib import Path

DOCS = Path("omega_engine_cognitive_operations/documentation")
SAP = DOCS / "special_access_programs"
FORMS_SUBPATH = SAP / "ana_000_forms_council_members"
GRAPH_SUBPATH = SAP / "ana_001_social_graph_v1.0.yaml"
BINDING_SUBPATH = SAP / "ana_002_actor_skill_binding_v1.0.yaml"
LADDER_SUBPATH = SAP / "ana_003_competence_ladder_v1.0.yaml"
EXPLOITS_SUBPATH = DOCS / "basis_cognitive_exploits.jsonl"
DIRECTORATES_SUBPATH = DOCS / "directorates"
BUREAUS_SUBPATH = DOCS / "bureaus"
NKVD_SUBPATH = DOCS / "nkvd"
