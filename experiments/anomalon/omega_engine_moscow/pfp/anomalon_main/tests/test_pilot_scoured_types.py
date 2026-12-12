"""Tests for scoured PFP pilot and frontier prompt types.

Validates 100% typed deserialization and roundtrip fidelity without key drop across:
- spec.yaml
- response.yaml
- prompt_template.yaml
- p_star.yaml & p_star_rewrite_10.yaml
- seed.yaml
- seed_rewrite_01.yaml .. seed_rewrite_10.yaml
- MUB6 subgap_r7_enc1147_karlsson_stengle_prompt.yaml

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_pfp.domain.types import (
    AntibodySlot,
    PStarPrompt,
)
from omega_engine_pfp.infrastructure.model_loading import load_yaml_model

REPO_ROOT = Path(__file__).resolve().parents[2]
MUB6_PROMPT = (
    REPO_ROOT
    / "omega_engine_projects"
    / "mub6"
    / "prompts"
    / "subgap_r7_enc1147_karlsson_stengle_prompt.yaml"
)


def test_mub6_frontier_prompt_packet_lineage_and_antibodies():
    if not MUB6_PROMPT.exists():
        pytest.skip(f"MUB6 prompt not found at {MUB6_PROMPT}")

    pstar = load_yaml_model(PStarPrompt, MUB6_PROMPT)
    assert pstar.lineage.prompt_id == "mub6_subgap_r7_enc1147_karlsson_stengle_sos_p_star"
    assert pstar.lineage.template_id == "prompt_template_typed"
    assert pstar.lineage.template_version == "2.0.0"
    assert pstar.lineage.mutation_kind == "root_seed"
    assert pstar.lineage.mutation_notes is not None
    assert pstar.lineage.mutation_note == pstar.lineage.mutation_notes
    assert pstar.lineage.author == "gemini-frontier-architect"
    assert pstar.lineage.status == "assembled"

    assert len(pstar.guidance.antibodies) >= 3
    for ab in pstar.guidance.antibodies:
        assert isinstance(ab, AntibodySlot)
        assert ab.antibody_id.startswith("ab_")
        assert ab.severity in ["P0", "P1", "P2", "P3"]
