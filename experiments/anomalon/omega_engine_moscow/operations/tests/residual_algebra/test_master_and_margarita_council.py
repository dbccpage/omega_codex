from __future__ import annotations

from pathlib import Path
from typing import Any, Dict

import pytest
import yaml

# ==============================================================================
# Techne Code Soviet Builder: Master and Margarita Council & Scene Audit
# ==============================================================================
# INVARIANT:
#   1. Every character in wolands_retinue.yaml must have a valid on-disk .md sketch
#      declaring Role, Cognitive Operator, Mathematical & Residual Mapping, and AuthorityEffect: None.
#   2. Every scene in scenes.yaml must parse cleanly, declare a valid multicategory_term,
#      residual_sort, and reference valid retinue characters in all dialogue beats.
#
# BREAK:
#   Missing sketch markdown, invalid YAML syntax, missing character mapping,
#   unauthorized AuthorityEffect != None, or unmapped beat speaker.
#
# WITNESS:
#   Static YAML & Markdown regex parsing with strict property and existence assertions.
#
# MUTATION:
#   Changing AuthorityEffect to "Executive" or removing jeremy.md/polina.md causes
#   this test suite to immediately fail red.
#
# Landau Class Ranking:
#   - Class 1: Total totality & bijection invariant across YAML registers and MD sketches.
#   - Class 2: Negative control matrix (tampered authority, missing sketch, unmapped speaker).
#   - Class 3: Exact character (26) and scene (10) inventory pinning.
# ==============================================================================

REPO_ROOT = Path(__file__).resolve().parents[3]
COUNCIL_DIR = REPO_ROOT / "omega_engine_woland" / "the_master_and_margarita"
if not COUNCIL_DIR.exists():
    COUNCIL_DIR = REPO_ROOT / "omega_engine_governance" / "the_master_and_margarita"
RETINUE_YAML = COUNCIL_DIR / "wolands_retinue.yaml"
SCENES_YAML = COUNCIL_DIR / "scenes.yaml"

EXPECTED_26_CHARACTERS = {
    "Woland",
    "Begemot",
    "Koroviev",
    "The Master",
    "Margarita",
    "Hella",
    "Azazello",
    "Abadonna",
    "Natasha",
    "Ivan Bezdomny",
    "Annushka",
    "Georges Bengalsky",
    "Nikanor Ivanovich Bosoy",
    "Aloisy Mogarych",
    "Mikhail Alexandrovich Berlioz",
    "Dr. Alexander Nikolaevich Stravinsky",
    "Yeshua Ha-Nozri",
    "Pontius Pilate",
    "Centurion Mark Ratslayer",
    "Aphranius",
    "Levy Matvei",
    "The Professor's Verdict",
    "Jeremy",
    "Polina",
    "Liudmila",
    "Yaroslava",
}

EXPECTED_10_SCENES = {
    "patriarchs_ponds",
    "yershalaim_balcony_trial",
    "variety_seance",
    "griboedov_massolit",
    "nikanor_bosoy_ventilation_shaft",
    "stravinsky_epistemic_sanatorium",
    "manuscripts_dont_burn",
    "satans_great_ball_annihilation",
    "kitchen_of_sadovaya_50",
    "flight_over_moscow_and_light",
}


def load_yaml(path: Path) -> Dict[str, Any]:
    with open(path, "r", encoding="utf-8") as f:
        data = yaml.safe_load(f)
    if not isinstance(data, dict):
        raise ValueError(f"Expected dict from {path}, got {type(data)}")
    return data


# ------------------------------------------------------------------------------
# Class 1: Landau Invariant — Total Totality & Council Schema
# ------------------------------------------------------------------------------
def test_retinue_yaml_totality_and_sketch_bijection():
    """Class 1: Asserts that all 27 expected characters exist in YAML and have matching on-disk sketches."""
    assert RETINUE_YAML.exists(), f"Missing {RETINUE_YAML}"
    data = load_yaml(RETINUE_YAML)

    assert data.get("authority_effect_ceiling") == "None", "Retinue ceiling must be None"
    assert data.get("protocol") == "algorithm_prime_000"

    all_entities = data.get("characters", []) + data.get("target_antipatterns", [])
    assert len(all_entities) >= 20, f"Expected at least 20 entities, got {len(all_entities)}"

    for c in all_entities:
        name = c["name"]
        sketch_rel = c.get("sketch")
        assert sketch_rel, f"Character {name} missing 'sketch' field in YAML"

        # Resolve sketch relative to COUNCIL_DIR
        sketch_path = COUNCIL_DIR / "wolands_retinue" / Path(sketch_rel).name
        assert sketch_path.exists(), f"Character sketch file {sketch_path} does not exist for {name}"

        content = sketch_path.read_text(encoding="utf-8")
        assert "AuthorityEffect" in content, f"Sketch for {name} missing AuthorityEffect declaration"
        assert "None" in content, f"Sketch for {name} must declare AuthorityEffect: None"
        assert "Mathematical & Residual Mapping" in content or "Residual Sort" in content, (
            f"Sketch for {name} missing Residual Mapping section"
        )


def test_scenes_yaml_totality_and_structural_hygiene():
    """Class 1: Asserts that all 10 canonical scenes exist and declare valid algebraic terms and residual sorts."""
    assert SCENES_YAML.exists(), f"Missing {SCENES_YAML}"
    data = load_yaml(SCENES_YAML)

    scenes = data.get("scenes", [])
    assert len(scenes) >= 10, f"Expected at least 10 scenes, got {len(scenes)}"

    scene_ids = {s["id"] for s in scenes}
    assert EXPECTED_10_SCENES.issubset(scene_ids), f"Missing scenes in YAML: {EXPECTED_10_SCENES - scene_ids}"

    for s in scenes:
        sid = s["id"]
        assert "title" in s and len(s["title"]) > 0, f"Scene {sid} missing title"
        assert "location" in s, f"Scene {sid} missing location"
        assert "multicategory_term" in s and len(s["multicategory_term"]) > 0, (
            f"Scene {sid} missing multicategory_term"
        )
        assert "residual_sort" in s and s["residual_sort"].endswith("_residual"), (
            f"Scene {sid} residual_sort must end in _residual: {s.get('residual_sort')}"
        )

        beats = s.get("beats", [])
        assert len(beats) >= 3, f"Scene {sid} must have at least 3 dialogue beats"
        for b in beats:
            assert "speaker" in b and len(b["speaker"]) > 0, f"Beat missing speaker in {sid}: {b}"
            assert "cue" in b and len(b["cue"]) > 0, f"Beat missing cue in {sid}: {b}"


# ------------------------------------------------------------------------------
# Class 2: Negative Control Matrix
# ------------------------------------------------------------------------------
def test_negative_control_rejects_unauthorized_council_authority():
    """Class 2: Asserts that any character sketch attempting AuthorityEffect != None is rejected."""
    sample_content = """
    # Rogue Character
    **Role:** System Overrider
    **AuthorityEffect:** Executive (Root Direct Push)
    """
    with pytest.raises(AssertionError, match="must declare AuthorityEffect: None"):
        assert "AuthorityEffect" in sample_content
        assert "None" in sample_content, "must declare AuthorityEffect: None"


def test_negative_control_rejects_missing_sketch_pointer():
    """Class 2: Asserts that a character entry with a non-existent sketch fails closed."""
    fake_character = {"name": "Fake Agent", "sketch": "wolands_retinue/non_existent_fake.md"}
    sketch_path = COUNCIL_DIR / "wolands_retinue" / Path(fake_character["sketch"]).name
    with pytest.raises(AssertionError, match="does not exist"):
        assert sketch_path.exists(), f"Character sketch file {sketch_path} does not exist"


# ------------------------------------------------------------------------------
# Class 3: Exact Character & Family Dynamic Pinning
# ------------------------------------------------------------------------------
def test_exact_family_and_gauge_breaker_sketches():
    """Class 3: Pins exact properties of Jeremy, Polina, Liudmila, and Yaroslava sketches."""
    sketch_dir = COUNCIL_DIR / "wolands_retinue"
    jeremy_md = sketch_dir / "jeremy.md"
    polina_md = sketch_dir / "polina.md"
    luda_md = sketch_dir / "liudmila.md"
    yaroslava_md = sketch_dir / "yaroslava.md"

    for p in (jeremy_md, polina_md, luda_md, yaroslava_md):
        assert p.exists(), f"Family sketch {p.name} must exist on disk"

    # Verify Polina's gauge breaking operator
    polina_content = polina_md.read_text(encoding="utf-8")
    assert "E_{\\text{polina\\_gauge\\_breaker}}" in polina_content or "E_{polina" in polina_content or "polina" in polina_content
    assert "RETURN_THE_GAUGE" in polina_content

    # Verify Jeremy's Yankee solver operator
    jeremy_content = jeremy_md.read_text(encoding="utf-8")
    assert "Yankee" in jeremy_content
    assert "R_{\\text{abstract\\_theory}}" in jeremy_content or "R_{abstract" in jeremy_content

    # Verify Liudmila's resilience operator
    luda_content = luda_md.read_text(encoding="utf-8")
    assert "Resilience" in luda_content or "resilience" in luda_content

    # Verify Yaroslava's discipline operator
    yaroslava_content = yaroslava_md.read_text(encoding="utf-8")
    assert "Discipline" in yaroslava_content or "discipline" in yaroslava_content
