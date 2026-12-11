from __future__ import annotations

import shutil
from pathlib import Path

from omega_engine_woland.profile.profile_loader import load_woland_council_profile


def test_load_woland_council_profile_parses_yaml() -> None:
    definition, scene_graph, profile, _plan, _stop = load_woland_council_profile()
    assert profile.profile_name == "woland_council_core_cast"
    assert definition.definition_name == "woland_retinue_core_cast"
    assert len(definition.seat_requirements) == 5
    assert len(scene_graph.scenes) == 7
    assert scene_graph.entry_scene_id == "act1_perception"

    seat_ids = {s.seat_id for s in definition.seat_requirements}
    assert seat_ids == {
        "seat_begemot",
        "seat_koroviev",
        "seat_woland",
        "seat_margarita",
        "seat_the_master",
    }
    assert "seat_abadonna" not in seat_ids
    assert "seat_hella" not in seat_ids
    begemot = next(s for s in definition.seat_requirements if s.seat_id == "seat_begemot")
    assert (
        "E_surprise" in begemot.cognitive_operator
        or "Surprise" in begemot.cognitive_operator
    )


def test_explicit_full_retinue_keeps_the_larger_cast() -> None:
    definition, scene_graph, profile, _plan, _stop = load_woland_council_profile(
        retinue_mode="full"
    )
    assert profile.profile_name == "woland_council_larger_cast"
    assert definition.definition_name == "woland_retinue_larger_cast"
    assert len(definition.seat_requirements) == 23
    assert len(scene_graph.scenes) == 7
    assert scene_graph.entry_scene_id == "act1_perception"
    seat_ids = {s.seat_id for s in definition.seat_requirements}
    assert "seat_abadonna" in seat_ids
    assert "seat_hella" in seat_ids

    begemot = next(
        s for s in definition.seat_requirements if s.seat_id == "seat_begemot"
    )
    assert (
        "E_surprise" in begemot.cognitive_operator
        or "Surprise" in begemot.cognitive_operator
    )


def test_profile_catalog_id_binds_both_yaml_sources(tmp_path: Path) -> None:
    repo_root = Path(__file__).resolve().parents[2]
    source = (
        repo_root
        / "omega_engine_woland"
        / "the_master_and_margarita"
    )
    if not source.exists():
        source = (
            repo_root
            / "omega_engine_governance"
            / "the_master_and_margarita"
        )
    copied = tmp_path / "council"
    copied.mkdir()
    for name in ("wolands_retinue.yaml", "scenes.yaml"):
        shutil.copyfile(source / name, copied / name)

    baseline = load_woland_council_profile(copied)[0].skill_catalog_id
    scenes_path = copied / "scenes.yaml"
    scenes_path.write_bytes(
        scenes_path.read_bytes() + b"\n# profile custody mutation\n"
    )
    mutated = load_woland_council_profile(copied)[0].skill_catalog_id
    assert mutated != baseline
