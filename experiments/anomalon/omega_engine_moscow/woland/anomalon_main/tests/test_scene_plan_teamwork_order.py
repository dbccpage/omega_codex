"""The teamwork role order is declared data shared with the Rust scene plan.

``the_master_and_margarita/scene_plans/teamwork_retinue_order_v1.json`` is walked by
``omega_woland::scene_plan``; this test pins that its nominal path is ``RETINUE_ROLE_ORDER``
and that its repair bound is the ``max_repairs`` ceiling. AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

from omega_engine_woland.use_cases.teamwork.brief import RETINUE_ROLE_ORDER
from omega_engine_woland.use_cases.teamwork.run import TeamworkRun

PLAN = Path(__file__).resolve().parents[1] / "the_master_and_margarita" / "scene_plans" / "teamwork_retinue_order_v1.json"
NOMINAL = ("PASS", "PROPOSED")


def _plan() -> dict:
    return json.loads(PLAN.read_text(encoding="utf-8"))


def _nominal_path(graph: dict) -> list[str]:
    scenes = {scene["scene_id"]: scene for scene in graph["scenes"]}
    current, path = graph["entry_scene_id"], []
    while True:
        path.append(current)
        if scenes[current]["terminal"]:
            return path
        edges = [edge for edge in graph["transitions"] if edge["source_scene_id"] == current
                 and any(status in edge["trigger_statuses"] for status in NOMINAL)]
        current = min(edges, key=lambda edge: (edge["priority"], edge["transition_id"]))["target_scene_id"]
        assert len(path) <= len(scenes)


def test_nominal_path_is_the_retinue_role_order() -> None:
    path = _nominal_path(_plan()["graph"])
    assert tuple(scene for scene in path if scene != "host_cohort") == RETINUE_ROLE_ORDER


def test_repair_bound_is_the_max_repairs_ceiling() -> None:
    scenes = {scene["scene_id"]: scene for scene in _plan()["graph"]["scenes"]}
    ceiling = next(item.le for item in TeamworkRun.model_fields["max_repairs"].metadata if hasattr(item, "le"))
    assert scenes["repair"]["max_visits"] == ceiling
    assert scenes["repair"]["required_seat_ids"] == ["margarita"]
    assert all(scenes[role]["max_visits"] == ceiling + 1 for role in RETINUE_ROLE_ORDER[6:21])


def test_plan_declares_no_authority_and_one_scene_at_a_time() -> None:
    plan = _plan()
    assert plan["authority_effect"] == "None"
    assert plan["max_parallel"] == 1
