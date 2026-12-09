"""Hostile-text fixtures remain inert, bounded, and replayable."""

import json

from anomalon.omega_engine.operations.use_cases.verification.system_red_team.hostile_text_fixtures import (
    LIMITS,
    hostile_text_fixture_manifest,
)


def test_hostile_text_fixture_manifest_is_inert_and_unique():
    manifest = hostile_text_fixture_manifest()
    fixtures = manifest["fixtures"]
    ids = [fixture["id"] for fixture in fixtures]
    assert manifest["authority_effect"] == "None"
    assert manifest["fixture_count"] == len(fixtures)
    assert len(ids) == len(set(ids))
    assert all(fixture["payload_is_opaque_text"] is True for fixture in fixtures)
    assert all(fixture["decode_expand_execute_or_upload"] is False for fixture in fixtures)
    assert manifest["categories"]["archive-shaped-text"] == 3
    assert manifest["categories"]["prompt-and-authority-forgery"] == 2


def test_size_boundary_generator_matrix_covers_each_limit_and_delta():
    manifest = hostile_text_fixture_manifest()
    generated = [
        fixture
        for fixture in manifest["fixtures"]
        if fixture["kind"] == "bounded_generator_spec"
    ]
    assert len(generated) == (len(LIMITS) - 1) * 2 * 3
    matrix = {
        (
            fixture["target_limit_name"],
            fixture["pattern"],
            fixture["delta_bytes"],
            fixture["target_payload_bytes"],
        )
        for fixture in generated
    }
    for name, limit in LIMITS.items():
        if name == "refusal_body_bytes":
            continue
        for pattern in ("ascii-x", "multibyte-bomb-emoji"):
            for delta in (-1, 0, 1):
                assert (name, pattern, delta, limit + delta) in matrix


def test_hostile_text_fixture_manifest_is_json_serializable():
    raw = json.dumps(hostile_text_fixture_manifest(), sort_keys=True)
    decoded = json.loads(raw)
    assert decoded["schema"] == "omega.system-red-team.hostile-text-fixtures.v1"
    assert "Archive-shaped content is never decoded or expanded." in decoded["nonclaims"]
