"""The dashboard lists councils from the canon, and the legacy meeting routes are gone.

OEGOV003 (``council_decisions.py``) is the only meeting runtime. The retired routes
``POST /api/councils/meetings/start``, ``/{id}/step`` and ``/{id}/conclude`` had no
authenticator; a request to any of them must not reach a handler.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import pytest
from fastapi.testclient import TestClient

from omega_engine_governance.frontend.api import council_catalog
from omega_engine_governance.frontend.api.council_catalog import CouncilCatalogError


def test_catalog_lists_every_canon_council_with_ids() -> None:
    rows = council_catalog.list_councils()
    assert len(rows) >= 79
    assert all(isinstance(row["id"], str) and row["id"] for row in rows)
    assert any(row["id"] == "cc" for row in rows)


def test_a_missing_canon_file_is_refused_not_listed_as_empty(tmp_path: Path) -> None:
    with pytest.raises(CouncilCatalogError) as raised:
        council_catalog.list_councils(tmp_path / "absent.yaml")
    assert raised.value.code == "COUNCIL_CANON_UNREADABLE"


@pytest.mark.parametrize("text", ["", "councils: []\n", "councils: [1, 2]\n", "- not a mapping\n"])
def test_a_malformed_canon_file_is_refused(tmp_path: Path, text: str) -> None:
    canon = tmp_path / "councils.yaml"
    canon.write_text(text, encoding="utf-8")
    with pytest.raises(CouncilCatalogError) as raised:
        council_catalog.list_councils(canon)
    assert raised.value.code == "COUNCIL_CANON_INVALID"


def test_the_api_serves_the_catalog_and_answers_503_for_an_unreadable_canon(monkeypatch) -> None:
    from omega_engine_governance.frontend.api import main

    client = TestClient(main.app)
    listed = client.get("/api/councils")
    assert listed.status_code == 200 and len(listed.json()) >= 79

    def refuse() -> None:
        raise CouncilCatalogError("COUNCIL_CANON_UNREADABLE", "test")

    monkeypatch.setattr(main, "read_council_catalog", refuse)
    refused = client.get("/api/councils")
    assert refused.status_code == 503
    assert refused.json() == {"detail": {"code": "COUNCIL_CANON_UNREADABLE"}}


@pytest.mark.parametrize("suffix", ["/start", "/some-session/step", "/some-session/conclude"])
def test_the_legacy_meeting_routes_are_retired(suffix: str) -> None:
    from omega_engine_governance.frontend.api import main

    paths = {getattr(route, "path", "") for route in main.app.routes}
    assert "/api/councils/meetings" + suffix.replace("some-session", "{session_id}") not in paths
    assert not hasattr(main, "meeting_runner")
    response = TestClient(main.app).post("/api/councils/meetings" + suffix, json={})
    assert response.status_code in (404, 405), response.text
    assert "dialogue_log" not in response.text
