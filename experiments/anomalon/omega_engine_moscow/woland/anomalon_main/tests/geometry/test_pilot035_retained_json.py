"""Retained run history has a separate limit from untrusted model replies."""

import json

import pytest

from omega_engine_pfp.domain.pfp_ingress import MAX_REPLY_BYTES, strict_json
from omega_engine_woland.infrastructure import pilot035_play


def test_large_retained_history_and_report_keep_default_reply_limit(tmp_path):
    value = {"captured_history": "x" * (MAX_REPLY_BYTES + 1)}
    raw = json.dumps(value)
    state = tmp_path / "state.json"
    state.write_text(raw, encoding="utf-8")

    with pytest.raises(ValueError, match="REPLY_TOO_LARGE"):
        strict_json(raw)
    assert pilot035_play._load(state) == value
    assert pilot035_play._load_text(raw) == value


@pytest.mark.parametrize("raw, reason", [
    ('{"a":1,"a":2}', "Duplicate JSON key"),
    ('{"a":NaN}', "Non-finite JSON constant"),
    ('{"a":1e999}', "NON_FINITE_JSON_NUMBER"),
    ('[' * 65 + '0' + ']' * 65, "JSON_DEPTH_EXCEEDED"),
])
def test_retained_history_preserves_strict_json_checks(raw, reason):
    with pytest.raises(ValueError, match=reason):
        pilot035_play._load_text(raw)


def test_explicit_json_size_limit_remains_enforced():
    with pytest.raises(ValueError, match="REPLY_TOO_LARGE"):
        strict_json('{"captured":"long"}', max_bytes=8)


def test_pilot_history_has_an_explicit_finite_size_limit(monkeypatch):
    monkeypatch.setattr(pilot035_play, "MAX_RETAINED_HISTORY_BYTES", 8)
    with pytest.raises(ValueError, match="REPLY_TOO_LARGE"):
        pilot035_play._load_text('{"captured":"long"}')
