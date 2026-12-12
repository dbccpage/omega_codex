"""Cache entries must bind the actual screened rule and its fresh receipt."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine_pfp.workflows.families import caller_feedback as feedback
from omega_engine_prompt_civilization.use_cases.immunity import resolve_civilization_immune_store


@pytest.fixture
def case(tmp_path: Path, monkeypatch):
    store = resolve_civilization_immune_store(None, tmp_path, read_only=False)
    row = {
        "antibody_id": "fixture_antibody",
        "failure_class": "fixture_failure",
        "target_pattern": "UNIQUE_FORBIDDEN_TOKEN_X",
        "negative_fixture": "UNIQUE_FORBIDDEN_TOKEN_X",
        "positive_fixture": "healthy fixture",
        "pharmacy_status": "admitted",
    }
    fresh = feedback.screen_antibody_with_thymus(row)
    assert fresh.is_admitted
    row["thymus_receipt_sha256"] = fresh.receipt_sha256
    catalog = store.catalog.load_catalog()
    catalog["antibodies"][row["antibody_id"]] = row

    def save():
        store.catalog.catalog_file.write_text(json.dumps(catalog), encoding="utf-8")

    save()
    calls = []
    real_screen = feedback.screen_antibody_with_thymus

    def count_screen(antibody, self_panel=None):
        calls.append(antibody["antibody_id"])
        return real_screen(antibody, self_panel=self_panel)

    monkeypatch.setattr(feedback, "screen_antibody_with_thymus", count_screen)
    return store, row, save, calls, feedback.CallerLineageContextV1(prompt_id="fixture_prompt")


def test_mismatched_digest_rescreens_and_counts_each_time(case):
    store, row, save, calls, lineage = case
    row["thymus_receipt_sha256"] = "sha256:" + "0" * 64
    save()
    assert len(store.antibodies_for_scope(lineage)[0]) == 1
    assert store._verified_thymus_cache == {}
    assert store.thymus_receipt_mismatches == 1
    assert len(store.antibodies_for_scope(lineage)[0]) == 1
    assert store._verified_thymus_cache == {}
    assert store.thymus_receipt_mismatches == 2
    assert calls == ["fixture_antibody", "fixture_antibody"]


def test_matching_digest_caches_once(case):
    store, row, save, calls, lineage = case
    assert len(store.antibodies_for_scope(lineage)[0]) == 1
    assert len(store.antibodies_for_scope(lineage)[0]) == 1
    assert list(store._verified_thymus_cache.values()) == [row["thymus_receipt_sha256"]]
    assert store.thymus_receipt_mismatches == 0
    assert calls == ["fixture_antibody"]


def test_changed_rule_does_not_reuse_cached_receipt(case):
    store, row, save, calls, lineage = case
    assert len(store.antibodies_for_scope(lineage)[0]) == 1
    row["target_pattern"] = "safe_impl"
    save()
    assert store.antibodies_for_scope(lineage)[0] == ()
    assert calls == ["fixture_antibody", "fixture_antibody"]


@pytest.mark.parametrize("field,value", [
    ("antibody_id", "other_antibody"),
    ("failure_class", "other_failure"),
    ("target_pattern", "OTHER_FORBIDDEN_TOKEN"),
    ("negative_fixture", "other negative fixture"),
    ("positive_fixture", "other positive fixture"),
])
def test_each_changed_screen_input_forces_a_rescreen(case, field, value):
    store, row, save, calls, lineage = case
    assert len(store.antibodies_for_scope(lineage)[0]) == 1
    row[field] = value
    save()
    store.antibodies_for_scope(lineage)
    assert len(calls) == 2


def test_changed_default_panel_forces_a_rescreen(case, monkeypatch):
    store, row, save, calls, lineage = case
    assert len(store.antibodies_for_scope(lineage)[0]) == 1
    panel = feedback.default_clean_self_panel()
    monkeypatch.setattr(feedback, "default_clean_self_panel", lambda: panel + ("another clean example",))
    store.antibodies_for_scope(lineage)
    assert len(calls) == 2
