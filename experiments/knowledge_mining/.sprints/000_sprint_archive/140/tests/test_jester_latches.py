"""Tests for Jester latches — Tier 0 enforcement."""
from __future__ import annotations

from anomalon_kernel.domain.invariants.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.domain.invariants.latches.jester_latches import (
    allowed_tags,
    prune_schema_ok,
    report_min_fields,
    run_jester_suite,
)


class TestPruneSchemaOk:
    def test_valid_schema(self) -> None:
        obj = {"report": {"summary": "ok"}, "tags": ["branch"]}
        assert prune_schema_ok(obj).passed

    def test_missing_report(self) -> None:
        assert not prune_schema_ok({"tags": ["branch"]}).passed

    def test_missing_tags(self) -> None:
        assert not prune_schema_ok({"report": {}}).passed

    def test_report_not_dict(self) -> None:
        assert not prune_schema_ok({"report": "str", "tags": []}).passed

    def test_tags_not_list(self) -> None:
        assert not prune_schema_ok({"report": {}, "tags": "str"}).passed

    def test_not_a_dict(self) -> None:
        assert not prune_schema_ok("not a dict").passed  # type: ignore[arg-type]

    def test_empty_report_is_ok(self) -> None:
        """Schema only checks types, not content (content depth is separate)."""
        assert prune_schema_ok({"report": {}, "tags": []}).passed


class TestAllowedTags:
    def test_all_allowed(self) -> None:
        obj = {"tags": ["branch", "attack"]}
        assert allowed_tags(obj, ["branch", "attack", "stabilizer"]).passed

    def test_unknown_tag(self) -> None:
        obj = {"tags": ["evil_tag"]}
        assert not allowed_tags(obj, ["branch", "attack"]).passed

    def test_empty_tags_passes(self) -> None:
        """Vacuously true: no tags to violate."""
        obj = {"tags": []}
        assert allowed_tags(obj, ["branch"]).passed


class TestReportMinFields:
    def test_enough_fields(self) -> None:
        obj = {"report": {"summary": "ok"}}
        assert report_min_fields(obj, 1).passed

    def test_too_few_fields(self) -> None:
        obj = {"report": {}}
        assert not report_min_fields(obj, 1).passed

    def test_no_report(self) -> None:
        assert not report_min_fields({}, 1).passed


class TestJesterSuiteIntegration:
    def test_all_pass(self) -> None:
        g = bootstrap_genesis()
        obj = {"report": {"summary": "ok"}, "tags": ["branch", "attack"]}
        proofs = run_jester_suite(obj, g)
        assert all(v == "pass" for v in proofs.values())
        assert "JESTER_SCHEMA" in proofs
        assert "ALLOWED_TAGS" in proofs
        assert "JESTER_REPORT_MIN_FIELDS" in proofs

    def test_bad_tags_fails(self) -> None:
        g = bootstrap_genesis()
        obj = {"report": {"summary": "ok"}, "tags": ["evil"]}
        proofs = run_jester_suite(obj, g)
        assert proofs["ALLOWED_TAGS"] == "fail"
        assert proofs["JESTER_SCHEMA"] == "pass"

    def test_empty_report_fails_min_fields(self) -> None:
        g = bootstrap_genesis()
        obj = {"report": {}, "tags": ["branch"]}
        proofs = run_jester_suite(obj, g)
        assert proofs["JESTER_REPORT_MIN_FIELDS"] == "fail"
