"""Python and Rust project schemas the same way, checked on one shared fixture.

The Rust relay compares a typed turn's wire schema with its own port of
``provider_output_schema``; the fixture's expected outputs come from Python and the
Rust test reads the same file. AuthorityEffect: None.
"""

import json
from copy import deepcopy
from pathlib import Path

from jsonschema import Draft202012Validator

from omega_engine_woland.infrastructure.providers.anthropic_messages import provider_output_schema

FIXTURE = (Path(__file__).resolve().parents[3] / "omega_engine" / "crates_rs" / "omega_woland" / "src"
           / "providers" / "provider_output_schema_cases.json")


def test_python_projection_matches_the_shared_fixture():
    cases = json.loads(FIXTURE.read_text(encoding="utf-8"))["cases"]
    assert {case["name"] for case in cases} >= {"property_names_that_are_keywords",
                                                 "definition_names_that_are_keywords"}
    for case in cases:
        assert provider_output_schema(case["declared"]) == case["projected"], case["name"]


def test_projection_preserves_literal_objects_and_copies_them():
    literal = {"minimum": 7, "pattern": "literal", "format": {"nested": "data"},
               "$id": "a data field"}
    schema = {"const": literal, "enum": [literal], "default": literal, "examples": [literal]}
    projected = provider_output_schema(schema)
    assert projected == schema
    validator = Draft202012Validator(projected)
    assert validator.is_valid(literal)
    assert not validator.is_valid({})
    projected["const"]["minimum"] = 99
    assert schema["const"]["minimum"] == 7


def test_projection_preserves_schema_map_names():
    for keyword in ("patternProperties", "dependentSchemas", "dependencies"):
        schema = {keyword: {"minimum": {"type": "integer", "minimum": 1}}}
        original = deepcopy(schema)
        assert provider_output_schema(schema) == {keyword: {"minimum": {"type": "integer"}}}
        assert schema == original
