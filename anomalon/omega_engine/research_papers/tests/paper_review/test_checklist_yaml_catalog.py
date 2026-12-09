"""Unit tests for the companion republication_checklist.yaml specification and typed catalog."""

from __future__ import annotations

import re
from pathlib import Path

import pytest
import yaml

from anomalon.omega_engine.research_papers.domain.models.republication_checklist import (
    CheckMethod,
    ChecklistChannel,
    ChecklistConfiguration,
    RepublicationCheckItem,
    RepublicationChecklistCatalog,
    get_checklist_catalog,
)
from anomalon.omega_engine.research_papers.use_cases.paper_review import checklist

REPO_ROOT = Path(__file__).resolve().parents[5]
YAML_PATH = (
    REPO_ROOT
    / "anomalon/omega_engine/research_papers"
    / "use_cases"
    / "paper_review"
    / "republication_checklist.yaml"
)


def test_companion_yaml_exists_and_parses() -> None:
    """Verify republication_checklist.yaml exists and parses cleanly."""
    assert YAML_PATH.is_file(), f"Missing companion YAML at {YAML_PATH}"
    data = yaml.safe_load(YAML_PATH.read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    assert data.get("schema_version") == "omega.paper-republication-checklist.v1"
    assert data.get("authority_effect") == "None"


def test_companion_yaml_channel_totality() -> None:
    """Verify all 9 canonical channels (A through I) are declared with metadata."""
    data = yaml.safe_load(YAML_PATH.read_text(encoding="utf-8"))
    channels = data.get("channels", {})
    assert set(channels.keys()) == set("ABCDEFGHI")
    for code, info in channels.items():
        assert isinstance(info, dict)
        assert bool(info.get("name")), f"Channel {code} missing name"
        assert bool(info.get("description")), f"Channel {code} missing description"


def test_companion_yaml_checks_totality_and_integrity() -> None:
    """Verify exactly 52 checklist items with valid schema, IDs, and methods."""
    data = yaml.safe_load(YAML_PATH.read_text(encoding="utf-8"))
    checks = data.get("checks", [])
    assert len(checks) == 52, f"Expected 52 checks, found {len(checks)}"

    seen_ids = set()
    valid_methods = {"static", "review", "execution", "authorization"}
    id_pattern = re.compile(r"^[A-I]\d{2}$")

    for item in checks:
        cid = item.get("id")
        assert cid and id_pattern.match(cid), f"Malformed check ID: {cid}"
        assert cid not in seen_ids, f"Duplicate check ID: {cid}"
        seen_ids.add(cid)

        channel = item.get("channel")
        assert channel == cid[0], f"Item {cid} channel mismatch: {channel} vs {cid[0]}"

        method = item.get("method")
        assert method in valid_methods, f"Item {cid} invalid method: {method}"

        requirement = item.get("requirement")
        assert bool(requirement) and isinstance(requirement, str), f"Item {cid} missing requirement"


def test_checklist_py_bindings_match_companion_yaml() -> None:
    """Verify checklist.py CATALOG and configuration derive cleanly from companion YAML."""
    assert len(checklist.CATALOG) == 52
    assert checklist.CATALOG_VERSION == "omega.paper-republication-checklist.v1"
    assert len(checklist.CACHES) >= 10
    assert checklist.MAX_FILE_BYTES == 64 * 1024 * 1024
    assert checklist.MAX_PAYLOAD_BYTES == 256 * 1024 * 1024
    assert checklist.MAX_PATH_LENGTH == 250
    assert "README.md" in checklist.REQUIRED_FILES

    # Verify first and last catalog entries match
    assert checklist.CATALOG[0][0] == "A01"
    assert checklist.CATALOG[-1][0] == "I04"


def test_typed_catalog_loader_and_methods() -> None:
    """Verify RepublicationChecklistCatalog loading, validation, and query methods."""
    catalog = RepublicationChecklistCatalog.load_from_yaml(YAML_PATH)
    assert catalog.authority_effect == "None"
    assert len(catalog.items) == 52
    assert len(catalog.channels) == 9

    # Validation pass
    catalog.validate()

    # Query by ID
    a01 = catalog.get_item("A01")
    assert a01 is not None
    assert a01.id == "A01"
    assert a01.method == "static"
    assert a01.is_static is True
    assert a01.is_review is False

    # Query by channel
    channel_g = catalog.get_channel_items("G")
    assert len(channel_g) == 6
    assert [item.id for item in channel_g] == ["G01", "G02", "G03", "G04", "G05", "G06"]

    # Tuple conversion parity
    as_tuple = catalog.to_catalog_tuple()
    assert as_tuple == checklist.CATALOG


def test_typed_catalog_validation_rejects_mutations() -> None:
    """Verify fail-closed validation on malformed catalogs."""
    catalog = RepublicationChecklistCatalog.load_from_yaml(YAML_PATH)

    # Invalid item count
    with pytest.raises(ValueError, match="exactly 52 items"):
        bad_catalog = RepublicationChecklistCatalog(
            schema_version="test",
            catalog_origin="test",
            source="test",
            authority_effect="None",
            channels=catalog.channels,
            configuration=catalog.configuration,
            items=catalog.items[:-1],
        )
        bad_catalog.validate()

    # Non-None AuthorityEffect
    with pytest.raises(ValueError, match="AuthorityEffect must be 'None'"):
        RepublicationChecklistCatalog(
            schema_version="test",
            catalog_origin="test",
            source="test",
            authority_effect="Binding",
            channels=catalog.channels,
            configuration=catalog.configuration,
            items=catalog.items,
        )
