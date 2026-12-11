"""Canonical ownership, nominal identity, and real foundation refusals."""

import hashlib
import json
import subprocess
import sys
from dataclasses import FrozenInstanceError
from pathlib import Path

import pytest
from pydantic import TypeAdapter, ValidationError

from omega_engine_governance import contracts
from omega_engine_governance.contracts import binding, kinds, schema
from omega_engine_governance.contracts.evidence import (
    EvidenceCeiling,
    EvidenceLevel,
    allowed_evidence,
    evidence_rank,
)


def test_shared_types_have_one_canonical_identity():
    for name in ("AuthorityEffect", "ComponentRole", "ContractCategory", "ContractStatus", "SchemaHash"):
        assert getattr(kinds, name) is getattr(contracts, name)
        assert getattr(binding, name) is getattr(contracts, name)
    descriptor = schema.ContractDescriptor(
        id="urn:omega:test:foundation:v1.0.0", name="Foundation fixture",
        category=contracts.ContractCategory.State, role=contracts.ComponentRole.BaseType,
        status=contracts.ContractStatus.Canonical, authority_effect=contracts.AuthorityEffect.None_,
    )
    assert descriptor.role is contracts.ComponentRole.BaseType
    descriptor.validate()
    descriptor.id = ""
    with pytest.raises(ValueError, match="contract id must not be empty"):
        descriptor.validate()
    assert schema.ContractDescriptor is not contracts.ContractDescriptor
    assert schema.ContractDescriptor is not binding.ContractDescriptor


def test_root_schema_hash_remains_frozen_and_validates_when_nested():
    digest = contracts.SchemaHash(b"x" * 32)
    with pytest.raises(ValueError, match="exactly 32 bytes"):
        contracts.SchemaHash(b"short")
    with pytest.raises(FrozenInstanceError):
        digest.hash_bytes = b"y" * 32
    witness = kinds.BaseValidationWitness(
        validation_id="fixture", schema_hash={"hash_bytes": b"x" * 32}, validator_version="1",
    )
    assert type(witness.schema_hash) is contracts.SchemaHash
    assert witness.schema_hash == digest
    with pytest.raises(ValidationError, match="exactly 32 bytes"):
        kinds.BaseValidationWitness("fixture", {"hash_bytes": b"short"}, "1")


def test_evidence_subclass_preserves_explicit_levels_and_unknown_refusal():
    explicit = EvidenceCeiling(EvidenceLevel(7, "explicit fixture level"))
    assert evidence_rank(explicit) == 7
    assert not allowed_evidence(explicit, EvidenceCeiling.EMPIRICAL_ORACLE_REQUIRED)
    parsed = TypeAdapter(EvidenceCeiling).validate_python("LocalReplay")
    assert type(parsed) is EvidenceCeiling and evidence_rank(parsed) == 2
    with pytest.raises(ValueError, match="UNKNOWN_EVIDENCE_TOKEN_REFUSED"):
        evidence_rank(EvidenceCeiling("producer says trusted"))


def test_schema_and_method_local_validation_do_not_import_the_legacy_engine():
    root = Path(__file__).resolve().parents[3]
    script = '''
import importlib.abc
import json
import sys
class DenyLegacy(importlib.abc.MetaPathFinder):
    def find_spec(self, fullname, path=None, target=None):
        if fullname == "omega_engine" or fullname.startswith("omega_engine."):
            raise AssertionError("RETIRED_DEPENDENCY_ATTEMPT: " + fullname)
sys.meta_path.insert(0, DenyLegacy())
from omega_engine_governance.contracts import schema, AuthorityEffect, ComponentRole, ContractCategory, ContractStatus
block = schema.ConstitutionalBlock(
    emits=schema.ArtifactFamily.StructureArtifact, authority_layer=schema.AuthorityLayer.Structure,
    law_refs=["fixture-law"], replay_certificates=["schema_hash"],
)
block.validate()
block.authority_layer = schema.AuthorityLayer.Action
try:
    block.validate()
except ValueError as error:
    assert "must use Structure" in str(error)
else:
    raise AssertionError("missing constitutional refusal")
descriptor = schema.ContractDescriptor(
    id="fixture", name="fixture", category=ContractCategory.State,
    role=ComponentRole.BaseType, status=ContractStatus.Canonical, authority_effect=AuthorityEffect.None_,
)
descriptor.validate()
descriptor.name = ""
try:
    descriptor.validate()
except ValueError as error:
    assert "contract name must not be empty" in str(error)
else:
    raise AssertionError("missing descriptor refusal")
assert not any(name == "omega_engine" or name.startswith("omega_engine.") for name in sys.modules)
print(json.dumps({"positive": 2, "named_refusals": 2, "legacy_imports": 0}))
'''
    result = subprocess.run([sys.executable, "-c", script], cwd=root, capture_output=True, timeout=30)
    assert result.returncode == 0, result.stderr.decode(errors="replace")
    assert json.loads(result.stdout) == {"positive": 2, "named_refusals": 2, "legacy_imports": 0}


def test_retired_modules_and_forwarding_exports_are_absent():
    import omega_engine.crates.contract_core as legacy_core
    import omega_engine.crates.type as legacy_types

    root = Path(__file__).resolve().parents[3]
    for name in ("schema", "kinds", "sealed", "validate"):
        assert not (root / "omega_engine/crates/contract_core" / f"{name}.py").exists()
    assert not (root / "omega_engine/crates/type/evidence.py").exists()
    for name in ("AuthorityEffect", "Capability", "ContractDescriptor", "SchemaHash"):
        assert not hasattr(legacy_core, name)
    for name in ("EvidenceCeiling", "EvidenceLevel", "EvidenceScope", "assert_no_ceiling_raise"):
        assert not hasattr(legacy_types, name)
    assert legacy_types.EngineInput and legacy_types.TypeRegistry


def test_migration_record_binds_all_five_retired_sources_to_recoverable_git_objects():
    root = Path(__file__).resolve().parents[3]
    record = json.loads((root / "omega_engine_operations/receipts/historical_evidence_20261011/omega_campaign/foundation_migration_20260904.json").read_text())
    assert record["AuthorityEffect"] == "None"
    expected = {
        f"omega_engine/crates/contract_core/{name}.py"
        for name in ("schema", "kinds", "sealed", "validate")
    } | {"omega_engine/crates/type/evidence.py"}
    moves = record["moves"]
    assert len(moves) == len(expected)
    assert {item["source_path"] for item in moves} == expected
    destinations = [item["destination_path"] for item in moves]
    assert len(set(destinations)) == len(expected)
    for move in moves:
        source_spec = record["source_commit"] + ":" + move["source_path"]
        oid = subprocess.check_output(["git", "rev-parse", source_spec], cwd=root).decode().strip()
        raw = subprocess.check_output(["git", "cat-file", "blob", oid], cwd=root)
        assert oid == move["source_blob"]
        assert hashlib.sha256(raw).hexdigest() == move["source_sha256"]
        assert len(raw) == move["source_bytes"]
        assert not (root / move["source_path"]).exists()
        assert (root / move["destination_path"]).is_file()
    for caller in record["migrated_direct_callers"]:
        assert (root / caller).is_file()
    assert len(set(record["migrated_direct_callers"])) == 19
