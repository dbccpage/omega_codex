from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
from pathlib import Path

import omega_engine_governance.contracts as contract_root
from omega_engine_governance.infrastructure.contract_enforcement.import_boundary.filesystem import (
    audit_contract_import_boundary,
)
from omega_engine_governance.infrastructure.contract_enforcement.import_boundary.scanner import (
    validate_lazy_export_targets,
)

REPO_ROOT = Path(__file__).resolve().parents[3]


def test_repository_has_no_executable_omega_contracts_imports() -> None:
    report = audit_contract_import_boundary(REPO_ROOT)

    assert report.forbidden_imports == ()
    assert report.scanned_files > 0


def test_deleted_omega_contracts_namespace_is_not_importable() -> None:
    assert importlib.util.find_spec("omega_contracts") is None
    assert not (REPO_ROOT / "omega_contracts").exists()
    assert not (REPO_ROOT / "omega_engine_py" / "omega_contracts").exists()


def test_contract_root_import_does_not_eager_import_omega_engine() -> None:
    code = (
        "import sys\n"
        f"sys.path.insert(0, {str(REPO_ROOT)!r})\n"
        "import omega_engine_governance.contracts\n"
        "assert not any(name == 'omega_engine' or "
        "name.startswith('omega_engine.') for name in sys.modules)\n"
    )

    completed = subprocess.run(
        [sys.executable, "-S", "-c", code],
        cwd=REPO_ROOT,
        check=False,
        capture_output=True,
        text=True,
    )

    assert completed.returncode == 0, completed.stderr


def test_contract_root_resolves_evidenced_surface_without_heavy_imports() -> None:
    code = f"""import sys
sys.path.insert(0, {str(REPO_ROOT)!r})
from omega_engine_governance.contracts import (
    AuthorityEffect, AuthorityTagged, AuthorityViolation, BoundContract,
    CochainComplexData, ComponentRole, ContractAuditError, ContractCategory,
    ContractDescriptor, ContractStatus, ContractTrait, FidelityPacket,
    LawBinding, NoAuthorityGuard,
    ObstructionDescentPacket, ProposalEnvelope, Refusal, SchemaHash,
    SchemaValidator, TypeBinding, assert_packet_type_separation,
    audit_contract, c2s2_uncontracted_refuse, contract_corpus,
    dual_home_gates, validate_python_contract_mirror,
)
assert len(SchemaHash(bytes(32)).hash_bytes) == 32
try:
    SchemaHash(b"short")
except ValueError:
    pass
else:
    raise AssertionError("short SchemaHash accepted")
descriptor = ContractDescriptor(
    id="example", category=ContractCategory.Math, role=ComponentRole.Validator,
    status=ContractStatus.Canonical,
    authority_effect=AuthorityEffect.EvidenceOnly,
    schema_hash=SchemaHash(bytes(32)),
)
class Good(BoundContract):
    DESCRIPTOR = descriptor
assert audit_contract(Good) is descriptor
class Bad(BoundContract):
    DESCRIPTOR = descriptor
    Input = int
try:
    audit_contract(Bad)
except ContractAuditError:
    pass
else:
    raise AssertionError("bad binding accepted")
class Artifact:
    def __init__(self, effect):
        self.effect = effect
    def authority_effect(self):
        return self.effect
    def artifact_id(self):
        return "artifact"
NoAuthorityGuard.validate(Artifact(AuthorityEffect.None_), "example")
try:
    NoAuthorityGuard.validate(Artifact(AuthorityEffect.StateTransition), "example")
except AuthorityViolation:
    pass
else:
    raise AssertionError("authority violation accepted")
proposal = ProposalEnvelope(
    proposal_id="p", family_id="f", carrier_manifest_sha256="0" * 64,
    payload_sha256="1" * 64, ephemeral_payload_ref="memory://p",
)
complex_data = CochainComplexData(c0_nodes=[], d0_edges=[], c1_values={{}})
obstruction = ObstructionDescentPacket(
    odp_id="o", complex_data=complex_data, observer_profile="independent",
)
fidelity = FidelityPacket(
    proposal_envelope=proposal, family_verifier_id="v",
    shape_check_passed=True, semantic_check_passed=True, fidelity_report="ok",
)
assert_packet_type_separation(proposal, fidelity, obstruction)
assert ContractTrait("truth", bool).validate(1)
assert SchemaValidator(("x",)).validate_schema({{"x": 1}}) is True
assert isinstance(SchemaValidator(("x",)).validate_schema({{}}), Refusal)
assert LawBinding.forbidden().is_forbidden()
assert TypeBinding.not_applicable().is_not_applicable()
assert isinstance(AuthorityTagged, type)
assert callable(validate_python_contract_mirror)
assert c2s2_uncontracted_refuse.__name__.endswith("c2s2_uncontracted_refuse")
assert contract_corpus.__name__.endswith("contract_corpus")
assert dual_home_gates.__name__.endswith("dual_home_gates")
for forbidden in ("omega_engine", "scipy", "fitz"):
    assert not any(
        name == forbidden or name.startswith(forbidden + ".")
        for name in sys.modules
    ), forbidden
"""

    completed = subprocess.run(
        [sys.executable, "-c", code],
        cwd=REPO_ROOT,
        check=False,
        capture_output=True,
        text=True,
    )

    assert completed.returncode == 0, completed.stderr


def test_contract_root_has_no_deleted_namespace_lazy_targets() -> None:
    findings = validate_lazy_export_targets(contract_root._LAZY_EXPORTS)

    assert findings == ()
    assert all(
        target.startswith("omega_engine_governance.contracts.")
        for target in contract_root._LAZY_EXPORTS.values()
    )


def test_boundary_cli_refuses_seeded_legacy_import(tmp_path: Path) -> None:
    source_root = tmp_path / "source"
    source_root.mkdir()
    (source_root / "legacy.py").write_text(
        "from omega_contracts.binding import BoundContract\n",
        encoding="utf-8",
        newline="\n",
    )

    environment = os.environ.copy()
    environment["PYTHONPATH"] = str(REPO_ROOT)
    completed = subprocess.run(
        [
            sys.executable,
            "-m",
            "omega_engine_governance.frontend.cli.import_boundary_cli",
            "--repo-root",
            ".",
        ],
        cwd=source_root,
        env=environment,
        check=False,
        capture_output=True,
        text=True,
    )
    payload = json.loads(completed.stdout)

    assert completed.returncode == 1
    assert completed.stderr == ""
    assert payload["status"] == "REFUSED"
    assert payload["authority_effect"] is None
    assert payload["creates_execution_authority"] is False
    assert payload["violations"][0]["code"] == "FORBIDDEN_FROM_IMPORT"
