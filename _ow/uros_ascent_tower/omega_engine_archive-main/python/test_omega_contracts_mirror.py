import omega_contracts
from omega_contracts.contract_corpus import (
    CONTRACT_CORPUS_ROOT,
    corpus_hash,
    corpus_paths,
    load_manifest,
    validate_contract_corpus,
)
from omega_contracts.certificate_promotion import evaluate_certificate_promotion


def test_contracts_mirror_manifest_covers_rust_crate_files():
    manifest = load_manifest()
    assert manifest
    assert len(manifest) >= 700
    sources = {entry["source"] for entry in manifest}
    assert "src/lib.rs" in sources
    assert (
        "src/contract_canonical_definitions/contracts/rust/lib.contract.yaml" in sources
    )
    assert "tests/v1_corpus_gate.rs" in sources


def test_contracts_corpus_is_available_and_hashable():
    paths = corpus_paths()
    assert CONTRACT_CORPUS_ROOT.exists()
    assert len(paths) >= 600
    digest = corpus_hash()
    assert len(digest) == 64
    assert int(digest, 16) >= 0


def test_contracts_corpus_file_contract_gate_runs_evidence_only():
    report = validate_contract_corpus()
    summary = report.summary_dict()
    assert summary["total_documents"] >= 600
    assert summary["checked_yaml"] >= 600
    assert summary["errors"] == 0


def test_certificate_promotion_never_grants_authority_locally():
    for effect in (None, "none", "evidence_only", "state_transition"):
        decision = evaluate_certificate_promotion(effect)
        assert decision.authority_granted is False


def test_root_package_imports_core_surface():
    assert hasattr(omega_contracts, "ContractTrait")
    assert hasattr(omega_contracts, "validate_python_contract_mirror")
    assert hasattr(omega_contracts, "NoAuthorityGuard")
