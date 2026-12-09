# -*- coding: utf-8 -*-
"""Unit tests for CI/CD serialization domain port, registry, and Clean Architecture boundaries.

Clean Architecture Layer: Operations Tests (anomalon/omega_engine/operations/tests/cicd/)
AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import subprocess
import sys
from pathlib import Path
from unittest.mock import MagicMock

from anomalon.omega_engine.operations.domain.cicd.catalog import active_gate_specs
from anomalon.omega_engine.operations.domain.cicd.models import (
    CanonicalCandidateManifestV1,
    GateStatus,
    LocalCiInvocationV1,
    LocalCiVerificationInputsV1,
)
from anomalon.omega_engine.operations.domain.cicd.protocols import (
    LocalCiSerializerProtocol,
    get_local_ci_serializer,
)
from anomalon.omega_engine.operations.infrastructure.cicd.serialization import (
    LocalCiSerializer,
    canonical_gate_catalog_sha256,
    resolved_invocation_digest,
)
from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import (
    resolve_gate_invocation,
)
from anomalon.omega_engine.operations.use_cases.cicd.receipt_verifier import (
    verify_local_ci_receipt,
)

REPO_ROOT = Path(__file__).resolve().parents[5]


def test_rop_import_does_not_load_ci_domain() -> None:
    script = """
import sys
import anomalon.omega_engine.operations.domain.rop

assert "anomalon.omega_engine.operations.domain.cicd" not in sys.modules
from anomalon.omega_engine.operations.domain import GateSpec

assert GateSpec.__name__ == "GateSpec"
"""
    result = subprocess.run(
        [sys.executable, "-c", script],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert result.returncode == 0, result.stderr


def test_serializer_adapter_conforms_to_protocol() -> None:
    """LocalCiSerializer implements LocalCiSerializerProtocol without abstract holes."""
    adapter = LocalCiSerializer()
    assert isinstance(adapter, LocalCiSerializerProtocol)


def test_default_serializer_registered() -> None:
    """The default serializer is registered in domain protocols registry."""
    serializer = get_local_ci_serializer()
    assert serializer is not None
    assert isinstance(serializer, LocalCiSerializerProtocol)


def test_serializer_methods_produce_exact_digests() -> None:
    """LocalCiSerializer produces consistent SHA256 digests matching functional helpers."""
    adapter = LocalCiSerializer()

    # Catalog digest
    cat_digest = adapter.canonical_gate_catalog_sha256()
    assert len(cat_digest) == 64
    assert cat_digest == canonical_gate_catalog_sha256()

    # Resolved invocation digest
    inv_digest = adapter.resolved_invocation_digest(
        "test_gate", ("python", "test.py"), ()
    )
    assert len(inv_digest) == 64
    assert inv_digest == resolved_invocation_digest(
        "test_gate", ("python", "test.py"), ()
    )


def test_resolve_gate_invocation_accepts_injected_serializer() -> None:
    """resolve_gate_invocation routes digest computation through an injected serializer port."""
    from anomalon.omega_engine.operations.infrastructure.cicd.gate_catalog_loader import (
        ensure_gate_catalog,
    )

    ensure_gate_catalog()
    gates = active_gate_specs()
    manifest = CanonicalCandidateManifestV1(
        base_oid="0" * 40,
        head_oid="1" * 40,
        entries=(),
    )

    mock_serializer = MagicMock(spec=LocalCiSerializerProtocol)
    mock_serializer.resolved_invocation_digest.side_effect = resolved_invocation_digest

    resolved = resolve_gate_invocation(
        gates[0],
        manifest,
        serializer=mock_serializer,
    )
    assert len(resolved.resolved_invocation_sha256) == 64
    mock_serializer.resolved_invocation_digest.assert_called_once()


def test_build_and_verify_receipt_accepts_injected_serializer() -> None:
    """build_local_ci_receipt and verify_local_ci_receipt route through injected serializer port."""
    from anomalon.omega_engine.operations.domain.cicd import (
        TrustedEvaluatorAnchorV1,
    )
    from anomalon.omega_engine.operations.domain.cicd.protocols import GateEvaluatorProtocol
    from anomalon.omega_engine.operations.infrastructure.cicd.gate_catalog_loader import (
        ensure_gate_catalog,
    )
    from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import (
        build_gate_result,
        build_local_ci_receipt,
    )

    ensure_gate_catalog()
    anchor = TrustedEvaluatorAnchorV1(
        name="host_adapter",
        path="anomalon/omega_engine/operations/infrastructure/cicd/local_ci_host.py",
        blob_oid="3" * 40,
        content_sha256="4" * 64,
    )
    manifest = CanonicalCandidateManifestV1(
        base_oid="0" * 40,
        head_oid="1" * 40,
        entries=(),
    )
    inv = LocalCiInvocationV1(
        expected_head="0" * 40,
        observed_head_before="0" * 40,
        expected_main="1" * 40,
        observed_main_before="1" * 40,
        nonce="2" * 64,
        gate_catalog_sha256="b" * 64,
        candidate_manifest=manifest,
        evaluator_anchors=(anchor,),
    )
    gates = active_gate_specs()
    results = tuple(
        build_gate_result(
            g,
            manifest,
            status=GateStatus.PASS,
            exit_code=0,
            duration_ms=10,
            detail="ok",
        )
        for g in gates
    )
    mock_serializer = MagicMock(spec=LocalCiSerializerProtocol)
    mock_serializer.canonical_gate_results_sha256.return_value = "a" * 64
    mock_serializer.canonical_gate_catalog_sha256.return_value = "b" * 64
    mock_evaluator = MagicMock(spec=GateEvaluatorProtocol)
    mock_evaluator.evaluate.return_value = {
        "status": "PASS",
        "verdict": "PREFLIGHT_PASS",
        "advisory_findings": [],
        "quarantine_residuals": [],
    }

    receipt = build_local_ci_receipt(
        inv,
        observed_head_after="0" * 40,
        observed_main_after="1" * 40,
        results=results,
        serializer=mock_serializer,
        evaluator=mock_evaluator,
    )
    assert receipt.results_sha256 == "a" * 64
    mock_serializer.canonical_gate_results_sha256.assert_called_once()

    v_inputs = LocalCiVerificationInputsV1(
        observed_head_before="0" * 40,
        observed_head_after="0" * 40,
        observed_main_before="1" * 40,
        observed_main_after="1" * 40,
        candidate_manifest=manifest,
        evaluator_anchors=(anchor,),
        expected_results_sha256="a" * 64,
    )

    verified = verify_local_ci_receipt(
        receipt,
        expected_head="0" * 40,
        expected_main="1" * 40,
        nonce="2" * 64,
        verification_inputs=v_inputs,
        serializer=mock_serializer,
        evaluator=mock_evaluator,
    )
    assert verified == receipt
    mock_serializer.canonical_gate_catalog_sha256.assert_called_once()


def test_clean_architecture_no_infrastructure_imports() -> None:
    """Use cases gate_resolution.py and receipt_verifier.py must not import infrastructure."""
    target_files = [
        REPO_ROOT / "anomalon/omega_engine/operations" / "use_cases" / "cicd" / "gate_resolution.py",
        REPO_ROOT / "anomalon/omega_engine/operations" / "use_cases" / "cicd" / "receipt_verifier.py",
    ]

    for target in target_files:
        assert target.exists(), f"Target file does not exist: {target}"
        tree = ast.parse(target.read_text(encoding="utf-8"), filename=str(target))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert "infrastructure" not in alias.name, (
                        f"{target.name}:{node.lineno} imports concrete infrastructure module {alias.name!r}"
                    )
            elif isinstance(node, ast.ImportFrom):
                module = node.module or ""
                assert "infrastructure" not in module, (
                    f"{target.name}:{node.lineno} imports from concrete infrastructure module {module!r}"
                )
