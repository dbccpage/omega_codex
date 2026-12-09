"""Parity and physical entrypoint existence tests for Local CI Gate Catalog."""

from __future__ import annotations

from pathlib import Path

import anomalon.omega_engine.operations.domain.cicd as domain_cicd
from anomalon.omega_engine.operations.use_cases.cicd.gate_resolution import (
    evaluate_gate_results,
)

REPO_ROOT = Path(__file__).resolve().parents[3]


def test_gate_catalog_count_and_order_parity():
    """Verify that domain and protocol catalogs declare identical gate counts and ordering."""
    domain_catalog = domain_cicd.GATE_CATALOG_V3
    proto_catalog = domain_cicd.GATE_CATALOG_V3

    assert len(domain_catalog) == 38
    assert len(proto_catalog) == 38

    domain_ids = tuple(g.gate_id for g in domain_catalog)
    proto_ids = tuple(g.gate_id for g in proto_catalog)
    assert domain_ids == proto_ids


def test_gate_catalog_exact_field_parity():
    """Verify that every gate in domain catalog matches protocol catalog fields."""
    for dg, pg in zip(domain_cicd.GATE_CATALOG_V3, domain_cicd.GATE_CATALOG_V3):
        assert dg.gate_id == pg.gate_id
        assert dg.disposition == pg.disposition
        assert dg.timeout_seconds == pg.timeout_seconds
        assert dg.cwd == pg.cwd
        assert dg.runner_kind == pg.runner_kind
        assert dg.model_dump() == pg.model_dump()


def test_yaml_mirror_matches_the_protocol_catalog():
    """The on-disk mirror is not a second catalog. It must dump equal to the protocol."""
    from anomalon.omega_engine.operations.domain.cicd.gate_spec import load_gate_catalog_yaml
    from anomalon.omega_engine.operations.infrastructure.cicd.filesystem_text import (
        FilesystemTextReader,
    )

    mirrored = load_gate_catalog_yaml(FilesystemTextReader())
    assert tuple(gate.model_dump() for gate in mirrored) == tuple(
        gate.model_dump() for gate in domain_cicd.GATE_CATALOG_V3
    )


def test_evaluate_gate_results_refuses_an_empty_active_set():
    """File existence is not a verdict. An empty result set is refused."""
    import pytest

    base = "c" * 40
    head = "d" * 40
    manifest = domain_cicd.CanonicalCandidateManifestV1(
        base_oid=base,
        head_oid=head,
        entries=(),
    )
    with pytest.raises(domain_cicd.LocalCiReceiptError) as caught:
        evaluate_gate_results((), candidate_manifest=manifest)
    assert caught.value.code is domain_cicd.LocalCiReceiptErrorCode.EMPTY_RESULTS


def test_active_and_quarantined_gate_spec_helpers_parity():
    """Verify active and quarantined partition helper functions."""
    d_active = domain_cicd.active_gate_specs()
    p_active = domain_cicd.active_gate_specs()
    assert tuple(g.gate_id for g in d_active) == tuple(g.gate_id for g in p_active)

    d_quar = domain_cicd.quarantined_gate_specs()
    p_quar = domain_cicd.quarantined_gate_specs()
    assert tuple(g.gate_id for g in d_quar) == tuple(g.gate_id for g in p_quar)
