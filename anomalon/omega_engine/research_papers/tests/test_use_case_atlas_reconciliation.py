"""Unit tests for AtlasReconciliationUseCase.

AuthorityEffect: None.
"""

import pytest

from anomalon.omega_engine.research_papers.use_cases.atlas_reconciliation import (
    AtlasAssetReport,
    AtlasReconciliationUseCase,
    AtlasStatusReport,
    PrimitiveDifference,
)


def test_atlas_reconciliation_status() -> None:
    uc = AtlasReconciliationUseCase()
    status = uc.status()

    assert isinstance(status, AtlasStatusReport)
    assert status.authority_effect == "None"
    assert status.total_floors >= 4
    assert status.total_shelves >= 9
    assert status.total_books >= 12
    assert status.chapters_on_disk >= 1
    assert "consolidated" in status.lifecycle_counts


def test_atlas_reconcile_asset_projection_obstruction() -> None:
    uc = AtlasReconciliationUseCase()
    report = uc.reconcile_asset("000_projection_obstruction")

    assert isinstance(report, AtlasAssetReport)
    assert report.authority_effect == "None"
    assert report.book_id in ("000_projection_obstruction", "F000.S000.B000")
    assert report.chapter_path is not None
    assert report.monograph_path is not None
    assert report.has_claim_ledger is True
    assert report.has_lean4 is True
    assert report.has_companion_notebooks is True


def test_atlas_reconcile_asset_by_eadc() -> None:
    uc = AtlasReconciliationUseCase()
    # EA:000.000.000 is book 000
    report = uc.reconcile_asset("EA:000.000.000")

    assert isinstance(report, AtlasAssetReport)
    assert report.authority_effect == "None"
    assert report.eadc == "EA:000.000.000"
    assert report.chapter_path is not None
    assert report.monograph_path is not None


def test_atlas_reconciliation_next() -> None:
    uc = AtlasReconciliationUseCase()
    nxt = uc.next()

    # Next candidate should exist among scaffold or uncertified books
    assert nxt is not None
    assert isinstance(nxt, AtlasAssetReport)
    assert nxt.authority_effect == "None"


def test_atlas_reconciliation_stale() -> None:
    uc = AtlasReconciliationUseCase()
    stale_list = uc.stale()

    assert isinstance(stale_list, list)
    for it in stale_list:
        assert isinstance(it, AtlasAssetReport)
        assert it.authority_effect == "None"


def test_primitive_difference_authority_effect() -> None:
    diff = PrimitiveDifference(
        code="TEST_CODE",
        eadc="EA:000.000.000",
        target="target",
        message="test finding",
        severity="WARNING",
    )
    assert diff.authority_effect == "None"

    with pytest.raises(ValueError, match="AuthorityEffect must be 'None'"):
        PrimitiveDifference(
            code="TEST_CODE",
            eadc="EA:000.000.000",
            target="target",
            message="test finding",
            severity="WARNING",
            authority_effect="Mutated",
        )


def test_atlas_reconcile_with_check_lake() -> None:
    uc = AtlasReconciliationUseCase()
    # EA:000.000.000 has lean4 directory
    report = uc.reconcile_asset("EA:000.000.000", check_lake=True)

    assert isinstance(report, AtlasAssetReport)
    assert report.authority_effect == "None"
    assert report.has_lean4 is True
    assert report.lake_totality is not None
    assert "four_list" in report.lake_totality
    assert "axiom_audit" in report.lake_totality
