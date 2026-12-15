"""Unit tests for anomalon_kernel.courage.bridge."""

from __future__ import annotations

import dataclasses

import pytest

from anomalon_kernel.courage.bridge import (
    MasterVerdict,
    evaluate_domain,
    is_rust_available,
)


# ---------------------------------------------------------------------------
# is_rust_available
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_is_rust_available_false(monkeypatch):
    """Without anomalon_core installed, is_rust_available must return False."""
    import anomalon_kernel.courage.bridge as bridge_mod

    def fake_rust():
        raise ImportError("no rust")

    monkeypatch.setattr(bridge_mod, "_rust", fake_rust)
    assert bridge_mod.is_rust_available() is False


# ---------------------------------------------------------------------------
# MasterVerdict
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_master_verdict_to_dict():
    """MasterVerdict.to_dict must return a dict mirroring all fields."""
    verdict = MasterVerdict(
        is_globally_valid=True,
        tear_magnitude=0.42,
        obstruction_type="none",
    )
    result = verdict.to_dict()
    assert result == {
        "is_globally_valid": True,
        "tear_magnitude": 0.42,
        "obstruction_type": "none",
    }


@pytest.mark.unit
def test_master_verdict_frozen():
    """Assigning to a field on a frozen MasterVerdict must raise
    FrozenInstanceError."""
    verdict = MasterVerdict(
        is_globally_valid=False,
        tear_magnitude=0.0,
        obstruction_type="test",
    )
    with pytest.raises(dataclasses.FrozenInstanceError):
        verdict.is_globally_valid = True  # type: ignore[misc]


# ---------------------------------------------------------------------------
# evaluate_domain — pure-Python edge cases (no Rust required)
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_evaluate_domain_empty():
    """An empty domain string must yield the invalid_domain verdict."""
    result = evaluate_domain("")
    assert result == MasterVerdict(
        is_globally_valid=False,
        tear_magnitude=1.0,
        obstruction_type="invalid_domain",
    )


@pytest.mark.unit
def test_evaluate_domain_whitespace():
    """A whitespace-only domain string must yield the invalid_domain verdict."""
    result = evaluate_domain("   \t\n  ")
    assert result == MasterVerdict(
        is_globally_valid=False,
        tear_magnitude=1.0,
        obstruction_type="invalid_domain",
    )


# ---------------------------------------------------------------------------
# Categorical re-exports
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_categorical_reexports():
    """All eight categorical types must be importable from the bridge module."""
    from anomalon_kernel.courage.bridge import (  # noqa: F401
        KERNEL_LAMBDA_REGISTRY,
        CategoricalClassifier,
        CategoricalDomain,
        CategoricalOp,
        CategoricalSignature,
        KernelRouter,
        OmegaGeometry,
        Tier,
    )

    # Verify they are not None and are the expected types
    assert isinstance(KERNEL_LAMBDA_REGISTRY, dict)
    assert isinstance(CategoricalDomain, type)
    assert isinstance(CategoricalOp, type)
    assert isinstance(Tier, type)
    assert callable(CategoricalClassifier)
    assert callable(KernelRouter)
    assert callable(OmegaGeometry)
    assert callable(CategoricalSignature)
