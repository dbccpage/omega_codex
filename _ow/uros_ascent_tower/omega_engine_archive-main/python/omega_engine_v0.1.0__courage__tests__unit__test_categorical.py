"""Unit tests for anomalon_kernel.courage.bridges.categorical."""

from __future__ import annotations

import pytest

from anomalon_kernel.courage.bridges.categorical import (
    CategoricalDomain,
    CategoricalOp,
    CategoricalSignature,
    CategoricalClassifier,
    KERNEL_LAMBDA_REGISTRY,
    KernelRouter,
    OmegaGeometry,
    Tier,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _make_geometry(**overrides) -> OmegaGeometry:
    """Build an OmegaGeometry with sensible defaults; override any field."""
    defaults = dict(
        morphism_type="endomorphism",
        prompt_class="analytical",
        entropy=0.5,
        coherence=0.9,
        decidability=0.85,
        cost=0.3,
        novelty=0.4,
        intent_clarity=0.95,
        hostility=0.0,
    )
    defaults.update(overrides)
    return OmegaGeometry(**defaults)


def _make_signature(**overrides) -> CategoricalSignature:
    """Build a CategoricalSignature with sensible defaults."""
    defaults = dict(
        required_ops=[CategoricalOp.SHEAF],
        domains=[CategoricalDomain.LOGIC_CATEGORICAL],
        keywords=["test"],
        confidence=0.8,
    )
    defaults.update(overrides)
    return CategoricalSignature(**defaults)


# ---------------------------------------------------------------------------
# CategoricalDomain
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_categorical_domain_values():
    """All five CategoricalDomain members must exist with the correct string
    values."""
    expected = {
        "LOGIC_CATEGORICAL": "logic_categorical",
        "PHYSICS_CLASSICAL": "physics_classical",
        "PHYSICS_QUANTUM": "physics_quantum",
        "INFORMATION_THEORY": "information_theory",
        "SOFTWARE_ENGINEERING": "software_engineering",
    }
    assert len(CategoricalDomain) == 5
    for name, value in expected.items():
        member = CategoricalDomain[name]
        assert member.value == value
        # str(Enum) behaviour for str-mixin enums
        assert isinstance(member, str)


# ---------------------------------------------------------------------------
# CategoricalOp
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_categorical_op_values():
    """All eight CategoricalOp members must exist with the correct string
    values."""
    expected = {
        "SHEAF": "sheaf",
        "KAN_EXTENSION": "kan_extension",
        "DECOHERENCE": "decoherence",
        "ADJUNCTION": "adjunction",
        "PRESHEAF": "presheaf",
        "LIMIT": "limit",
        "COLIMIT": "colimit",
        "YONEDA": "yoneda",
    }
    assert len(CategoricalOp) == 8
    for name, value in expected.items():
        member = CategoricalOp[name]
        assert member.value == value
        assert isinstance(member, str)


# ---------------------------------------------------------------------------
# Tier
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_tier_values():
    """Tier enum must map ZERO->0, ONE->1, TWO->2, THREE->3."""
    assert Tier.ZERO.value == 0
    assert Tier.ONE.value == 1
    assert Tier.TWO.value == 2
    assert Tier.THREE.value == 3
    assert len(Tier) == 4


# ---------------------------------------------------------------------------
# OmegaGeometry
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_omega_geometry_fields():
    """OmegaGeometry dataclass must expose all expected fields and
    is_well_posed must return True when decidability > 0.7 and
    intent_clarity > 0.8."""
    geom = _make_geometry()

    # All field names present
    for field_name in (
        "morphism_type", "prompt_class", "entropy", "coherence",
        "decidability", "cost", "novelty", "intent_clarity", "hostility",
    ):
        assert hasattr(geom, field_name), f"Missing field: {field_name}"

    # Well-posed with good defaults (decidability=0.85, intent_clarity=0.95)
    assert geom.is_well_posed() is True

    # Not well-posed when decidability is too low
    bad_decid = _make_geometry(decidability=0.5)
    assert bad_decid.is_well_posed() is False

    # Not well-posed when intent_clarity is too low
    bad_intent = _make_geometry(intent_clarity=0.6)
    assert bad_intent.is_well_posed() is False

    # Boundary: exactly at thresholds (not strictly greater)
    boundary = _make_geometry(decidability=0.7, intent_clarity=0.8)
    assert boundary.is_well_posed() is False


@pytest.mark.unit
def test_omega_geometry_to_dict():
    """to_dict must return a plain dict with all fields and correct values."""
    geom = _make_geometry(
        morphism_type="iso",
        prompt_class="debug",
        entropy=0.1,
        coherence=0.2,
        decidability=0.3,
        cost=0.4,
        novelty=0.5,
        intent_clarity=0.6,
        hostility=0.7,
    )
    d = geom.to_dict()
    assert isinstance(d, dict)
    assert d["morphism_type"] == "iso"
    assert d["prompt_class"] == "debug"
    assert d["entropy"] == pytest.approx(0.1)
    assert d["coherence"] == pytest.approx(0.2)
    assert d["decidability"] == pytest.approx(0.3)
    assert d["cost"] == pytest.approx(0.4)
    assert d["novelty"] == pytest.approx(0.5)
    assert d["intent_clarity"] == pytest.approx(0.6)
    assert d["hostility"] == pytest.approx(0.7)
    assert len(d) == 9


# ---------------------------------------------------------------------------
# CategoricalSignature
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_categorical_signature_defaults():
    """Default values: kernel_refs=[], min_tier=Tier.ZERO,
    is_cross_domain=False."""
    sig = CategoricalSignature(
        required_ops=[CategoricalOp.LIMIT],
        domains=[CategoricalDomain.PHYSICS_QUANTUM],
        keywords=["entanglement"],
        confidence=0.75,
    )
    assert sig.kernel_refs == []
    assert sig.min_tier == Tier.ZERO
    assert sig.is_cross_domain is False
    assert sig.confidence == pytest.approx(0.75)


@pytest.mark.unit
def test_categorical_signature_to_dict():
    """to_dict must convert required_ops enum members to their string
    values while preserving the rest of the fields."""
    sig = CategoricalSignature(
        required_ops=[CategoricalOp.YONEDA, CategoricalOp.KAN_EXTENSION],
        domains=[CategoricalDomain.LOGIC_CATEGORICAL],
        keywords=["functor", "natural"],
        confidence=0.9,
        kernel_refs=["K-7"],
        min_tier=Tier.TWO,
        is_cross_domain=True,
    )
    d = sig.to_dict()

    assert isinstance(d, dict)
    assert d["required_ops"] == ["yoneda", "kan_extension"]
    assert d["keywords"] == ["functor", "natural"]
    assert d["confidence"] == pytest.approx(0.9)
    assert d["kernel_refs"] == ["K-7"]
    assert d["is_cross_domain"] is True


# ---------------------------------------------------------------------------
# KERNEL_LAMBDA_REGISTRY
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_kernel_lambda_registry_entries():
    """Registry must contain exactly 4 ops: LIMIT, YONEDA, COLIMIT, SHEAF,
    each mapping to a dict with lambda_id and module keys."""
    expected_ops = {
        CategoricalOp.LIMIT,
        CategoricalOp.YONEDA,
        CategoricalOp.COLIMIT,
        CategoricalOp.SHEAF,
    }
    assert set(KERNEL_LAMBDA_REGISTRY.keys()) == expected_ops

    for op, entry in KERNEL_LAMBDA_REGISTRY.items():
        assert "lambda_id" in entry, f"Missing lambda_id for {op}"
        assert "module" in entry, f"Missing module for {op}"
        assert isinstance(entry["lambda_id"], str)
        assert isinstance(entry["module"], str)

    # Spot-check specific entries
    assert KERNEL_LAMBDA_REGISTRY[CategoricalOp.LIMIT]["lambda_id"] == "KERNEL-1"
    assert KERNEL_LAMBDA_REGISTRY[CategoricalOp.YONEDA]["lambda_id"] == "KERNEL-7"
    assert KERNEL_LAMBDA_REGISTRY[CategoricalOp.COLIMIT]["lambda_id"] == "KERNEL-15"
    assert KERNEL_LAMBDA_REGISTRY[CategoricalOp.SHEAF]["lambda_id"] == "M5"


# ---------------------------------------------------------------------------
# KernelRouter
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_kernel_router_get_anchor_hit():
    """A signature containing LIMIT (which is in the registry) must produce
    anchors with the KERNEL-1 lambda_id and its module."""
    sig = _make_signature(required_ops=[CategoricalOp.LIMIT])
    anchors = KernelRouter.get_kernel_anchors(sig)

    assert "modules" in anchors
    assert "lambda_ids" in anchors
    assert len(anchors["modules"]) == 1
    assert len(anchors["lambda_ids"]) == 1
    assert anchors["lambda_ids"][0] == "KERNEL-1"
    assert anchors["modules"][0] == "anomalon_kernel.machinery.lambdas.k1_invariant"


@pytest.mark.unit
def test_kernel_router_get_anchor_miss():
    """A signature containing only DECOHERENCE (not in the registry) must
    produce empty anchor lists."""
    sig = _make_signature(required_ops=[CategoricalOp.DECOHERENCE])
    anchors = KernelRouter.get_kernel_anchors(sig)

    assert anchors["modules"] == []
    assert anchors["lambda_ids"] == []


@pytest.mark.unit
def test_kernel_router_multiple_ops():
    """A signature with both LIMIT and SHEAF must return anchors for both,
    preserving insertion order."""
    sig = _make_signature(
        required_ops=[CategoricalOp.LIMIT, CategoricalOp.SHEAF],
    )
    anchors = KernelRouter.get_kernel_anchors(sig)

    assert len(anchors["modules"]) == 2
    assert len(anchors["lambda_ids"]) == 2
    assert anchors["lambda_ids"][0] == "KERNEL-1"
    assert anchors["lambda_ids"][1] == "M5"
    assert anchors["modules"][0] == "anomalon_kernel.machinery.lambdas.k1_invariant"
    assert anchors["modules"][1] == "anomalon_kernel.domain.rules.m5_coherence"


@pytest.mark.unit
def test_kernel_router_deduplicates_modules():
    """If the same op appears twice in required_ops, the router must not
    duplicate the module entry (guarded by the 'not in' check)."""
    sig = _make_signature(
        required_ops=[CategoricalOp.LIMIT, CategoricalOp.LIMIT],
    )
    anchors = KernelRouter.get_kernel_anchors(sig)

    assert len(anchors["modules"]) == 1
    assert len(anchors["lambda_ids"]) == 1


# ---------------------------------------------------------------------------
# CategoricalClassifier
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_categorical_classifier_fallback():
    """When the categorical_router import fails (expected in unit-test
    isolation), classify must return None rather than raising."""
    result = CategoricalClassifier.classify("What is a monad?")
    # The import of categorical_router will fail in test isolation,
    # so the except branch returns None.
    assert result is None
