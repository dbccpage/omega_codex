"""Lev Landau tests for FamilyRegistry (Rust registry.rs twin).

Defects caught:

- silent overwrite of (q1, g2) on collision
- miss returns None
- hits do not bump without record
- recurrence counts only shapes with hits >= 2
- mutation: force different q1 under same shape → collision flag, prior preserved
"""

from __future__ import annotations

import pytest

from omega_residual_families import (
    FamilyCollision,
    FamilyRegistry,
    Gamma2ClassId,
    Q1ClassId,
    RegistryWrite,
    ShapeSignature,
    reconcile_verified,
    registry_hit_recurrence,
)


def _sig(byte: int = 42) -> ShapeSignature:
    return ShapeSignature.from_bytes(bytes([byte] * 32))


def test_lookup_is_single_valued_no_silent_overwrite():
    reg = FamilyRegistry()
    sig = _sig(42)
    q1 = Q1ClassId.from_u64(1)
    g2 = Gamma2ClassId.from_u64(2)

    assert reg.record(sig, q1, g2) == RegistryWrite.inserted()
    assert reg.record(sig, q1, g2) == RegistryWrite.hit(collision=False)

    rec = reg.lookup(sig)
    assert rec is not None
    assert rec.hits == 2
    assert rec.q1_class_id == q1

    q1_other = Q1ClassId.from_u64(99)
    write = reg.record(sig, q1_other, g2)
    assert write == RegistryWrite.hit(collision=True)
    after = reg.lookup(sig)
    assert after is not None
    assert after.q1_class_id == q1  # prior preserved
    assert after.gamma2_class_id == g2
    assert after.hits == 3


def test_lookup_miss_returns_none():
    reg = FamilyRegistry()
    assert reg.lookup(_sig(0)) is None
    assert reg.is_empty()


def test_consult_was_hit():
    reg = FamilyRegistry()
    sig = _sig(7)
    assert not reg.consult(sig).was_hit()
    reg.record(sig, Q1ClassId.from_u64(1), Gamma2ClassId.from_u64(2))
    c = reg.consult(sig)
    assert c.was_hit()
    assert c.signature() == sig
    assert c.prior() is not None


def test_registry_hit_recurrence():
    reg = FamilyRegistry()
    assert registry_hit_recurrence(reg) == 0
    a, b = _sig(1), _sig(2)
    reg.record(a, Q1ClassId.from_u64(1), Gamma2ClassId.from_u64(1))
    reg.record(b, Q1ClassId.from_u64(2), Gamma2ClassId.from_u64(2))
    assert registry_hit_recurrence(reg) == 0
    reg.record(a, Q1ClassId.from_u64(1), Gamma2ClassId.from_u64(1))
    assert registry_hit_recurrence(reg) == 1


def test_reconcile_collision_raises_and_preserves_prior():
    reg = FamilyRegistry()
    sig = _sig(9)
    q1 = Q1ClassId.from_u64(1)
    g2 = Gamma2ClassId.from_u64(2)
    reg.record(sig, q1, g2)
    consultation = reg.consult(sig)
    with pytest.raises(FamilyCollision) as ei:
        reconcile_verified(reg, consultation, Q1ClassId.from_u64(99), g2)
    err = ei.value
    assert err.prior_q1_class_id == q1
    assert err.observed_q1_class_id.as_u64() == 99
    assert reg.lookup(sig).q1_class_id == q1


def test_mutation_kill_collision_flag_required():
    """If collision flag is always false, this fails."""
    reg = FamilyRegistry()
    sig = _sig(3)
    reg.record(sig, Q1ClassId.from_u64(1), Gamma2ClassId.from_u64(1))
    w = reg.record(sig, Q1ClassId.from_u64(2), Gamma2ClassId.from_u64(1))
    assert w.collision is True
