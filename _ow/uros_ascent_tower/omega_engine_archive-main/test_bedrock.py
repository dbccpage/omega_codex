"""Tests for Tier ⟂ — Bedrock and GenesisLedger."""
from __future__ import annotations

import pytest

from anomalon_kernel.domain.invariants.bedrock import Bedrock, GenesisLedger, sha3_hex


class TestBedrock:
    """Bedrock primitive tests."""

    def test_from_bytes_identity(self) -> None:
        b1 = Bedrock.from_bytes(b"hello")
        b2 = Bedrock.from_bytes(b"hello")
        assert b1 is b2, "Interning must return the same object"

    def test_from_str_encodes_utf8(self) -> None:
        b = Bedrock.from_str("hello")
        assert b.bytes == b"hello"

    def test_hash_deterministic(self) -> None:
        b1 = Bedrock.from_bytes(b"test")
        b2 = Bedrock.from_bytes(b"test")
        assert hash(b1) == hash(b2)

    def test_hash_differs_for_different_bytes(self) -> None:
        b1 = Bedrock.from_bytes(b"alpha")
        b2 = Bedrock.from_bytes(b"beta")
        assert hash(b1) != hash(b2)

    def test_equality(self) -> None:
        b1 = Bedrock.from_bytes(b"same")
        b2 = Bedrock.from_bytes(b"same")
        assert b1 == b2

    def test_inequality(self) -> None:
        b1 = Bedrock.from_bytes(b"one")
        b2 = Bedrock.from_bytes(b"two")
        assert b1 != b2

    def test_frozen(self) -> None:
        b = Bedrock.from_bytes(b"frozen")
        with pytest.raises(AttributeError):
            b._bytes = b"tampered"  # type: ignore[misc]

    def test_subclass_blocked(self) -> None:
        with pytest.raises(TypeError, match="sealed"):
            class EvilBedrock(Bedrock):
                pass
            _ = EvilBedrock  # satisfy unused-variable lint

    def test_hex_id_is_sha3(self) -> None:
        b = Bedrock.from_bytes(b"verify")
        assert b.hex_id == sha3_hex(b"verify")

    def test_repr(self) -> None:
        b = Bedrock.from_str("REPR_TEST")
        r = repr(b)
        assert "Bedrock" in r


class TestGenesisLedger:
    """GenesisLedger lifecycle tests."""

    def test_register_and_get(self, empty_ledger: GenesisLedger) -> None:
        b = Bedrock.from_str("VAL=42")
        empty_ledger.register("TEST", b)
        assert empty_ledger.get("TEST") is b

    def test_seal_prevents_register(self, empty_ledger: GenesisLedger) -> None:
        empty_ledger.seal()
        with pytest.raises(RuntimeError, match="sealed"):
            empty_ledger.register("X", Bedrock.from_str("X=1"))

    def test_duplicate_raises(self, empty_ledger: GenesisLedger) -> None:
        b = Bedrock.from_str("DUP=1")
        empty_ledger.register("DUP", b)
        with pytest.raises(ValueError, match="Duplicate"):
            empty_ledger.register("DUP", b)

    def test_max_constants(self, empty_ledger: GenesisLedger) -> None:
        for i in range(256):
            empty_ledger.register(
                f"C{i}", Bedrock.from_str(f"C{i}={i}")
            )
        with pytest.raises(OverflowError, match="MAX_CONSTANTS"):
            empty_ledger.register("OVER", Bedrock.from_str("OVER=1"))

    def test_hard_fork(self, empty_ledger: GenesisLedger) -> None:
        empty_ledger.register("OLD", Bedrock.from_str("OLD=1"))
        empty_ledger.seal()
        empty_ledger.hard_fork("epoch-2")
        assert not empty_ledger.is_sealed
        assert empty_ledger.size == 0
        assert empty_ledger.epoch == "epoch-2"
        # Can register again
        empty_ledger.register("NEW", Bedrock.from_str("NEW=2"))
        assert empty_ledger.size == 1

    def test_hash_of(self, empty_ledger: GenesisLedger) -> None:
        b = Bedrock.from_str("HASH=test")
        empty_ledger.register("HASH", b)
        assert empty_ledger.hash_of("HASH") == sha3_hex(b.bytes)

    def test_contains(self, empty_ledger: GenesisLedger) -> None:
        empty_ledger.register("PRESENT", Bedrock.from_str("PRESENT=1"))
        assert empty_ledger.contains("PRESENT")
        assert not empty_ledger.contains("ABSENT")

    def test_names(self, empty_ledger: GenesisLedger) -> None:
        empty_ledger.register("A", Bedrock.from_str("A=1"))
        empty_ledger.register("B", Bedrock.from_str("B=2"))
        assert empty_ledger.names() == frozenset({"A", "B"})

    def test_get_missing_raises(self, empty_ledger: GenesisLedger) -> None:
        with pytest.raises(KeyError):
            empty_ledger.get("NONEXISTENT")

    def test_bootstrap_genesis_is_sealed(self, ledger: GenesisLedger) -> None:
        assert ledger.is_sealed
        assert ledger.size == 13
