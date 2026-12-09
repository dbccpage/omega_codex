"""The chained receipt ledger.

`EPIC-OE-OEWAS-005` states the **Immutable Ledger Law**: past receipts are
append-only and cryptographically chained. `SqliteUnitOfWork` already provided
WAL, `synchronous=FULL`, idempotency, and a transactional outbox -- its
`events_v3` table is append-only *by convention*, with nothing chaining the rows
and nothing preventing an `UPDATE`.

These tests exercise the half that was missing, and one of them exists to record
what the chain **cannot** do.
"""

from __future__ import annotations

import sqlite3

import pytest

from anomalon.omega_engine.operads.infrastructure.storage import (
    receipt_ledger as receipt_ledger_module,
)
from anomalon.omega_engine.operads.infrastructure.storage.receipt_ledger import (
    GENESIS_DIGEST,
    ChainCompletion,
    ChainStatus,
    LedgerError,
    ReceiptLedger,
    canonical_payload,
    entry_digest,
)


@pytest.fixture()
def ledger():
    with ReceiptLedger() as instance:
        yield instance


def _fill(ledger, count: int) -> None:
    for index in range(count):
        ledger.append({"gate": f"gate-{index}", "passed": True})


def _unlock(ledger) -> None:
    """Drop the append-only triggers.

    The realistic threat model is someone with database access, not someone
    calling this class. Tamper detection is worthless if the only way to test it
    is through the API that refuses to tamper.
    """
    ledger._conn.execute("DROP TRIGGER IF EXISTS receipt_ledger_v1_no_update")
    ledger._conn.execute("DROP TRIGGER IF EXISTS receipt_ledger_v1_no_delete")


# --------------------------------------------------------------------------
# The chain holds
# --------------------------------------------------------------------------


def test_a_filled_ledger_verifies_intact(ledger) -> None:
    _fill(ledger, 5)
    verdict = ledger.verify()
    assert verdict.status is ChainStatus.INTACT
    assert verdict.checked == verdict.total == 5


def test_an_empty_ledger_is_empty_not_intact(ledger) -> None:
    """`INTACT` over zero entries would be a claim true because nothing was
    examined -- the vacuous pass this estate has met in nine consecutive sprints.
    """
    verdict = ledger.verify()
    assert verdict.status is ChainStatus.EMPTY
    assert not verdict.is_intact
    assert verdict.total == 0


def test_the_first_entry_chains_from_genesis(ledger) -> None:
    entry = ledger.append({"first": True})
    assert entry.sequence == 1
    assert entry.prev_digest == GENESIS_DIGEST


def test_each_entry_links_to_its_predecessor(ledger) -> None:
    first = ledger.append({"a": 1})
    second = ledger.append({"b": 2})
    assert second.prev_digest == first.entry_digest
    assert second.sequence == first.sequence + 1


def test_the_tip_advances_with_every_append(ledger) -> None:
    assert ledger.tip() == GENESIS_DIGEST
    seen = {ledger.tip()}
    for index in range(4):
        entry = ledger.append({"n": index})
        assert ledger.tip() == entry.entry_digest
        assert entry.entry_digest not in seen
        seen.add(entry.entry_digest)


# --------------------------------------------------------------------------
# Tampering is detected
# --------------------------------------------------------------------------


def test_an_altered_payload_is_detected(ledger) -> None:
    _fill(ledger, 4)
    _unlock(ledger)
    with ledger._conn:
        ledger._conn.execute(
            "UPDATE receipt_ledger_v1 SET payload = ? WHERE sequence = 2",
            (canonical_payload({"gate": "forged", "passed": True}),),
        )
    verdict = ledger.verify()
    assert verdict.status is ChainStatus.TAMPERED
    assert "altered at entry 2" in verdict.detail
    # The pair localises the failure: one entry verified before it broke.
    assert verdict.checked == 1
    assert verdict.total == 4


def test_a_broken_link_is_detected(ledger) -> None:
    _fill(ledger, 3)
    _unlock(ledger)
    with ledger._conn:
        ledger._conn.execute(
            "UPDATE receipt_ledger_v1 SET prev_digest = ? WHERE sequence = 3",
            ("f" * 64,),
        )
    verdict = ledger.verify()
    assert verdict.status is ChainStatus.TAMPERED
    assert "broken link at entry 3" in verdict.detail


def test_a_sequence_gap_is_detected(ledger) -> None:
    _fill(ledger, 3)
    _unlock(ledger)
    with ledger._conn:
        ledger._conn.execute("DELETE FROM receipt_ledger_v1 WHERE sequence = 2")
    verdict = ledger.verify()
    assert verdict.status is ChainStatus.TAMPERED
    assert "sequence gap" in verdict.detail


def test_reordering_two_entries_is_detected(ledger) -> None:
    """Swapping two entries is caught -- by the **link** check, not the digest.

    The first draft of this test claimed the sequence-in-digest was what caught
    reordering. Mutating the digest to drop the sequence left this test passing,
    which disproved the claim: after a swap, entry 1 carries a `prev_digest` that
    is not `GENESIS`, and the link check refuses it before any digest is
    recomputed.

    The sequence still belongs in the digest -- `test_the_digest_binds_sequence_prev_and_payload`
    is what fails without it -- but it is defence in depth here, not the
    load-bearing check. Recorded because the mutation corrected the reasoning.
    """
    ledger.append({"first": 1})
    ledger.append({"second": 2})
    _unlock(ledger)
    rows = list(ledger._conn.execute("SELECT * FROM receipt_ledger_v1 ORDER BY sequence"))
    with ledger._conn:
        ledger._conn.execute("DELETE FROM receipt_ledger_v1")
        ledger._conn.execute(
            "INSERT INTO receipt_ledger_v1 VALUES (?,?,?,?)",
            (1, rows[1]["payload"], rows[1]["prev_digest"], rows[1]["entry_digest"]),
        )
        ledger._conn.execute(
            "INSERT INTO receipt_ledger_v1 VALUES (?,?,?,?)",
            (2, rows[0]["payload"], rows[0]["prev_digest"], rows[0]["entry_digest"]),
        )
    assert ledger.verify().status is ChainStatus.TAMPERED


# --------------------------------------------------------------------------
# What the chain cannot do
# --------------------------------------------------------------------------


def test_a_removed_tail_is_NOT_detected(ledger) -> None:
    """The honest limit, recorded as a test rather than a caveat.

    A hash chain shows the entries you hold are mutually consistent. Delete the
    last entries and what remains is a consistent chain. This is a property
    of hash chains, not a gap in this one -- and a reader who assumed otherwise
    would trust `INTACT` to mean more than it does.

    `tip()` exists so a caller can pin the head somewhere the ledger does not
    control. That is the only way to detect this.
    """
    _fill(ledger, 5)
    anchored_tip = ledger.tip()

    _unlock(ledger)
    with ledger._conn:
        ledger._conn.execute("DELETE FROM receipt_ledger_v1 WHERE sequence > 3")

    verdict = ledger.verify()
    assert verdict.status is ChainStatus.INTACT, (
        "a truncated chain still verifies -- that is the point of this test"
    )
    assert verdict.total == 3

    # An external anchor is what catches it.
    assert ledger.tip() != anchored_tip


def test_completeness_uses_the_tip_pinned_outside_the_ledger(ledger) -> None:
    """Mutation: make `verify` report `TAMPERED` for a deleted tail and the
    prefix assertion below fails. Mutation: treat a fresh `tip()` as the pin
    and the old pin no longer refuses completeness.
    """
    _fill(ledger, 5)
    pinned_outside = ledger.tip()
    assert ledger.complete_against(pinned_outside).is_complete is True

    _unlock(ledger)
    with ledger._conn:
        ledger._conn.execute("DELETE FROM receipt_ledger_v1 WHERE sequence > 3")

    assert ledger.verify().status is ChainStatus.INTACT
    against_old_pin = ledger.complete_against(pinned_outside)
    assert against_old_pin.is_complete is False
    assert against_old_pin.observed_tip != pinned_outside
    assert ledger.complete_against(ledger.tip()).is_complete is True


def test_complete_against_rejects_an_invalid_pin(ledger) -> None:
    _fill(ledger, 1)
    with pytest.raises(LedgerError, match="BAD_TIP"):
        ledger.complete_against(1)  # type: ignore[arg-type]
    with pytest.raises(LedgerError, match="BAD_TIP"):
        ledger.complete_against("")


def test_complete_against_empty_ledger_is_incomplete(ledger) -> None:
    completion = ledger.complete_against(GENESIS_DIGEST)
    assert completion.verdict.status is ChainStatus.EMPTY
    assert completion.is_complete is False
    assert completion.observed_tip == GENESIS_DIGEST


def test_complete_against_tampered_ledger_is_incomplete(ledger) -> None:
    _fill(ledger, 4)
    pinned_tip = ledger.tip()
    _unlock(ledger)
    with ledger._conn:
        ledger._conn.execute(
            "UPDATE receipt_ledger_v1 SET payload = ? WHERE sequence = 2",
            (canonical_payload({"gate": "forged", "passed": True}),),
        )
    completion = ledger.complete_against(pinned_tip)
    assert completion.verdict.status is ChainStatus.TAMPERED
    assert completion.is_complete is False


def test_chain_completion_value_object_contract(ledger) -> None:
    _fill(ledger, 2)
    current_tip = ledger.tip()
    c1 = ledger.complete_against(current_tip)
    c2 = ledger.complete_against(current_tip)
    c3 = ledger.complete_against(GENESIS_DIGEST)

    assert isinstance(c1, ChainCompletion)
    assert c1 == c2
    assert c1 != c3
    assert c1 != "not_a_chain_completion"
    assert hash(c1) == hash(c2)
    assert len({c1, c2, c3}) == 2


def test_this_path_has_no_capability_sandbox() -> None:
    assert not hasattr(receipt_ledger_module, "CapabilitySandbox")
    assert not hasattr(receipt_ledger_module, "SqliteWalStorageEngine")


def test_the_intact_detail_states_the_limit(ledger) -> None:
    _fill(ledger, 2)
    detail = ledger.verify().detail
    assert "internal consistency only" in detail
    assert "external anchor" in detail


# --------------------------------------------------------------------------
# Append-only, enforced by the database
# --------------------------------------------------------------------------


def test_update_is_refused_by_the_database(ledger) -> None:
    """Not by this class.

    A rule enforced only in the Python wrapper is enforced only for callers who
    come through the wrapper. Anything else holding the connection would bypass
    it.
    """
    _fill(ledger, 1)
    with pytest.raises(sqlite3.IntegrityError, match="append-only"):
        ledger._conn.execute("UPDATE receipt_ledger_v1 SET payload = 'x'")


def test_delete_is_refused_by_the_database(ledger) -> None:
    _fill(ledger, 1)
    with pytest.raises(sqlite3.IntegrityError, match="append-only"):
        ledger._conn.execute("DELETE FROM receipt_ledger_v1")


def test_a_duplicate_digest_is_refused(ledger) -> None:
    _fill(ledger, 1)
    _unlock(ledger)
    row = ledger._conn.execute("SELECT * FROM receipt_ledger_v1").fetchone()
    with pytest.raises(sqlite3.IntegrityError):
        with ledger._conn:
            ledger._conn.execute(
                "INSERT INTO receipt_ledger_v1 VALUES (?,?,?,?)",
                (99, row["payload"], row["prev_digest"], row["entry_digest"]),
            )


# --------------------------------------------------------------------------
# Content addressing
# --------------------------------------------------------------------------


def test_key_order_does_not_change_the_digest() -> None:
    """The digest is a property of the content, not of the serialisation."""
    assert canonical_payload({"b": 2, "a": 1}) == canonical_payload({"a": 1, "b": 2})


def test_the_digest_binds_sequence_prev_and_payload() -> None:
    base = entry_digest(1, GENESIS_DIGEST, '{"a":1}')
    assert entry_digest(2, GENESIS_DIGEST, '{"a":1}') != base
    assert entry_digest(1, "f" * 64, '{"a":1}') != base
    assert entry_digest(1, GENESIS_DIGEST, '{"a":2}') != base
    # And it is stable.
    assert entry_digest(1, GENESIS_DIGEST, '{"a":1}') == base


def test_equal_payloads_at_different_positions_differ(ledger) -> None:
    first = ledger.append({"same": True})
    second = ledger.append({"same": True})
    assert first.payload == second.payload
    assert first.entry_digest != second.entry_digest


# --------------------------------------------------------------------------
# Database integrity is a different question
# --------------------------------------------------------------------------


def test_integrity_check_is_reported_separately_from_the_chain(ledger) -> None:
    """A corrupt page and an edited payload are different failures.

    `PRAGMA integrity_check` answers whether the file is structurally sound;
    `verify` answers whether the chain is consistent. Collapsing them would let
    one pass stand in for the other.
    """
    _fill(ledger, 2)
    assert ledger.integrity_check() == "ok"

    _unlock(ledger)
    with ledger._conn:
        ledger._conn.execute("UPDATE receipt_ledger_v1 SET payload='{}' WHERE sequence=1")

    # The file is still sound; the chain is not.
    assert ledger.integrity_check() == "ok"
    assert ledger.verify().status is ChainStatus.TAMPERED


def test_a_persisted_ledger_survives_reopening(tmp_path) -> None:
    path = str(tmp_path / "ledger.db")
    with ReceiptLedger(path) as first:
        _fill(first, 3)
        expected_tip = first.tip()

    with ReceiptLedger(path) as second:
        assert len(second) == 3
        assert second.tip() == expected_tip
        assert second.verify().status is ChainStatus.INTACT


def test_appending_to_a_reopened_ledger_continues_the_chain(tmp_path) -> None:
    path = str(tmp_path / "ledger.db")
    with ReceiptLedger(path) as first:
        _fill(first, 2)
        tip = first.tip()

    with ReceiptLedger(path) as second:
        entry = second.append({"after": "reopen"})
        assert entry.sequence == 3
        assert entry.prev_digest == tip
        assert second.verify().status is ChainStatus.INTACT


def test_the_error_type_is_exported_for_callers() -> None:
    assert issubclass(LedgerError, RuntimeError)
