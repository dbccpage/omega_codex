import pytest

from aleph_finite_models import (
    MIN_EXPOSURE,
    MEMORY_A,
    MEMORY_B,
    Encoding,
    Mark,
    Refused,
    TableMode,
    WolandGlyph,
    WordGlyph,
    Admit,
    Withdraw,
    available,
    available_after_any_withdrawal,
    cells,
    collision,
    cosmos_checks,
    exposed,
    extension_count,
    finite_checks_pass,
    glyph_count,
    length_view,
    mark_difference,
    memory_report,
    partition_count,
    table_count,
)


def test_encoding_exposure_matches_finite_floor() -> None:
    exposures = {encoding: exposed(encoding) for encoding in Encoding}
    expected_lengths = {
        Encoding.FIELDLESS_CARRIER: 4,
        Encoding.EMPTY_CARRIER: 3,
        Encoding.NUMERAL_ONE: 2,
        Encoding.SINGLETON: 4,
        Encoding.TERMINAL: 3,
        Encoding.TOTALITY: 2,
        Encoding.SUBSTANCE: 2,
        Encoding.STATE: 2,
        Encoding.UNITY_OF_PARTS: 3,
        Encoding.ALEPH_MARK: 4,
        Encoding.TRIVIAL_RELATION: 3,
        Encoding.DIRECTED_ON_BOOL: 4,
    }

    assert len(exposures) == 12
    assert all(len(items) >= MIN_EXPOSURE for items in exposures.values())
    assert {encoding: len(items) for encoding, items in exposures.items()} == (
        expected_lengths
    )
    assert len(exposures[Encoding.NUMERAL_ONE]) == MIN_EXPOSURE
    assert len(exposures[Encoding.TOTALITY]) == MIN_EXPOSURE
    assert Refused.NUMBER in exposures[Encoding.NUMERAL_ONE]


def test_cosmos_witnesses_preserve_report_and_demand_distinctions() -> None:
    assert mark_difference(Mark.LO, Mark.LO) is False
    assert cosmos_checks() == (
        ("irreflexive mark difference", True),
        ("tolerance is not transitive", True),
        ("clean-parity memory collision", True),
        ("distinct memory originals", True),
        ("readmission vs permanent withdrawal", True),
        ("withdrawal shrinks inventory", True),
    )
    assert finite_checks_pass()
    assert memory_report(MEMORY_A) == memory_report(MEMORY_B)
    assert MEMORY_A.values != MEMORY_B.values
    assert collision(
        memory_report,
        lambda history: history.values,
        MEMORY_A,
        MEMORY_B,
    )


def test_woland_history_distinguishes_last_event_from_any_withdrawal() -> None:
    history = (Admit(()), Withdraw(()), Admit(()))

    assert available(history, ())
    assert not available_after_any_withdrawal(history, ())
    assert glyph_count(
        (Admit((WolandGlyph.A,)), Withdraw((WolandGlyph.A,)))
    ) == 0


def test_word_length_collision_keeps_the_demand_separate() -> None:
    left = (WordGlyph.A,)
    right = (WordGlyph.B,)

    assert length_view(left) == length_view(right)
    assert collision(length_view, lambda stage: WordGlyph.B in stage, left, right)


def test_table_counts_match_lean_small_replay_vectors() -> None:
    cases = (
        (TableMode.ALL, (1, 14, 594)),
        (TableMode.CLOSED, (1, 4, 20)),
        (TableMode.UNIT, (1, 6, 99)),
        (TableMode.BOTH, (1, 2, 3)),
        (TableMode.UPPER, (1, 1, 2)),
        (TableMode.BASE, (1, 2, 11)),
    )
    for mode, expected in cases:
        assert tuple(table_count(n, mode) for n in range(1, 4)) == expected


def test_partition_and_extension_counts_match_lean_small_replay_vectors() -> None:
    assert tuple(partition_count(n) for n in range(1, 7)) == (
        1,
        2,
        5,
        15,
        52,
        203,
    )
    assert tuple(extension_count(n, False) for n in range(1, 5)) == (
        1,
        2,
        16,
        768,
    )
    assert tuple(extension_count(n, True) for n in range(1, 5)) == (
        1,
        1,
        5,
        168,
    )


def test_cells_uses_lean_triangle_order() -> None:
    assert cells(2) == (
        (0, 0),
        (1, 1),
        (0, 1),
        (2, 2),
        (1, 2),
        (0, 2),
    )


def test_invalid_natural_and_mark_inputs_fail_explicitly() -> None:
    with pytest.raises(ValueError):
        cells(True)
    with pytest.raises(TypeError):
        extension_count(1, 1)
