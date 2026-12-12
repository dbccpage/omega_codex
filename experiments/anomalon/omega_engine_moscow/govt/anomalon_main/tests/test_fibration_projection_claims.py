"""The council fibration document makes checkable claims. Nothing checked them.

`councils_fibration_projection.md` declares a fibration from the council estate
onto 12 primary orchestrators and states a fiber size for each. It is referenced
by no code anywhere in the tree, so no row had ever been compared against the
members it enumerates. Two rows contradicted themselves: `glossa-council`
declared 7 and listed 8, `oikonomia-council` declared 17 and listed 18, and the
projected total was 90 against 92 members actually named.

The interesting part is that the document is mostly right. All 12 orchestrators
resolve to real agent manifests; the 317 dossiers are exactly 317. The defects
are local, and a row that declares 7 beside a list of 8 names reads perfectly
well in isolation -- which is why review by reading never caught it and why
counting does.

These tests hold the arithmetic. They do not settle what the document's Section
1 means by "79 total council nodes": that figure decomposes to 76 in its own
sentence and matches neither. No registry exists to count council nodes
independently, so asserting any of the three would be a guess dressed as a
measurement. It is recorded in the document and left for a human.
"""

from __future__ import annotations

import pytest

from omega_engine_governance.anomalon_councils import fibration_projection_reader as fib
from omega_engine_governance.anomalon_councils.fibration_projection_reader import (
    FibrationReadError,
    agent_manifest_names,
    dossier_count,
    read_bundles,
)


@pytest.fixture(scope="module")
def bundles():
    return read_bundles()


# --------------------------------------------------------------------------
# The table is the shape the document says it is
# --------------------------------------------------------------------------


def test_there_are_twelve_orchestrator_bundles(bundles):
    """The document's title and its base space both say 12."""
    assert len(bundles) == 12


def test_every_orchestrator_is_named_once(bundles):
    names = [b.orchestrator for b in bundles]
    assert len(names) == len(set(names))


def test_no_bundle_is_empty(bundles):
    """A fiber with no members is not a fiber; it is a missing row."""
    for bundle in bundles:
        assert bundle.members, f"{bundle.orchestrator} enumerates no members"
        assert bundle.declared_fiber > 0


# --------------------------------------------------------------------------
# The arithmetic the document got wrong
# --------------------------------------------------------------------------


def test_every_declared_fiber_size_matches_its_own_row(bundles):
    """The defect this suite exists for.

    A row states a fiber size and then lists its members. The two must agree.
    `glossa-council` said 7 beside 8 names; `oikonomia-council` said 17 beside
    18. Each row was internally inconsistent, and nothing compared the halves.
    """
    disagreeing = [
        f"{b.orchestrator}: declares {b.declared_fiber}, lists {b.listed_fiber}"
        for b in bundles
        if not b.agrees
    ]
    assert not disagreeing, "rows contradicting themselves:\n  " + "\n  ".join(
        disagreeing
    )


def test_the_two_previously_wrong_rows_carry_their_corrected_sizes(bundles):
    """Named explicitly, so a regression says which row rather than only that one did.

    The generic test above would also catch this, but it reports a count. These
    two rows are the ones that were wrong, and naming them means a future
    failure points straight at the history.
    """
    by_name = {b.orchestrator: b for b in bundles}
    assert by_name["glossa-council"].declared_fiber == 8
    assert by_name["oikonomia-council"].declared_fiber == 18


def test_the_declared_total_equals_the_enumerated_total(bundles):
    """The document states a projected total; it must be the sum of what it lists."""
    declared = sum(b.declared_fiber for b in bundles)
    listed = sum(b.listed_fiber for b in bundles)
    assert declared == listed == 92


def test_the_document_states_the_corrected_total():
    """The prose total and the table must not drift apart again."""
    text = fib.PROJECTION_DOC.read_text(encoding="utf-8")
    assert "= 92$ nodes" in text


def test_the_document_no_longer_claims_the_stale_total():
    """Forbids the stale *claim*, not the digits.

    The document keeps a note recording that it previously read `... + 7 + 17 =
    90`. That note is provenance and must survive; banning the numerals would
    delete the estate's record of its own error.
    """
    text = fib.PROJECTION_DOC.read_text(encoding="utf-8")
    assert "+ 7 + 17 = 90$ nodes" not in text


# --------------------------------------------------------------------------
# The claims the document got right, held so they stay right
# --------------------------------------------------------------------------


def test_the_dossier_count_is_what_the_document_claims():
    """317, and the document says 317."""
    assert dossier_count() == 317
    text = fib.PROJECTION_DOC.read_text(encoding="utf-8")
    assert "317" in text


def test_the_dossier_directory_is_where_the_document_says():
    """`ana_000_forms_council_members`, named in the immutability rule."""
    assert fib.DOSSIER_DIR.is_dir()
    assert fib.DOSSIER_DIR.name == "ana_000_forms_council_members"


# --------------------------------------------------------------------------
# Refusals
# --------------------------------------------------------------------------


def test_a_missing_document_refuses(tmp_path):
    with pytest.raises(FibrationReadError, match="DOC_MISSING"):
        read_bundles(tmp_path / "absent.md")


def test_a_document_with_no_rows_refuses(tmp_path):
    """An empty parse must not read as a healthy zero-disagreement estate."""
    empty = tmp_path / "projection.md"
    empty.write_text("# No table here\n", encoding="utf-8", newline="\n")
    with pytest.raises(FibrationReadError, match="NO_ROWS"):
        read_bundles(empty)


def test_a_row_with_an_unparseable_fiber_refuses(tmp_path):
    doc = tmp_path / "projection.md"
    doc.write_text(
        "| **`x-council`** | `L3` | b | `Code` | many | `A`, `B` |\n",
        encoding="utf-8", newline="\n",
    )
    with pytest.raises(FibrationReadError, match="FIBER_UNPARSEABLE"):
        read_bundles(doc)


def test_a_missing_agents_directory_refuses(tmp_path):
    with pytest.raises(FibrationReadError, match="AGENTS_DIR_MISSING"):
        agent_manifest_names(tmp_path / "absent")


def test_a_missing_dossier_directory_refuses(tmp_path):
    with pytest.raises(FibrationReadError, match="DOSSIER_DIR_MISSING"):
        dossier_count(tmp_path / "absent")


def test_a_well_formed_row_parses_to_its_parts(tmp_path):
    """The reader can succeed, so a refusal means something."""
    doc = tmp_path / "projection.md"
    doc.write_text(
        "| **`x-council`** | `L3` (1) | b | `Code` | 2 | `A`, `B` |\n",
        encoding="utf-8", newline="\n",
    )
    parsed = read_bundles(doc)
    assert len(parsed) == 1
    assert parsed[0].orchestrator == "x-council"
    assert parsed[0].declared_fiber == 2
    assert parsed[0].members == ("A", "B")
    assert parsed[0].agrees


def test_a_self_contradicting_row_is_reported_not_silently_accepted(tmp_path):
    """The reader reports disagreement rather than preferring either half."""
    doc = tmp_path / "projection.md"
    doc.write_text(
        "| **`x-council`** | `L3` (1) | b | `Code` | 5 | `A`, `B` |\n",
        encoding="utf-8", newline="\n",
    )
    parsed = read_bundles(doc)
    assert parsed[0].declared_fiber == 5
    assert parsed[0].listed_fiber == 2
    assert not parsed[0].agrees


def test_the_document_is_lf_without_bom():
    raw = fib.PROJECTION_DOC.read_bytes()
    assert b"\r\n" not in raw
    assert not raw.startswith(b"\xef\xbb\xbf")
