"""Occurrence witness for OWE-05.

The byte report stays blocked. A named occasion and both directed performances
resolve the reading only when the caller supplies them. AuthorityEffect: None.
This module does not read or write files.
"""

from __future__ import annotations

from collections.abc import Mapping


def received_mark():
    return "<>".encode("ascii")


def occurrence_from_bytes():
    """Two histories share the byte report and disagree on the acts."""
    report = tuple(received_mark())
    live = {
        "name": "live",
        "report": report,
        "acts": (("reader", "mark"), ("mark", "reader")),
    }
    replay = {"name": "replay", "report": report, "acts": ()}
    same_report = live["report"] == replay["report"]
    same_acts = live["acts"] == replay["acts"]
    separates = not (same_report and not same_acts)
    return {
        "task": "supply the occurrence on which two parties can each record the other's act",
        "comparison_class": "readers given only the two bytes, against readers also given both directed performances on a named occasion",
        "cost_measure": "additional supplied records beyond the byte report",
        "lower_bound": 0 if separates else 1,
        "live": live,
        "replay": replay,
        "same_report": same_report,
        "same_acts": same_acts,
        "byte_decoder_separates_acts": separates,
        "status": "blocked",
        "derived_from_bytes": False,
        "derived_from_parse": False,
        "derived_from_raw_glyphs": False,
    }


def free_orbit_verdicts():
    """Verdicts on {0,1} x {0,1}. This map is an extra term, not a reading of the mark."""
    pairs = ((0, 0), (0, 1), (1, 0), (1, 1))
    verdicts = tuple(left ^ right for left, right in pairs)
    return {
        "pairs": pairs,
        "verdicts": verdicts,
        "determined_by_mark": False,
        "mark": tuple(received_mark()),
    }


def _named(value):
    """Identifiers must be present and usable as record keys; zero is a valid key."""
    if value is None or (isinstance(value, (str, bytes)) and not value.strip()):
        return False
    try:
        hash(value)
    except TypeError:
        return False
    return True


def supplied_terms(occasion, performances):
    """Check reciprocal input rows and project the incoming row for each recipient."""
    items = tuple(performances)
    named_occasion = _named(occasion)
    additional = int(named_occasion) + len(items)
    task = "supply the occurrence on which two parties can each record the other's act"
    comparison = (
        "readers given only the two bytes, against readers also given "
        "both directed performances on a named occasion"
    )
    cost = "additional supplied records beyond the byte report"
    records = {}
    directed = []
    for item in items:
        if not isinstance(item, Mapping):
            continue
        actor, toward, act = (item.get(field) for field in ("actor", "toward", "act"))
        if not all(_named(v) for v in (actor, toward, act)) or actor == toward:
            continue
        if not named_occasion or item.get("occasion") != occasion:
            continue
        row = {"actor": actor, "toward": toward, "act": act, "occasion": occasion}
        records.setdefault(actor, [])
        records.setdefault(toward, []).append(row)
        directed.append((actor, toward, act))

    agree = False
    if len(items) == len(directed) == 2:
        left, right = directed
        agree = left[0] == right[1] and left[1] == right[0]
    pair = frozenset(directed) if agree else frozenset()
    return {
        "task": task,
        "comparison_class": comparison,
        "cost_measure": cost,
        "additional_records": additional,
        "occasion": occasion,
        "party_records": {party: tuple(rows) for party, rows in records.items()},
        "reciprocal_pair": pair,
        "records_agree": agree,
        "resolved": agree,
        "status": "resolved" if agree else "blocked",
        "derived_from_bytes": False,
        "derived_from_parse": False,
        "derived_from_raw_glyphs": False,
    }


def occurrence_reading(occasion, performances):
    """Byte-only collision and the supplied-terms reading from one entry."""
    byte_only = occurrence_from_bytes()
    supplied = supplied_terms(occasion, performances)
    return {
        "byte_only": byte_only,
        "supplied": supplied,
        "free_orbit": free_orbit_verdicts(),
        "derived_from_bytes": False,
        "derived_from_parse": False,
        "derived_from_raw_glyphs": False,
    }
