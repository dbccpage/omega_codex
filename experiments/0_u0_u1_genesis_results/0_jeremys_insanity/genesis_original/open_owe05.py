"""Occurrence witness for OWE-05.

The byte report stays blocked. A named occasion and both directed performances
resolve the reading only when the caller supplies them. AuthorityEffect: None.
This module does not read or write files.
"""

from __future__ import annotations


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


def _party_records(performances):
    """Each party records the act directed toward that party."""
    parties = set()
    for item in performances:
        parties.add(item["actor"])
        parties.add(item["toward"])
    records = {}
    for party in parties:
        records[party] = tuple(
            item
            for item in performances
            if item["toward"] == party and item["actor"] != party
        )
    return records


def supplied_terms(occasion, performances):
    """Resolve only from an explicit occasion and the performances handed in."""
    items = tuple(performances)
    occasion_records = 1 if occasion else 0
    additional = occasion_records + len(items)
    task = "supply the occurrence on which two parties can each record the other's act"
    comparison = (
        "readers given only the two bytes, against readers also given "
        "both directed performances on a named occasion"
    )
    cost = "additional supplied records beyond the byte report"
    records = _party_records(items)
    directions = {}
    shared_occasion = bool(occasion)
    for item in items:
        directions[(item["actor"], item["toward"])] = item["act"]
        if item.get("occasion") != occasion:
            shared_occasion = False
    mutual = False
    if len(items) == 2 and shared_occasion:
        left, right = items
        mutual = (
            left["actor"] != left["toward"]
            and (left["toward"], left["actor"]) in directions
            and left["act"] is not None
            and right["act"] is not None
            and len(directions) == 2
        )
    present = bool(records) and all(len(row) == 1 for row in records.values())
    agree = bool(mutual and present and shared_occasion)
    pair = (
        frozenset((item["actor"], item["toward"], item["act"]) for item in items)
        if agree
        else frozenset()
    )
    return {
        "task": task,
        "comparison_class": comparison,
        "cost_measure": cost,
        "additional_records": additional,
        "occasion": occasion,
        "party_records": records,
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
