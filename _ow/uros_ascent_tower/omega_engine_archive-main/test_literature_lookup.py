"""Tests for omega.literature_receipt.v1 (no live network)."""

from __future__ import annotations

import json

import pytest

from omega_runtimes.literature_lookup import (
    AUTHORITY_EFFECT,
    SCHEMA_VERSION,
    LiteratureLookupError,
    LiteratureQuery,
    lookup_literature,
)


def _transport_map(mapping: dict[str, tuple[int, str]]):
    def transport(url: str, headers):  # noqa: ANN001
        for prefix, payload in mapping.items():
            if prefix in url:
                return payload
        return 404, "not found"

    return transport


def test_impossible_doi_not_invented() -> None:
    transport = _transport_map(
        {
            "openalex.org": (
                200,
                json.dumps({"meta": {"count": 0}, "results": []}),
            ),
            "crossref.org": (
                200,
                json.dumps({"message": {"total-results": 0, "items": []}}),
            ),
            "arxiv.org": (
                200,
                '<?xml version="1.0"?><feed xmlns="http://www.w3.org/2005/Atom">'
                '<opensearch:totalResults xmlns:opensearch="http://a9.com/-/spec/opensearch/1.1/">0'
                "</opensearch:totalResults></feed>",
            ),
        }
    )
    receipt = lookup_literature(
        LiteratureQuery(
            raw="",
            doi="10.0000/does-not-exist-xyz",
            sources=("openalex", "crossref", "arxiv"),
            max_hits=5,
        ),
        transport=transport,
        accessed_at="2026-07-23T00:00:00Z",
    )
    assert receipt["schema_version"] == SCHEMA_VERSION
    assert receipt["authority_effect"] == AUTHORITY_EFFECT
    retrieved = [h for h in receipt["hits"] if h["status"] == "retrieved"]
    assert retrieved == []
    # not_found marker or empty retrieved only
    assert all(
        h.get("title") == "" or h.get("status") == "not_found" for h in receipt["hits"]
    )


def test_truncation_flag() -> None:
    results = [
        {
            "display_name": f"Paper {i}",
            "publication_year": 2020 + (i % 3),
            "doi": f"https://doi.org/10.1/{i}",
            "authorships": [{"author": {"display_name": "A"}}],
            "primary_location": {
                "landing_page_url": f"https://example/{i}",
                "source": {},
            },
            "ids": {},
        }
        for i in range(10)
    ]
    transport = _transport_map(
        {
            "openalex.org": (
                200,
                json.dumps({"meta": {"count": 42}, "results": results}),
            ),
        }
    )
    receipt = lookup_literature(
        LiteratureQuery(raw="category theory", sources=("openalex",), max_hits=5),
        transport=transport,
    )
    assert receipt["count_reconciliation"]["truncated"] is True
    assert receipt["count_reconciliation"]["retrieved_total"] == 5
    assert receipt["count_reconciliation"]["expected_total"] == 42


def test_failure_isolation() -> None:
    transport = _transport_map(
        {
            "openalex.org": (429, "rate limit"),
            "crossref.org": (
                200,
                json.dumps(
                    {
                        "message": {
                            "total-results": 1,
                            "items": [
                                {
                                    "title": ["Good Paper"],
                                    "DOI": "10.1/abc",
                                    "issued": {"date-parts": [[2021]]},
                                    "author": [{"given": "A", "family": "B"}],
                                    "container-title": ["J"],
                                    "URL": "https://example/a",
                                }
                            ],
                        }
                    }
                ),
            ),
        }
    )
    receipt = lookup_literature(
        LiteratureQuery(
            raw="obstruction", sources=("openalex", "crossref"), max_hits=10
        ),
        transport=transport,
    )
    assert any(f["error_class"] == "http_error" for f in receipt["failures"])
    assert any(
        h["status"] == "retrieved" and h["doi"] == "10.1/abc" for h in receipt["hits"]
    )


def test_authority_effect_none() -> None:
    transport = _transport_map(
        {"openalex.org": (200, json.dumps({"meta": {"count": 0}, "results": []}))}
    )
    receipt = lookup_literature(
        LiteratureQuery(raw="x", sources=("openalex",)),
        transport=transport,
    )
    assert receipt["authority_effect"] == "None"


def test_empty_query_refused() -> None:
    with pytest.raises(LiteratureLookupError):
        lookup_literature(LiteratureQuery(raw="   ", sources=("openalex",)))
