"""The republication gate names a source that exists in the checkout.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

from anomalon.omega_engine.research_papers.domain.models.republication_checklist import DEFAULT_SOURCE
from anomalon.omega_engine.research_papers.use_cases.gate_52.utils import SOURCE_REF

REPO = Path(__file__).resolve().parents[4]


def test_default_source_names_an_existing_file() -> None:
    assert (REPO / DEFAULT_SOURCE).is_file(), DEFAULT_SOURCE


def test_gate_source_ref_names_an_existing_file() -> None:
    assert (REPO / SOURCE_REF).is_file(), SOURCE_REF


def test_both_constants_name_the_same_source() -> None:
    assert DEFAULT_SOURCE == SOURCE_REF
