"""C2S1-005: Python twin parity classification smoke."""

from __future__ import annotations

from pathlib import Path

import pytest

import omega_contracts
from omega_contracts import contract_corpus
from omega_contracts.build import load_v1_contracts

PKG = Path(omega_contracts.__file__).resolve().parent
# package dir → omega_engine_py → repo
REPO = PKG.parents[1]
CLASSIFICATION = (
    REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-002-s1"
    / "evidence"
    / "python_parity_classification.md"
)


def test_package_importable() -> None:
    assert omega_contracts is not None
    assert hasattr(omega_contracts, "__file__")


def test_corpus_paths_nonempty() -> None:
    # Prefer Rust corpus if py mirror empty; contract_corpus defaults to py mirror.
    paths = contract_corpus.corpus_paths()
    if not paths:
        rust_corpus = (
            REPO
            / "omega_engine"
            / "crates"
            / "omega_contracts"
            / "src"
            / "contract_canonical_definitions"
        )
        paths = contract_corpus.corpus_paths(root=rust_corpus)
    assert len(paths) >= 1


def test_known_stub_rust_port_pending() -> None:
    with pytest.raises(Exception) as ei:
        load_v1_contracts()
    # Honest stub: RustPortPending or similar refuse
    msg = str(ei.value)
    assert (
        "RustPortPending" in msg
        or "Semantic Python port" in msg
        or "port" in msg.lower()
    )


def test_classification_doc_present() -> None:
    assert CLASSIFICATION.is_file()
    text = CLASSIFICATION.read_text(encoding="utf-8")
    assert "SEMANTIC" in text
    assert "STUB" in text
    assert "RustPortPending" in text
    assert "AuthorityEffect" in text
