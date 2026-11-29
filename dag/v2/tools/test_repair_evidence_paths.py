"""Regression checks for active-path repair without rewriting source statements."""

import pytest

from dag.v2.tools.repair_evidence_paths import current_path, rewrite_artifact_paths


def test_relocation_chain_reaches_current_path():
    moves = {"code/rust/old.rs": "code/rust/intermediate.rs", "code/rust/intermediate.rs": "code/rust/current.rs"}
    assert current_path("code/rust/old.rs", moves) == "code/rust/current.rs"
    assert current_path("lean4/Unchanged.lean", moves) == "lean4/Unchanged.lean"


def test_relocation_cycle_refuses():
    with pytest.raises(ValueError, match="Relocation cycle"):
        current_path("a", {"a": "b", "b": "a"})


def test_nested_artifacts_keep_diagnostic_symbol_and_note():
    original = {"rust_checks": ["code/rust/old.rs"], "rust_diagnostics": ["code/rust/old.rs::counterexample"], "note": "See code/rust/old.rs for its historical result"}
    changed = rewrite_artifact_paths(original, {"code/rust/old.rs": "code/rust/current.rs"})
    assert original["rust_checks"] == ["code/rust/old.rs"]
    assert changed == {"rust_checks": ["code/rust/current.rs"], "rust_diagnostics": ["code/rust/current.rs::counterexample"], "note": original["note"]}


def test_diagnostic_fragment_is_preserved():
    assert rewrite_artifact_paths("old.rs#theorem (counterexample)", {"old.rs": "new.rs"}) == "new.rs#theorem (counterexample)"
