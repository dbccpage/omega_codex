"""The root conftest installs no import alias and edits no ``sys.path``.

AuthorityEffect: None. The legacy ``omega_engine_projects`` namespace no longer exists, so a
test session must not resolve it.
"""

from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]


def test_legacy_namespace_does_not_resolve_in_a_test_session() -> None:
    assert importlib.util.find_spec("omega_engine_projects") is None
    assert not [f for f in sys.meta_path if "AliasFinder" in type(f).__name__]


def test_root_conftest_does_not_touch_sys_path_or_meta_path() -> None:
    tree = ast.parse((REPO / "conftest.py").read_text(encoding="utf-8"))
    touched = [
        node.attr
        for node in ast.walk(tree)
        if isinstance(node, ast.Attribute)
        and isinstance(node.value, ast.Name)
        and node.value.id == "sys"
        and node.attr in {"path", "meta_path"}
    ]
    assert touched == []
