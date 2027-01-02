"""Python code and test rules (test location, strict mypy, no notebook clients in pytest). AuthorityEffect: None.

Each class is a shell keyed by rule id; the Rust host decides the rule
(`omega_symbol_game_runtime::paper_rules`).
"""

from __future__ import annotations

from .base_rule import NativePaperRule


class PythonTestLocationRule(NativePaperRule):
    RULE_ID = "R_TEST_LOCATION"


class StrictMypyConfigRule(NativePaperRule):
    RULE_ID = "R_STRICT_MYPY"


class NoNotebookClientsInPytestRule(NativePaperRule):
    RULE_ID = "R_NO_NOTEBOOK_CLIENTS_IN_PYTEST"


__all__ = [
    "PythonTestLocationRule",
    "StrictMypyConfigRule",
    "NoNotebookClientsInPytestRule",
]
