"""LaTeX and PDF rules (no maketitle, no table of contents, citation bijection, landscape tables, PDF present). AuthorityEffect: None.

Each class is a shell keyed by rule id; the Rust host decides the rule
(`omega_symbol_game_runtime::paper_rules`).
"""

from __future__ import annotations

from .base_rule import NativePaperRule


class NoMaketitleRule(NativePaperRule):
    RULE_ID = "R_NO_MAKETITLE"


class NoTableOfContentsRule(NativePaperRule):
    RULE_ID = "R_NO_TOC"


class CitationBijectionRule(NativePaperRule):
    RULE_ID = "R_CITATION_BIJECTION"


class LandscapeTableRule(NativePaperRule):
    RULE_ID = "R_LANDSCAPE_TABLES"


class PdfExistsAndRenderableRule(NativePaperRule):
    RULE_ID = "R_PDF_RENDERABLE"


__all__ = [
    "NoMaketitleRule",
    "NoTableOfContentsRule",
    "CitationBijectionRule",
    "LandscapeTableRule",
    "PdfExistsAndRenderableRule",
]
