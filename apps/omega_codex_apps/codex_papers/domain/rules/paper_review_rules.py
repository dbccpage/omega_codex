"""Adjudication of declared paper-review attestations; no proof oracle. AuthorityEffect: None.

The bundle is validated here by its model; the Rust host
(`omega_symbol_game_runtime::paper_rules::review`) decides coverage,
challenge status and blockers. This is not a current-filesystem check.
"""

from __future__ import annotations

from typing import Any

from omega_engine_applications.omega_codex_apps.codex_papers.domain.models.paper_review import ReviewBundle, validate_bundle

from .ports import PaperRulesUnavailableError, paper_rules_port


def adjudicate(bundle: ReviewBundle, custody_errors: tuple[str, ...]) -> dict[str, Any]:
    """Evaluate policy over attestations and separately recorded custody failures.

    Response/recheck array order declares chronology; newest records control.
    An invalid custody error is a ``ValueError``, as before the port.
    """
    validate_bundle(bundle)
    try:
        return paper_rules_port().adjudicate(bundle.payload(), list(custody_errors))
    except PaperRulesUnavailableError as error:
        if error.code == "PAPER_REVIEW_INVALID_CUSTODY_ERROR":
            raise ValueError("invalid recorded custody error") from error
        raise


__all__ = ["adjudicate"]
