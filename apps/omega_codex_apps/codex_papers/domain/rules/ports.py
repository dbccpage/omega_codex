"""Port to the native paper-rules engine. AuthorityEffect: None.

The rules, the pandoc text probes and the review adjudication are decided by
the Rust host (`omega_symbol_game_runtime::paper_rules`). Domain code reaches
them only through this port; the adapter lives in infrastructure and
registers itself. With no adapter registered, or a host that cannot answer,
callers get ``PaperRulesUnavailableError``. Nothing here decides a rule.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Any, Mapping, Optional, Protocol, Sequence

if TYPE_CHECKING:
    from .base_rule import PaperContext


class PaperRulesUnavailableError(RuntimeError):
    """The native engine could not decide; ``code`` is the refusal code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


class PaperRulesPort(Protocol):
    """What the domain asks of the native paper-rules engine."""

    def catalog(self) -> Mapping[str, Any]:
        """Every rule's metadata, in engine order, plus shared constants."""
        ...

    def evaluate(self, ctx: "PaperContext", rule_ids: Sequence[str]) -> Sequence[Mapping[str, Any]]:
        """Wire results for ``rule_ids``, in that order."""
        ...

    def probe(self, payload: Mapping[str, Any]) -> Any:
        """The ``output`` of one named text probe."""
        ...

    def adjudicate(self, bundle: Mapping[str, Any], custody_errors: Sequence[str]) -> dict[str, Any]:
        """The review receipt for a validated bundle payload."""
        ...


_PORT: Optional[PaperRulesPort] = None


def register_paper_rules_port(port: Optional[PaperRulesPort]) -> None:
    """Register (or, with None, clear) the active paper-rules adapter."""
    global _PORT
    _PORT = port


def paper_rules_port() -> PaperRulesPort:
    """The registered adapter, or a typed refusal when none is bound."""
    if _PORT is None:
        raise PaperRulesUnavailableError(
            "PAPER_RULES_ADAPTER_UNBOUND",
            "no paper-rules adapter is registered; import "
            "omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.rules",
        )
    return _PORT


__all__ = [
    "PaperRulesPort",
    "PaperRulesUnavailableError",
    "paper_rules_port",
    "register_paper_rules_port",
]
