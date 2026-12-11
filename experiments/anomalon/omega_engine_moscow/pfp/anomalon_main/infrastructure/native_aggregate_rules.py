"""Native run-root decision rules adapter. AuthorityEffect: None.

Sends one flat request to a ``pfp_aggregates`` host action
(``omega_symbol_game_runtime::aggregate_rules``) and returns the decoded
answer. It decides nothing itself: a missing host, a transport failure or an
answer that is not a JSON object is ``NativeAggregateRulesUnavailable``.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from omega_engine_pfp.domain.ports.aggregate_rules_port import (
    NativeAggregateRulesUnavailable,
    register_aggregate_rules,
)

ACTIONS = frozenset(
    {
        "code_change_rules_evaluate",
        "code_change_terminal_derive",
        "code_change_path_fences",
        "llm_turn_rules_evaluate",
        "llm_turn_terminal_derive",
        "llm_turn_reply_block_parse",
    }
)


class NativeAggregateRules:
    """Evaluate run-root decisions through the native host."""

    def __init__(self, host: Any | None = None) -> None:
        self._host = host

    def _resolved_host(self) -> Any:
        if self._host is None:
            from omega_engine_pfp.ffi import RustSymbolGameHost

            self._host = RustSymbolGameHost()
        return self._host

    def decide(self, action: str, request: Mapping[str, Any]) -> Mapping[str, Any]:
        if action not in ACTIONS:
            raise NativeAggregateRulesUnavailable(f"unknown aggregate rules action: {action}")
        try:
            response = self._resolved_host().invoke_runtime(action, dict(request))
        except Exception as error:  # the host could not be started at all
            raise NativeAggregateRulesUnavailable(type(error).__name__) from error
        outcome = getattr(response, "value", None)
        if not isinstance(outcome, Mapping):
            raise NativeAggregateRulesUnavailable(str(getattr(response, "error", response)))
        if outcome.get("success") is not True:
            raise NativeAggregateRulesUnavailable(str(outcome.get("error")))
        answer = outcome.get("result")
        if not isinstance(answer, Mapping):
            raise NativeAggregateRulesUnavailable("the host answered without a result")
        return answer


register_aggregate_rules(NativeAggregateRules())
