"""Anthropic Messages provider template for the remote teamwork executor.

Current Anthropic models reject sampling parameters and, on Opus 5.5 and
Sonnet 5.5, a disabled-thinking request. This template sends neither and uses
``output_config.effort`` to bound thinking. Cost is a host rating against an
operator-pinned price snapshot, recorded as ``rated_cost_usd``; it is not a
vendor bill. The run-wide ceiling is at most $4.00.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import ClassVar

from omega_engine_pfp.infrastructure.estimated_gateway import (
    ANTHROPIC_RUN_CEILING_MICROUSD,
    create_accounted_anthropic_gateway,
)
from omega_engine_woland.domain.providers.types import DecodingParamsV1, Provider

from .teamwork_remote import (
    EFFORT_LEVELS,
    RemoteProviderTemplate,
    RemoteTeamworkExecutor,
    build_remote_executor,
    compact_profile,
    strict_schema,
)


ANTHROPIC_PRESET_MODEL_MAP = {
    "anthropic/claude-3.7-sonnet:thinking": "claude-opus-5-5",
    "anthropic/claude-3.7-sonnet": "claude-sonnet-5-5",
    "anthropic/claude-3.5-sonnet": "claude-sonnet-5-5",
    "anthropic/claude-3.5-haiku": "claude-haiku-5-5",
    "openai/o3-mini": "claude-opus-5-5",
    "openai/gpt-4o": "claude-sonnet-5-5",
    "openai/gpt-4o-mini": "claude-haiku-5-5",
    "deepseek/deepseek-r1": "claude-sonnet-5-5",
    "google/gemini-2.5-flash": "claude-haiku-5-5",
    "google/gemini-2.5-flash-lite": "claude-haiku-5-5",
}


@dataclass(frozen=True)
class AnthropicTemplate(RemoteProviderTemplate):
    name: str = "anthropic"
    provider: Provider = Provider.ANTHROPIC
    budget_schemas: frozenset = frozenset({"pfp.anthropic-rated-run.v1"})
    ceiling_microusd: int = ANTHROPIC_RUN_CEILING_MICROUSD
    ceiling_label: str = "$4.00"

    def resolve_model(self, model: str, *, preset: str | None = None) -> str:
        if preset == "cross-family" and model == "anthropic/claude-3.7-sonnet":
            return "claude-opus-5-5"
        return ANTHROPIC_PRESET_MODEL_MAP.get(model, model) if preset is not None else model

    def decoding(self, action, turn, *, effort=None):
        if effort is not None and effort not in EFFORT_LEVELS:
            raise ValueError("INVALID_EFFORT")
        return DecodingParamsV1(
            allow_fallbacks=False,
            response_format=strict_schema(turn) if compact_profile(action) else None,
            effort=effort,
        )

    def gateway(self, model, max_output_tokens, **options):
        if options.pop("max_cost_microusd", None) is not None:
            raise ValueError("ANTHROPIC_RATED_BUDGET_REQUIRED: use --max-estimated-cost-microusd")
        if options.pop("allow_unbounded_cost", False):
            raise ValueError("WOLAND_RUN_BUDGET_REQUIRED")
        snapshot = options.pop("pricing_snapshot", None)
        if snapshot is None:
            raise ValueError("ANTHROPIC_PRICING_SNAPSHOT_REQUIRED")
        # Long Opus replies can exceed the gateway's 60 s default; a timeout leaves cost unknown.
        return create_accounted_anthropic_gateway(model, max_output_tokens,
            pricing_snapshot=snapshot, timeout=options.pop("timeout", 300.0), **options)

    def rated_cost(self, gateway, attempt_id):
        try:
            return gateway.action(attempt_id).get("rated_cost_usd")
        except (KeyError, AttributeError):
            return None


@dataclass
class AnthropicTeamworkExecutor(RemoteTeamworkExecutor):
    template: ClassVar[RemoteProviderTemplate] = AnthropicTemplate()


def create_anthropic_executor(model: str, max_output_tokens: int, **options) -> AnthropicTeamworkExecutor:
    """Require a rated run-wide ceiling of at most $4.00 and a pinned price snapshot."""
    return build_remote_executor(AnthropicTeamworkExecutor, model, max_output_tokens, **options)
