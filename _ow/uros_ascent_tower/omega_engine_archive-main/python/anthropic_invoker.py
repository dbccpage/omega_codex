"""
--- yaml
title: anthropic_invoker
file_name: anthropic_invoker.py
file_location: ~/anomalon/anomalon_kernel/application/adapters/adapters/anthropic_invoker.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Anthropic Invoker - InvokerProtocol implementation for Anthropic API.

Phase 5 of Kernel Boundary Crystallization.

This adapter implements the InvokerProtocol from anomalon_kernel.ports,
providing agent invocation via the Anthropic Claude API.

Big O:
    - invoke_phase: O(1) local + O(API) network latency
"""

from __future__ import annotations

import json
import os
import re
from typing import Any

from anomalon_kernel.application.ports.invoker_port import InvokerProtocol, PhaseConfigProtocol


class AnthropicInvoker:
    """InvokerProtocol implementation using Anthropic's Claude API.

    Uses Claude Sonnet by default for phase invocations.

    Example:
        invoker = AnthropicInvoker()
        result = invoker.invoke_phase(phase_config)
    """

    DEFAULT_MODEL = "claude-sonnet-4-20250514"
    DEFAULT_MAX_TOKENS = 16384

    def __init__(
        self,
        model: str = DEFAULT_MODEL,
        api_key: str | None = None,
        max_tokens: int = DEFAULT_MAX_TOKENS,
        agent_model_map: dict[str, str] | None = None,
    ) -> None:
        """Initialize Anthropic invoker.

        Args:
            model: Default Anthropic model name.
            api_key: Anthropic API key (defaults to ANTHROPIC_API_KEY env var).
            max_tokens: Maximum tokens for response.
            agent_model_map: Optional mapping of agent_code -> model for per-agent models.
        """
        self._model = model
        self._api_key = api_key or os.environ.get("ANTHROPIC_API_KEY")
        self._max_tokens = max_tokens
        self.agent_model_map: dict[str, str] = agent_model_map or {}
        self._client: Any = None

    def _get_client(self) -> Any:
        """Lazy-load Anthropic client."""
        if self._client is not None:
            return self._client

        if not self._api_key:
            raise RuntimeError("ANTHROPIC_API_KEY environment variable not set")

        try:
            import anthropic

            self._client = anthropic.Anthropic(api_key=self._api_key)
            return self._client
        except ImportError:
            raise RuntimeError("anthropic package not installed. Run: pip install anthropic")

    def _model_for_agent(self, agent_code: str) -> str:
        """Get model for specific agent (from map or default)."""
        return self.agent_model_map.get(agent_code, self._model)

    def _load_system_prompt(self, agent_code: str) -> str:
        """Load system prompt for agent from kernel prompt service or fallback.

        In production, this would call the MCP prompt service.
        For now, returns a generic prompt.
        """
        # TODO: Integrate with MCP prompt service
        return f"You are {agent_code}. Execute the requested phase and return valid JSON."

    def _parse_response(self, raw_response: str) -> dict[str, Any]:
        """Parse JSON from agent response."""
        stripped = raw_response.strip()

        # Try direct parse
        try:
            return json.loads(stripped)
        except json.JSONDecodeError:
            pass

        # Try extracting from markdown code blocks
        json_blocks = re.findall(r"```(?:json)?\s*\n(.*?)\n```", stripped, re.DOTALL)
        for block in json_blocks:
            try:
                return json.loads(block.strip())
            except json.JSONDecodeError:
                continue

        # Try finding first { ... } block
        brace_start = stripped.find("{")
        brace_end = stripped.rfind("}")
        if brace_start >= 0 and brace_end > brace_start:
            try:
                return json.loads(stripped[brace_start : brace_end + 1])
            except json.JSONDecodeError:
                pass

        # Fallback: wrap raw response
        return {
            "summary": stripped[:500] if stripped else "(no response)",
            "raw_response": raw_response,
            "parse_error": True,
        }

    def invoke_phase(
        self,
        config: PhaseConfigProtocol,
        previous_output: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        """Execute a pipeline phase by invoking the assigned agent.

        Args:
            config: Phase configuration with agent_code, tier, timeout settings.
            previous_output: Output dict from the previous phase.

        Returns:
            Parsed output dict from the agent.

        Raises:
            RuntimeError: If API call fails after retries.
        """
        client = self._get_client()
        model = self._model_for_agent(config.agent_code)
        system_prompt = self._load_system_prompt(config.agent_code)

        # Build user message
        user_content = {
            "phase": config.phase_id,
            "phase_name": config.phase_name,
            "instructions": config.description,
        }
        if previous_output is not None:
            user_content["previous_phase_output"] = previous_output

        user_message = json.dumps(user_content, indent=2)

        try:
            message = client.messages.create(
                model=model,
                max_tokens=self._max_tokens,
                system=system_prompt,
                messages=[{"role": "user", "content": user_message}],
            )

            # Extract text from response
            text_blocks = [block.text for block in message.content if hasattr(block, "text")]
            raw_response = "\n".join(text_blocks)

            # Parse and add metadata
            output = self._parse_response(raw_response)
            output["model_used"] = model
            output["provider"] = "anthropic"

            return output

        except Exception as e:
            raise RuntimeError(f"Anthropic API call failed for {config.agent_code}: {e}") from e


# Verify protocol compliance at import time
def _verify_protocol_compliance() -> None:
    """Verify AnthropicInvoker implements InvokerProtocol."""
    invoker = AnthropicInvoker.__new__(AnthropicInvoker)
    invoker.agent_model_map = {}
    assert isinstance(invoker, InvokerProtocol), "AnthropicInvoker must implement InvokerProtocol"


_verify_protocol_compliance()


__all__ = ["AnthropicInvoker"]
