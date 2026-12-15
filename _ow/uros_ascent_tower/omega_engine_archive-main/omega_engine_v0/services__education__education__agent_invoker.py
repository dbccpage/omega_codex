"""
--- yaml
title: agent_invoker
file_name: agent_invoker.py
file_location: ~/anomalon/anomalon_kernel/application/services/education/education/agent_invoker.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Pipeline Agent Invoker -- Generic agent invocation for education pipeline phases.

Loads agent prompts from the Anomalon Kernel (prompt service or in-process fallback),
invokes the Anthropic API, parses JSON output, and emits Event Spine events.

L1-001: Sprint 114.
"""

from __future__ import annotations

import json
import re
import time
import uuid
from typing import Any, Optional

import anthropic
import httpx

from backend.logging_config import get_logger
from anomalon_kernel.application.services.sdlc.shared.phase_executor import PhaseConfig

log = get_logger(__name__)

# Prompt service defaults (Kernel HTTP API when used)
PROMPT_SERVICE_BASE_URL = "http://localhost:8001"
PROMPT_SERVICE_TIMEOUT = 30.0

# Anthropic defaults
ANTHROPIC_MODEL = "claude-sonnet-4-20250514"
ANTHROPIC_MAX_TOKENS = 16384


def _response_format_for_phase(phase_id: str) -> str:
    """Return instruction string requiring JSON-only response for the given phase."""
    formats = {
        "diamond_expand": (
            "Respond with exactly one JSON object. No markdown, no prose before or after. "
            "Required keys: summary (string), candidates (array of strings)."
        ),
        "diamond_prune": (
            "Respond with exactly one JSON object. No markdown, no prose before or after. "
            "Required keys: summary (string), surviving (array of strings)."
        ),
        "diamond_compress": (
            "Respond with exactly one JSON object. No markdown, no prose before or after. "
            "Required keys: summary (string), code (string)."
        ),
        "diamond_audit": (
            "Respond with exactly one JSON object. No markdown, no prose before or after. "
            "Required keys: summary (string), quality_score (number 0-1), recommendation (string: 'ship' or 'iterate')."
        ),
    }
    return formats.get(
        phase_id,
        "Respond with exactly one JSON object. No markdown, no prose before or after. Include a 'summary' key.",
    )


class PipelineAgentInvoker:
    """Invokes pipeline agents via Kernel prompt loading + Anthropic API.

    Conceptual flow: load prompt -> prepare input -> invoke -> parse output -> emit events.

    The SDLC ``AgentInvoker`` was used as a reference for conceptual flow only.
    This class is standalone -- no orchestrator dependency. Prompts are loaded from
    the Anomalon Kernel (prompt service HTTP API or in-process fallback), and
    ``PhaseConfig`` is taken directly.
    """

    def __init__(
        self,
        prompt_service_base_url: str = PROMPT_SERVICE_BASE_URL,
        anthropic_api_key: Optional[str] = None,
        anthropic_model: str = ANTHROPIC_MODEL,
        event_callback: Optional[Any] = None,
        agent_model_map: Optional[dict[str, str]] = None,
    ):
        self.prompt_service_base_url = prompt_service_base_url
        self.anthropic_api_key = anthropic_api_key
        self.anthropic_model = anthropic_model
        self.event_callback = event_callback
        self.agent_model_map = agent_model_map or {}

    def _model_for_agent(self, agent_code: str) -> str:
        """Return the model string used for this agent (runtime config only — non-hallucinatable)."""
        return self.agent_model_map.get(agent_code, self.anthropic_model)

    @staticmethod
    def _is_ollama_model(model: str) -> bool:
        """Return True if model name indicates an Ollama-served model (colon heuristic)."""
        return ":" in model

    def invoke_phase(
        self,
        config: PhaseConfig,
        previous_output: Optional[dict[str, Any]] = None,
    ) -> dict[str, Any]:
        """Execute a single pipeline phase by invoking the assigned agent.

        Args:
            config: Phase configuration with agent_code, timeout, retry settings.
            previous_output: Output dict from the previous phase (None for first phase).

        Returns:
            Parsed output dict from the agent.

        Raises:
            TimeoutError: If agent invocation exceeds timeout.
            ValueError: If agent output cannot be parsed as valid JSON.
            RuntimeError: If all retries are exhausted.
        """
        call_id = str(uuid.uuid4())
        retry_count = getattr(config, "retry_count", 1) or 1
        timeout_seconds = getattr(config, "timeout_seconds", 600) or 600

        self._emit_event("invoke", config, call_id=call_id)
        start_time = time.monotonic()

        last_error: Optional[Exception] = None

        for attempt in range(1, retry_count + 1):
            try:
                # 1. Load agent prompt from Kernel (prompt service or in-process fallback)
                system_prompt = self._load_agent_prompt(config.agent_code)

                # 2. Model for this agent (runtime config only — non-hallucinatable)
                model_used = self._model_for_agent(config.agent_code)

                # 3. Prepare phase input
                user_message = self._prepare_phase_input(config, previous_output)

                # 4. Call API with that model
                raw_response = self._call_agent(
                    system_prompt=system_prompt,
                    user_message=user_message,
                    timeout=timeout_seconds,
                    model=model_used,
                )

                # 5. Parse JSON output and attach model_used (never from LLM — non-hallucinatable)
                try:
                    output = self._parse_agent_output(raw_response)
                except ValueError as parse_err:
                    # Agent returned markdown/prose instead of JSON; continue with fallback so pipeline doesn't crash
                    log.warning(
                        "Agent response was not valid JSON; using fallback dict",
                        phase=config.phase_id,
                        agent=config.agent_code,
                        error=str(parse_err),
                    )
                    stripped = raw_response.strip()
                    output = {
                        "summary": stripped[:500] if stripped else "(no response)",
                        "raw_response": raw_response,
                        "parse_error": True,
                    }
                output["model_used"] = model_used
                output["provider"] = "ollama" if self._is_ollama_model(model_used) else "anthropic"

                elapsed_ms = int((time.monotonic() - start_time) * 1000)
                self._emit_event(
                    "complete",
                    config,
                    call_id=call_id,
                    elapsed_ms=elapsed_ms,
                )
                return output

            except Exception as e:
                last_error = e
                log.warning(
                    "Phase invocation attempt failed",
                    phase=config.phase_id,
                    agent=config.agent_code,
                    attempt=attempt,
                    max_attempts=retry_count,
                    error=str(e),
                )
                if attempt < retry_count:
                    continue

        elapsed_ms = int((time.monotonic() - start_time) * 1000)
        self._emit_event(
            "error",
            config,
            call_id=call_id,
            elapsed_ms=elapsed_ms,
            error=str(last_error),
        )
        raise RuntimeError(f"Phase {config.phase_id} failed after {retry_count} attempts: {last_error}") from last_error

    def _load_agent_prompt(self, agent_code: str) -> str:
        """Load agent system prompt from the Anomalon Kernel.

        Tries the prompt service (HTTP) first. For Diamond Press agents (monkey,
        jester, sentinel, are), falls back to in-process kernel prompts from
        anomalon_kernel.application.press when the prompt service is unavailable or
        returns empty, so the Box_G-modal sub-topos uses hermetically sealed prompts.

        Args:
            agent_code: Agent identifier (e.g. 'lesson_planner', 'monkey').

        Returns:
            Full system prompt string with injected skills.

        Raises:
            RuntimeError: If prompt service call fails and no Kernel fallback exists.
        """
        url = f"{self.prompt_service_base_url}/tools/get_agent_prompt"
        try:
            response = httpx.post(
                url,
                json={"agent_name": agent_code},
                timeout=PROMPT_SERVICE_TIMEOUT,
            )
            response.raise_for_status()
            data = response.json()
            prompt = data.get("prompt") or data.get("content") or data.get("result", "")
            if not prompt:
                raise ValueError(f"Empty prompt returned for agent '{agent_code}'")
            return prompt
        except httpx.HTTPError as e:
            # Diamond Press: fallback to in-process Kernel prompts when service is unreachable
            try:
                from anomalon_kernel.application.press.prompts import get_diamond_press_prompt

                fallback = get_diamond_press_prompt(agent_code)
                if fallback:
                    log.info(
                        "Using Kernel default prompt for Diamond Press agent (prompt service unavailable or empty)",
                        agent_code=agent_code,
                    )
                    return fallback
            except ImportError:
                pass
            raise RuntimeError(f"Prompt load failed for '{agent_code}': {e}") from e

    def _prepare_phase_input(
        self,
        config: PhaseConfig,
        previous_output: Optional[dict[str, Any]],
    ) -> str:
        """Prepare the user message content for the agent invocation.

        Args:
            config: Phase configuration.
            previous_output: Output from previous phase.

        Returns:
            JSON-formatted user message string.
        """
        payload: dict[str, Any] = {
            "phase": config.phase_id,
            "phase_name": config.phase_name,
            "output_file": config.output_file,
        }

        if previous_output is not None:
            payload["previous_phase_output"] = previous_output

        if config.description:
            payload["instructions"] = config.description

        # Require JSON-only response so _parse_agent_output can parse reliably
        payload["response_format"] = _response_format_for_phase(config.phase_id)

        return json.dumps(payload, indent=2)

    def _call_ollama_chat(
        self,
        system_prompt: str,
        user_message: str,
        model: str,
        timeout: float = 600,
    ) -> str:
        """Call Ollama local API for a chat completion.

        Args:
            system_prompt: Agent system prompt.
            user_message: Prepared phase input as JSON string.
            model: Ollama model name (e.g. ``llama3.2:3b``).
            timeout: Request timeout in seconds.

        Returns:
            Raw text response from Ollama.

        Raises:
            TimeoutError: If the Ollama request times out.
            RuntimeError: If the Ollama API call fails.
        """
        try:
            response = httpx.post(
                "http://localhost:11434/api/chat",
                json={
                    "model": model,
                    "messages": [
                        {"role": "system", "content": system_prompt},
                        {"role": "user", "content": user_message},
                    ],
                    "stream": False,
                },
                timeout=timeout,
            )
            response.raise_for_status()
            data = response.json()
            return data.get("message", {}).get("content", "")
        except httpx.TimeoutException as e:
            raise TimeoutError(f"Ollama call timed out after {timeout}s: {e}") from e
        except httpx.HTTPStatusError as e:
            raise RuntimeError(f"Ollama API call failed (HTTP {e.response.status_code}): {e}") from e
        except Exception as e:
            raise RuntimeError(f"Ollama API call failed: {e}") from e

    def _call_agent(
        self,
        system_prompt: str,
        user_message: str,
        timeout: float = 600,
        model: Optional[str] = None,
    ) -> str:
        """Call the API with the loaded prompt and input.

        Routes to Ollama for models containing a colon (e.g. ``llama3.2:3b``),
        otherwise uses Anthropic.

        Args:
            system_prompt: Agent system prompt from the Kernel.
            user_message: Prepared phase input as JSON string.
            timeout: Request timeout in seconds.
            model: Model to use (default self.anthropic_model). Set from _model_for_agent so it is non-hallucinatable.

        Returns:
            Raw text response from the agent.

        Raises:
            TimeoutError: If the request times out.
            RuntimeError: If the API call fails.
        """
        model = model or self.anthropic_model

        if self._is_ollama_model(model):
            return self._call_ollama_chat(system_prompt, user_message, model, timeout)

        try:
            client = anthropic.Anthropic(api_key=self.anthropic_api_key)
            message = client.messages.create(
                model=model,
                max_tokens=ANTHROPIC_MAX_TOKENS,
                system=system_prompt,
                messages=[{"role": "user", "content": user_message}],
                timeout=timeout,
            )
            # Extract text from response
            text_blocks = [block.text for block in message.content if hasattr(block, "text")]
            return "\n".join(text_blocks)

        except Exception as e:
            if "timeout" in str(e).lower() or "timed out" in str(e).lower():
                raise TimeoutError(f"Agent call timed out after {timeout}s: {e}") from e
            raise RuntimeError(f"Anthropic API call failed: {e}") from e

    def _parse_agent_output(self, raw_response: str) -> dict[str, Any]:
        """Parse JSON output from agent response text.

        Attempts direct JSON parse first, then searches for JSON blocks
        in the response (e.g. markdown code fences).

        Args:
            raw_response: Raw text from the agent.

        Returns:
            Parsed dict.

        Raises:
            ValueError: If no valid JSON found in response.
        """
        # Try direct parse
        stripped = raw_response.strip()
        try:
            return json.loads(stripped)
        except json.JSONDecodeError:
            pass

        # Try extracting JSON from markdown code blocks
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

        raise ValueError(f"Could not parse JSON from agent response (first 200 chars): {stripped[:200]}")

    def _emit_event(
        self,
        event_type: str,
        config: PhaseConfig,
        **kwargs: Any,
    ) -> None:
        """Emit an Event Spine event (fire-and-forget).

        Args:
            event_type: One of 'invoke', 'complete', 'error'.
            config: Phase configuration.
            **kwargs: Additional event data (call_id, elapsed_ms, error).
        """
        if not self.event_callback:
            return

        event_data = {
            "type": event_type,
            "phase_id": config.phase_id,
            "agent_code": config.agent_code,
            **kwargs,
        }

        try:
            self.event_callback(event_data)
        except Exception as e:
            # Fire-and-forget: event failures don't block phase execution
            log.warning(
                "Event emission failed",
                event_type=event_type,
                phase=config.phase_id,
                error=str(e),
            )
