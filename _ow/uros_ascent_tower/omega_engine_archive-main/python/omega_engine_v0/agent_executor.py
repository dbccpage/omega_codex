"""
--- yaml
title: agent_executor
file_name: agent_executor.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/agent_executor.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

AgentExecutor: The Spark Plug
Bridges workflow commands to actual Claude API invocation.
Replaces _simulate_phase_output() with real execution.

Sprint 121: L1-001
"""

from __future__ import annotations

import json
import re
import time
from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any
from uuid import uuid4

import anthropic

from backend.logging_config import get_logger

log = get_logger(__name__)

# Anthropic defaults
ANTHROPIC_MODEL = "claude-sonnet-4-20250514"
ANTHROPIC_MAX_TOKENS = 4096


@dataclass
class ExecutionResult:
    """Result from an agent execution."""

    success: bool
    output: dict[str, Any]
    thinking_log: str
    tokens_used: int
    duration_seconds: float
    raw_response: str = ""
    error_message: str = ""
    execution_id: str = field(default_factory=lambda: str(uuid4()))


class AgentExecutor:
    """
    The Spark Plug: Bridges workflow commands to Claude API invocation.

    Replaces simulation with real Anthropic API calls and integrates
    with the Event Spine for observability.
    """

    def __init__(
        self,
        anthropic_client: anthropic.Anthropic | None = None,
        event_spine: Any | None = None,
        model: str = ANTHROPIC_MODEL,
    ) -> None:
        """
        Initialize the AgentExecutor.

        Args:
            anthropic_client: Pre-configured Anthropic client (creates one if None).
            event_spine: EventSpine instance for event emission (optional).
            model: Anthropic model ID to use.
        """
        self._client = anthropic_client or anthropic.Anthropic()
        self._event_spine = event_spine
        self._model = model

    def execute_agent(
        self,
        agent_code: str,
        agent_prompt: str,
        task_input: dict[str, Any],
        max_tokens: int = ANTHROPIC_MAX_TOKENS,
    ) -> ExecutionResult:
        """
        Execute an agent with the given prompt and input.

        Args:
            agent_code: Agent identifier (e.g., 'product_owner_sadc').
            agent_prompt: System prompt for the agent.
            task_input: Input data for the agent (serialized to JSON).
            max_tokens: Maximum tokens for response.

        Returns:
            ExecutionResult with success status, output, and metrics.
        """
        execution_id = str(uuid4())
        start_time = time.monotonic()
        thinking_entries: list[str] = []

        # 0. Select lambda kernel from workflow/role when provided (Diamond Press)
        workflow_type = task_input.get("workflow_type")
        role = task_input.get("role") or task_input.get("suggested_role") or task_input.get("assigned_agent_role")
        if workflow_type and role:
            from anomalon_kernel.application.workflow.primitives import select_lambda_kernel

            kernel = select_lambda_kernel(workflow_type, role if isinstance(role, str) else str(role))
            task_input = {**task_input, **{k: v for k, v in kernel.items() if k not in task_input}}

        # 1. Emit SPAWN event (agent lifecycle begins)
        self._emit_event(
            event_type="spawn",
            agent_code=agent_code,
            execution_id=execution_id,
            details={"model": self._model, "max_tokens": max_tokens},
        )

        # 2. Emit INVOKE event (task dispatched)
        self._emit_event(
            event_type="invoke",
            agent_code=agent_code,
            execution_id=execution_id,
            details={"max_tokens": max_tokens, "input_keys": list(task_input.keys())},
        )

        thinking_entries.append(f"[{datetime.now(timezone.utc).isoformat()}] Starting execution for {agent_code}")

        try:
            # 2. Call Anthropic API
            user_message = json.dumps(task_input, indent=2, default=str)
            thinking_entries.append(f"[{datetime.now(timezone.utc).isoformat()}] Calling Anthropic API")

            message = self._client.messages.create(
                model=self._model,
                max_tokens=max_tokens,
                system=agent_prompt,
                messages=[{"role": "user", "content": user_message}],
            )

            # Extract text from response
            raw_response = "\n".join(block.text for block in message.content if hasattr(block, "text"))

            tokens_used = (message.usage.input_tokens or 0) + (message.usage.output_tokens or 0)
            thinking_entries.append(
                f"[{datetime.now(timezone.utc).isoformat()}] API response received: {tokens_used} tokens"
            )

            # 3. Parse structured output
            output = self._parse_agent_output(raw_response)
            thinking_entries.append(f"[{datetime.now(timezone.utc).isoformat()}] Output parsed successfully")

            duration = time.monotonic() - start_time

            # 5. Emit COMPLETE event
            self._emit_event(
                event_type="complete",
                agent_code=agent_code,
                execution_id=execution_id,
                details={
                    "tokens_used": tokens_used,
                    "duration_seconds": round(duration, 3),
                    "output_keys": list(output.keys()),
                },
            )

            # 6. Emit DESPAWN event (agent lifecycle ends - success)
            self._emit_event(
                event_type="despawn",
                agent_code=agent_code,
                execution_id=execution_id,
                details={
                    "reason": "success",
                    "tokens_used": tokens_used,
                    "duration_seconds": round(duration, 3),
                },
            )

            return ExecutionResult(
                success=True,
                output=output,
                thinking_log="\n".join(thinking_entries),
                tokens_used=tokens_used,
                duration_seconds=duration,
                raw_response=raw_response,
                execution_id=execution_id,
            )

        except Exception as e:
            duration = time.monotonic() - start_time
            error_msg = str(e)
            thinking_entries.append(f"[{datetime.now(timezone.utc).isoformat()}] ERROR: {error_msg}")

            # Emit AGENT_ERROR event
            self._emit_event(
                event_type="error",
                agent_code=agent_code,
                execution_id=execution_id,
                severity="ERROR",
                details={
                    "error": error_msg,
                    "duration_seconds": round(duration, 3),
                },
            )

            log.error(
                "Agent execution failed",
                agent_code=agent_code,
                execution_id=execution_id,
                error=error_msg,
            )

            # Emit DESPAWN event (agent lifecycle ends - error)
            self._emit_event(
                event_type="despawn",
                agent_code=agent_code,
                execution_id=execution_id,
                details={
                    "reason": "error",
                    "error": error_msg,
                    "duration_seconds": round(duration, 3),
                },
            )

            return ExecutionResult(
                success=False,
                output={},
                thinking_log="\n".join(thinking_entries),
                tokens_used=0,
                duration_seconds=duration,
                error_message=error_msg,
                execution_id=execution_id,
            )

    def _parse_agent_output(self, raw_response: str) -> dict[str, Any]:
        """
        Parse JSON output from agent response text.

        Attempts direct JSON parse first, then searches for JSON blocks
        in the response (e.g., markdown code fences).

        Args:
            raw_response: Raw text from the agent.

        Returns:
            Parsed dict.

        Raises:
            ValueError: If no valid JSON found in response.
        """
        stripped = raw_response.strip()

        # Try direct parse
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
        agent_code: str,
        execution_id: str,
        severity: str = "INFO",
        details: dict[str, Any] | None = None,
    ) -> None:
        """
        Emit an Event Spine event (fire-and-forget).

        Args:
            event_type: One of 'spawn', 'invoke', 'complete', 'error', 'despawn'.
            agent_code: Agent code being executed.
            execution_id: Unique execution identifier.
            severity: Event severity level.
            details: Additional event data.
        """
        if not self._event_spine:
            return

        try:
            # Import here to avoid circular dependency
            from anomalon_kernel.application.agents.event_spine import make_event

            event = make_event(
                event_type=event_type,
                subject_id=agent_code,
                subject_type="agent",
                severity=severity,
                details={
                    "execution_id": execution_id,
                    **(details or {}),
                },
            )
            self._event_spine.emit_fire_and_forget(event)
        except Exception as e:
            # Fire-and-forget: event failures don't block execution
            log.warning(
                "Event emission failed",
                event_type=event_type,
                agent_code=agent_code,
                error=str(e),
            )
