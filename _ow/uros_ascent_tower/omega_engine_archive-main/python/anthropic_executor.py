"""
--- yaml
title: anthropic_executor
file_name: anthropic_executor.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/dispatch/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Anthropic API Executor (Tier 3 + Tier 1.5)

SDK-based execution for cloud LLM inference with rate limiting.
Supports 1000+ parallel agents via semaphore-based concurrency control.

Sprint 028: STORY-028-003
Sprint 132: Tier 1.5 prompt caching for cost-aware Haiku offloading.
"""

import asyncio
import hashlib
import json
import logging
import os
import time
from typing import Any

from .retry import RetryConfig, with_retry
from .types import ExecutionRequest, ExecutionResult, ExecutionTier, ModelTier

logger = logging.getLogger(__name__)

# Prefixes that indicate codification candidates (pattern learning)
CODIFICATION_PREFIXES = ("parse_", "extract_", "classify_", "validate_", "score_basic_", "filter_")


class AnthropicAPIExecutor:
    """Tier 3 executor for Anthropic API cloud inference.

    Features:
    - AsyncAnthropic client for non-blocking API calls
    - Semaphore-based concurrency limiting (default 100)
    - Model selection by task type prefix
    - Pattern signature computation for learning loop
    - Codification candidate detection

    Example:
        executor = AnthropicAPIExecutor(max_concurrent=50)

        request = ExecutionRequest(
            uow_id=uuid4(),
            task_type="parse_profile",
            task_payload={"content": "..."},
        )

        result = await executor.execute(request)
    """

    def __init__(
        self,
        api_key: str | None = None,
        max_concurrent: int = 100,
        default_max_tokens: int = 4096,
        retry_config: RetryConfig | None = None,
        enable_prompt_caching: bool = True,
    ) -> None:
        """Initialize the executor.

        Args:
            api_key: Anthropic API key (defaults to ANTHROPIC_API_KEY env var)
            max_concurrent: Maximum concurrent API calls (semaphore limit)
            default_max_tokens: Default max tokens for responses
            retry_config: Retry configuration for failed API calls
            enable_prompt_caching: Enable Anthropic prompt caching (cache_control)
                for Tier 1.5 calls with repeated schema context. Sprint 132.
        """
        self._api_key = api_key or os.environ.get("ANTHROPIC_API_KEY")
        self._max_concurrent = max_concurrent
        self._default_max_tokens = default_max_tokens
        self._retry_config = retry_config or RetryConfig()
        self._semaphore = asyncio.Semaphore(max_concurrent)
        self._client: Any = None  # Lazy-loaded anthropic.AsyncAnthropic
        self._enable_prompt_caching = enable_prompt_caching
        # Sprint 132: Track cache hit metrics
        self._cache_creation_tokens: int = 0
        self._cache_read_tokens: int = 0
        self._metrics_lock = asyncio.Lock()

    def _get_client(self) -> Any:
        """Get or create the AsyncAnthropic client (lazy loading)."""
        if self._client is None:
            try:
                import anthropic

                self._client = anthropic.AsyncAnthropic(api_key=self._api_key)
            except ImportError as err:
                raise ImportError(
                    "anthropic package required for AnthropicAPIExecutor. Install with: pip install anthropic"
                ) from err
        return self._client

    async def execute(self, request: ExecutionRequest) -> ExecutionResult:
        """Execute the request via Anthropic API with retry logic.

        Args:
            request: The execution request

        Returns:
            ExecutionResult with outcome and metrics
        """
        if not self._api_key:
            return ExecutionResult.failure(
                uow_id=request.uow_id,
                error="ANTHROPIC_API_KEY not configured",
                tier_used=ExecutionTier.CLOUD,
            )

        # Select model based on task type or explicit preference
        model_tier = request.preferred_model or ModelTier.from_task_prefix(request.task_type)
        model_id = model_tier.to_model_id()
        max_tokens = request.max_tokens or self._default_max_tokens

        # Build prompt from task payload
        prompt = self._build_prompt(request)
        use_caching = self._should_use_prompt_caching(request)

        start_time = time.perf_counter()

        async with self._semaphore:
            try:
                client = self._get_client()

                # Build API call kwargs -- with or without prompt caching
                create_kwargs = self._build_create_kwargs(
                    model_id=model_id,
                    max_tokens=max_tokens,
                    prompt=prompt,
                    request=request,
                    use_caching=use_caching,
                )

                # Define the API call as a callable for retry wrapper
                async def api_call() -> Any:
                    return await asyncio.wait_for(
                        client.messages.create(**create_kwargs),
                        timeout=request.timeout_seconds,
                    )

                # Execute with retry logic
                response, retry_count = await with_retry(
                    api_call,
                    config=self._retry_config,
                    operation_name=f"anthropic_api:{request.task_type}",
                )

                execution_time_ms = int((time.perf_counter() - start_time) * 1000)

                # Extract response content
                content = self._extract_content(response)

                # Calculate tokens consumed (including cache metrics)
                tokens_consumed = (
                    response.usage.input_tokens + response.usage.output_tokens if hasattr(response, "usage") else 0
                )
                # Track cache metrics from usage (Sprint 132)
                if hasattr(response, "usage"):
                    usage = response.usage
                    async with self._metrics_lock:
                        if hasattr(usage, "cache_creation_input_tokens"):
                            self._cache_creation_tokens += usage.cache_creation_input_tokens or 0
                        if hasattr(usage, "cache_read_input_tokens"):
                            self._cache_read_tokens += usage.cache_read_input_tokens or 0

                # Compute pattern signature and check codification candidacy
                pattern_signature = self._compute_pattern_signature(request)
                codification_candidate = self._is_codification_candidate(request)

                return ExecutionResult(
                    uow_id=request.uow_id,
                    success=True,
                    outcome={"content": content, "stop_reason": response.stop_reason},
                    tier_used=ExecutionTier.CLOUD,
                    model_used=model_tier,
                    tokens_consumed=tokens_consumed,
                    execution_time_ms=execution_time_ms,
                    pattern_signature=pattern_signature,
                    codification_candidate=codification_candidate,
                    retry_count=retry_count,
                )

            except asyncio.TimeoutError:
                execution_time_ms = int((time.perf_counter() - start_time) * 1000)
                return ExecutionResult.failure(
                    uow_id=request.uow_id,
                    error=f"API call timed out after {request.timeout_seconds}s",
                    tier_used=ExecutionTier.CLOUD,
                    execution_time_ms=execution_time_ms,
                    retry_count=self._retry_config.max_retries,
                )

            except Exception as e:
                execution_time_ms = int((time.perf_counter() - start_time) * 1000)
                logger.exception(f"Anthropic API call failed for {request.task_type}")
                return ExecutionResult.failure(
                    uow_id=request.uow_id,
                    error=str(e),
                    tier_used=ExecutionTier.CLOUD,
                    execution_time_ms=execution_time_ms,
                    retry_count=self._retry_config.max_retries,
                )

    async def execute_batch(
        self,
        requests: list[ExecutionRequest],
    ) -> list[ExecutionResult]:
        """Execute multiple requests concurrently.

        The semaphore limits actual concurrent API calls.

        Args:
            requests: List of execution requests

        Returns:
            List of results in same order as requests
        """
        tasks = [self.execute(req) for req in requests]
        return await asyncio.gather(*tasks)

    def _should_use_prompt_caching(self, request: ExecutionRequest) -> bool:
        """Determine if this request should use Anthropic prompt caching.

        Sprint 132: Prompt caching is activated when:
        - Global enable flag is set, AND
        - Request payload contains 'use_prompt_caching': True, OR
        - Request context contains 'use_prompt_caching': True
          (set by Tier 1.5 pressure valve in task_router).

        Prompt caching marks the system prompt with cache_control: {"type": "ephemeral"}
        so repeated calls with identical system context hit a 5-minute server-side cache,
        reducing input token costs by ~90%.
        """
        if not self._enable_prompt_caching:
            return False
        if request.task_payload.get("use_prompt_caching"):
            return True
        if request.context.get("use_prompt_caching"):
            return True
        return False

    def _build_create_kwargs(
        self,
        *,
        model_id: str,
        max_tokens: int,
        prompt: str,
        request: ExecutionRequest,
        use_caching: bool,
    ) -> dict[str, Any]:
        """Build kwargs for client.messages.create().

        When prompt caching is enabled, moves system-level context
        (schema definitions, agent prompts, etc.) into a system message
        with cache_control, so Anthropic caches it server-side.
        """
        if not use_caching:
            return {
                "model": model_id,
                "max_tokens": max_tokens,
                "messages": [{"role": "user", "content": prompt}],
            }

        # Extract cacheable system context from payload
        system_text = request.task_payload.get("system", "")
        user_text = request.task_payload.get("user", "") or prompt

        if not system_text:
            # No explicit system context -- promote first 80% of prompt as
            # cacheable system context (heuristic for large schema blocks).
            split_point = int(len(prompt) * 0.8)
            system_text = prompt[:split_point]
            user_text = prompt[split_point:]

        kwargs: dict[str, Any] = {
            "model": model_id,
            "max_tokens": max_tokens,
            "system": [
                {
                    "type": "text",
                    "text": system_text,
                    "cache_control": {"type": "ephemeral"},
                },
            ],
            "messages": [{"role": "user", "content": user_text}],
        }

        logger.debug(
            "Prompt caching enabled: system=%d chars, user=%d chars",
            len(system_text),
            len(user_text),
        )
        return kwargs

    @property
    def cache_metrics(self) -> dict[str, int]:
        """Return cumulative prompt cache metrics (Sprint 132)."""
        return {
            "cache_creation_tokens": self._cache_creation_tokens,
            "cache_read_tokens": self._cache_read_tokens,
        }

    def _build_prompt(self, request: ExecutionRequest) -> str:
        """Build prompt string from task payload.

        Default behavior: use 'prompt' key if present, else JSON dump payload.
        """
        payload = request.task_payload

        if "prompt" in payload:
            return str(payload["prompt"])

        if "system" in payload and "user" in payload:
            # Structured prompt
            return f"System: {payload['system']}\n\nUser: {payload['user']}"

        # Fallback: describe the task
        return f"Task: {request.task_type}\n\nPayload:\n{json.dumps(payload, indent=2)}"

    def _extract_content(self, response: Any) -> str:
        """Extract text content from API response."""
        if hasattr(response, "content") and response.content:
            # Messages API response
            for block in response.content:
                if hasattr(block, "text"):
                    return block.text
        return ""

    def _compute_pattern_signature(self, request: ExecutionRequest) -> str:
        """Compute SHA256 signature of task structure.

        Used by learning loop to track pattern frequency.
        """
        structure = {
            "task_type": request.task_type,
            "payload_keys": sorted(request.task_payload.keys()),
        }
        canonical = json.dumps(structure, sort_keys=True)
        return hashlib.sha256(canonical.encode()).hexdigest()

    def _is_codification_candidate(self, request: ExecutionRequest) -> bool:
        """Check if this task type is a codification candidate.

        Tasks with these prefixes are good candidates for graduation
        to Tier 1 (deterministic) once patterns stabilize:
        - parse_*, extract_*, classify_*, validate_*, score_basic_*, filter_*
        """
        task_lower = request.task_type.lower()
        return any(task_lower.startswith(prefix) for prefix in CODIFICATION_PREFIXES)

    @property
    def concurrent_capacity(self) -> int:
        """Return current concurrent call capacity."""
        return self._max_concurrent

    @property
    def available_slots(self) -> int:
        """Return number of available concurrent slots."""
        # _value is the current semaphore count
        return self._semaphore._value  # type: ignore[attr-defined]


# Global singleton for convenience
_global_executor: AnthropicAPIExecutor | None = None


def get_anthropic_executor(
    max_concurrent: int = 100,
) -> AnthropicAPIExecutor:
    """Get or create the global AnthropicAPIExecutor instance."""
    global _global_executor
    if _global_executor is None:
        _global_executor = AnthropicAPIExecutor(max_concurrent=max_concurrent)
    return _global_executor
