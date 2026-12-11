"""Runtime action adapter for omega_engine_prompt_civilization using the OEOS native process seam.

Invocation and convenience methods return the complete railway outcome, not
bare action results. Callers retain that record before inspecting its payload.
AuthorityEffect: None.
"""

from __future__ import annotations

import threading
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Any

from omega_engine_operating_system.adapters.rust_host import ffi as native_host
from omega_engine_operations.domain.rop.result import Refusal, Result


def find_omega_symbol_game_binary() -> Path:
    """Locate the native executable by delegating to the canonical OEOS seam."""
    from omega_engine_operating_system.adapters.rust_host.ffi import (
        locate_host_binary,
    )

    located = locate_host_binary()
    if located.is_err:
        refusal = located.unwrap_err()
        raise FileNotFoundError(
            f"{getattr(refusal, 'code', 'HOST_BINARY_NOT_FOUND')}: "
            f"{getattr(refusal, 'message', refusal)}"
        )
    return located.unwrap().binary


class RustPromptCivilizationHost:
    """Thin Python interface over omega_prompt_civilization via the OEOS host."""

    def __init__(self, binary_path: str | Path | None = None) -> None:
        if binary_path is not None:
            self._binary_path = Path(binary_path).resolve()
        else:
            self._binary_path = find_omega_symbol_game_binary()
        self._host = native_host.RustSymbolGameHost(
            binary=self._binary_path, timeout_seconds=30
        )

    @property
    def binary_path(self) -> Path:
        return self._binary_path

    def invoke_runtime(
        self, action: str, payload: Any
    ) -> Result[Mapping[str, Any], Refusal]:
        """Return the canonical seam's full per-call outcome or typed refusal."""
        return self._host.invoke_runtime(action, payload)

    def invoke(self, action: str, payload: Any) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch without extracting or relabeling the native outcome."""
        return self.invoke_runtime(action, payload)

    # ------------------------------------------------------------------
    # omega_prompt_civilization actions
    # ------------------------------------------------------------------

    def interrogate(self, content: str) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch Socratic interrogation to native omega_prompt_civilization."""
        return self.invoke_runtime(
            "prompt_civilization",
            {"operation": "interrogate", "content": content},
        )

    def process_wild_inbound(
        self,
        prompt_id: str,
        content: str,
        state: Mapping[str, Any] | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Process wild inbound prompt text through native interrogation."""
        payload = {
            "operation": "process_wild_inbound",
            "prompt_id": prompt_id,
            "content": content,
            "state": dict(state) if state is not None else {},
        }
        return self.invoke_runtime("prompt_civilization", payload)

    def ingest_prompt(
        self,
        prompt_id: str,
        content: str,
        state: Mapping[str, Any] | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Ingest prompt text through native candidate promotion decision."""
        payload = {
            "operation": "ingest_prompt",
            "prompt_id": prompt_id,
            "content": content,
            "state": dict(state) if state is not None else {},
        }
        return self.invoke_runtime("prompt_civilization", payload)

    def promote_candidate(
        self,
        prompt_id: str,
        state: Mapping[str, Any] | None = None,
        pagerank_score: str | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Promote prompt to candidate tier."""
        payload: dict[str, Any] = {
            "operation": "promote_candidate",
            "prompt_id": prompt_id,
            "state": dict(state) if state is not None else {},
        }
        if pagerank_score is not None:
            payload["pagerank_score"] = pagerank_score
        return self.invoke_runtime("prompt_civilization", payload)

    def promote_reviewed(
        self,
        prompt_id: str,
        state: Mapping[str, Any] | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Promote prompt to reviewed tier."""
        payload = {
            "operation": "promote_reviewed",
            "prompt_id": prompt_id,
            "state": dict(state) if state is not None else {},
        }
        return self.invoke_runtime("prompt_civilization", payload)

    def promote_admitted(
        self,
        prompt_id: str,
        state: Mapping[str, Any] | None = None,
        operator_signature: str | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Promote prompt to admitted tier (requires authenticated signature)."""
        payload = {
            "operation": "promote_admitted",
            "prompt_id": prompt_id,
            "state": dict(state) if state is not None else {},
            "operator_signature": operator_signature,
        }
        return self.invoke_runtime("prompt_civilization", payload)

    def promote_cemetery(
        self,
        prompt_id: str,
        reason: str,
        state: Mapping[str, Any] | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Promote prompt to cemetery tier with failure reason."""
        payload = {
            "operation": "promote_cemetery",
            "prompt_id": prompt_id,
            "reason": reason,
            "state": dict(state) if state is not None else {},
        }
        return self.invoke_runtime("prompt_civilization", payload)

    def authorize_admission(
        self,
        prompt_id: str,
        operator_signature: str | None = None,
        state: Mapping[str, Any] | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Authorize admission of prompt with operator signature."""
        payload = {
            "operation": "authorize_admission",
            "prompt_id": prompt_id,
            "operator_signature": operator_signature,
            "state": dict(state) if state is not None else {},
        }
        return self.invoke_runtime("prompt_civilization", payload)

    def rank(self, payload: Mapping[str, Any]) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch demographic PageRank scoring to native prompt_rank action."""
        return self.invoke_runtime("prompt_rank", dict(payload))

    def metabolism(
        self, payload: Mapping[str, Any]
    ) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch demographic metabolism transmutations to native prompt_metabolism action."""
        return self.invoke_runtime("prompt_metabolism", dict(payload))

    def learning_signals(
        self, payload: Mapping[str, Any]
    ) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch turn history to native learning_signals extraction action."""
        return self.invoke_runtime("learning_signals", dict(payload))

    def pharmacy_detect(
        self, payload: Mapping[str, Any]
    ) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch candidate text or JSON to native pharmacy detector."""
        return self.invoke_runtime("pharmacy_detect", dict(payload))


class RustPromptWorkbenchHost:
    """Thin Python interface over omega_prompt_workbench via the OEOS host."""

    def __init__(self, binary_path: str | Path | None = None) -> None:
        if binary_path is not None:
            self._binary_path = Path(binary_path).resolve()
        else:
            self._binary_path = find_omega_symbol_game_binary()
        self._host = native_host.RustSymbolGameHost(
            binary=self._binary_path, timeout_seconds=30
        )

    @property
    def binary_path(self) -> Path:
        return self._binary_path

    def invoke_runtime(
        self, action: str, payload: Any
    ) -> Result[Mapping[str, Any], Refusal]:
        """Return the canonical seam's full per-call outcome or typed refusal."""
        return self._host.invoke_runtime(action, payload)

    def invoke(self, action: str, payload: Any) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch without extracting or relabeling the native outcome."""
        return self.invoke_runtime(action, payload)

    def ops_catalogue(self) -> Result[Mapping[str, Any], Refusal]:
        """Fetch the registered workbench operations catalogue."""
        return self.invoke_runtime(
            "prompt_workbench", {"operation": "ops_catalogue"}
        )

    def choose_family(
        self,
        text: str,
        choice: str | Mapping[str, Any] | None = None,
        read_from: str = "seed",
    ) -> Result[Mapping[str, Any], Refusal]:
        """Classify and choose prompt family for candidate text."""
        payload: dict[str, Any] = {
            "operation": "choose_family",
            "text": text,
            "read_from": read_from,
        }
        if choice is not None:
            payload["choice"] = choice
        return self.invoke_runtime("prompt_workbench", payload)

    def apply_healthy(
        self,
        seed: str,
        op_ids: Sequence[str] | None = None,
        *,
        known: Sequence[Mapping[str, Any]] | None = None,
        operads: Mapping[str, Any] | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Apply healthy mutation operations to candidate seed text."""
        payload: dict[str, Any] = {
            "operation": "apply_healthy",
            "seed": seed,
        }
        if op_ids is not None:
            payload["op_ids"] = list(op_ids)
        if known is not None:
            payload["known"] = [dict(k) for k in known]
        if operads is not None:
            payload["operads"] = dict(operads)
        return self.invoke_runtime("prompt_workbench", payload)

    def prepare(
        self,
        request: Mapping[str, Any] | None = None,
        **kwargs: Any,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Prepare a new workbench run artifact from seed or request mapping."""
        payload: dict[str, Any] = {"operation": "prepare", **kwargs}
        if request is not None:
            payload["request"] = dict(request)
        return self.invoke_runtime("prompt_workbench", payload)

    def check(
        self,
        run: Mapping[str, Any],
        **kwargs: Any,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Check a model reply or fixture against a prepared run."""
        payload = {"operation": "check", "run": dict(run), **kwargs}
        return self.invoke_runtime("prompt_workbench", payload)

    def package(self, run: Mapping[str, Any]) -> Result[Mapping[str, Any], Refusal]:
        """Package a checked workbench run into a deterministic zip bundle."""
        payload = {"operation": "package", "run": dict(run)}
        return self.invoke_runtime("prompt_workbench", payload)

    def receipt(self, run: Mapping[str, Any]) -> Result[Mapping[str, Any], Refusal]:
        """Generate a cryptographic receipt for a workbench run."""
        payload = {"operation": "receipt", "run": dict(run)}
        return self.invoke_runtime("prompt_workbench", payload)


class RustSymbolGameHost(RustPromptCivilizationHost, RustPromptWorkbenchHost):
    """Unified native host for prompt civilization and prompt workbench."""

    pass


_DEFAULT_HOST: RustSymbolGameHost | None = None
_DEFAULT_HOST_LOCK = threading.Lock()


def get_default_host() -> RustSymbolGameHost:
    """Return the singleton RustSymbolGameHost instance."""
    global _DEFAULT_HOST
    if _DEFAULT_HOST is None:
        with _DEFAULT_HOST_LOCK:
            if _DEFAULT_HOST is None:
                _DEFAULT_HOST = RustSymbolGameHost()
    return _DEFAULT_HOST
