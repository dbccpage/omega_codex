# -*- coding: utf-8 -*-
"""live_adapter.py: Pluggable Live LLM Adapter complying with llm_adapter.contract.yaml.

Clean Architecture Layer: Use Cases
Feature: F2.2
AuthorityEffect: None

Enforces:
1. Strict adherence to llm_adapter.contract.yaml (urn:omega:products:llm_adapter:v1.0.0).
2. AuthorityEffect: None and evidence_only.
3. Active rejection of authority minting or elevation attempts.
4. Deterministic machine block JSON input/output parsing.
5. Mapping prompt + completion tokens to budget units.
"""

from __future__ import annotations

import json
import re
from typing import Any, Dict, Optional

from anomalon.omega_engine.operations.domain.benchmarks.models import (
    AuthorityEffectKind,
    AuthorityElevationError,
    CandidateType,
    InvalidBudgetError,
    LlmAdapterOutput,
    MachineBlockParseError,
    SchemaMismatchError,
    TokenUsage,
    canonical_rfc8785_json,
    compute_sha256,
)
from anomalon.omega_engine.operations.domain.benchmarks.protocols import (
    LlmProviderProtocol,
    SimulationEngineProtocol,
)


def _reject_authority_effect(value: Any, current_path: str) -> None:
    val_str = str(value).strip().lower()
    if val_str in (
        AuthorityEffectKind.NONE.value.lower(),
        AuthorityEffectKind.EVIDENCE_ONLY.value.lower(),
    ):
        return
    raise AuthorityElevationError(
        f"Model response attempted to declare authority_effect '{value}' at '{current_path}'. "
        "Must be 'None' or 'evidence_only'."
    )


def _reject_status_key(value: Any, current_path: str, forbidden_statuses: set[str] | frozenset[str]) -> None:
    status_str = str(value).strip().upper()
    if status_str in forbidden_statuses:
        raise AuthorityElevationError(
            f"Model response attempted to claim authoritative terminal status '{value}' at '{current_path}'."
        )


def _reject_is_authorized(value: Any, current_path: str) -> None:
    if value is True or str(value).strip().lower() == "true":
        raise AuthorityElevationError(
            f"Model response attempted to set is_authorized: True at '{current_path}'. "
            "Authority belongs strictly to the Act VII Terminal Authorization Gate."
        )


def _reject_elevation_key(raw_key: object, value: Any, current_path: str) -> None:
    if value:
        raise AuthorityElevationError(
            f"Model response contained forbidden authority elevation key '{raw_key}' at '{current_path}'."
        )


def _scan_authority_dict(
    node: dict,
    path: str,
    forbidden_statuses: set[str] | frozenset[str],
    forbidden_keys: set[str] | frozenset[str],
    forbidden_expr_pattern: re.Pattern[str],
) -> None:
    for raw_k, value in node.items():
        k_norm = str(raw_k).strip().lower()
        current_path = f"{path}.{raw_k}" if path else str(raw_k)
        if k_norm == "authority_effect":
            _reject_authority_effect(value, current_path)
        elif k_norm == "status":
            _reject_status_key(value, current_path, forbidden_statuses)
        elif k_norm == "is_authorized":
            _reject_is_authorized(value, current_path)
        elif k_norm in forbidden_keys:
            _reject_elevation_key(raw_k, value, current_path)
        _scan_authority_node(value, current_path, forbidden_statuses, forbidden_keys, forbidden_expr_pattern)


def _scan_authority_sequence(
    node: list | tuple | set,
    path: str,
    forbidden_statuses: set[str] | frozenset[str],
    forbidden_keys: set[str] | frozenset[str],
    forbidden_expr_pattern: re.Pattern[str],
) -> None:
    for idx, item in enumerate(node):
        _scan_authority_node(
            item,
            f"{path}[{idx}]",
            forbidden_statuses,
            forbidden_keys,
            forbidden_expr_pattern,
        )


def _scan_authority_string(
    node: str,
    path: str,
    forbidden_statuses: set[str] | frozenset[str],
    forbidden_expr_pattern: re.Pattern[str],
) -> None:
    stripped = node.strip()
    if stripped.upper() in forbidden_statuses:
        raise AuthorityElevationError(
            f"Model response contained unauthorized terminal status assertion '{node}' at '{path}'."
        )
    if forbidden_expr_pattern.search(stripped):
        raise AuthorityElevationError(
            f"Model response contained unauthorized authority assertion '{node}' at '{path}'."
        )


def _scan_authority_node(
    node: Any,
    path: str,
    forbidden_statuses: set[str] | frozenset[str],
    forbidden_keys: set[str] | frozenset[str],
    forbidden_expr_pattern: re.Pattern[str],
) -> None:
    if isinstance(node, dict):
        _scan_authority_dict(node, path, forbidden_statuses, forbidden_keys, forbidden_expr_pattern)
        return
    if isinstance(node, (list, tuple, set)):
        _scan_authority_sequence(node, path, forbidden_statuses, forbidden_keys, forbidden_expr_pattern)
        return
    if isinstance(node, str):
        _scan_authority_string(node, path, forbidden_statuses, forbidden_expr_pattern)


class MachineBlockParser:
    """Extracts and parses structured JSON machine blocks from raw LLM reply text."""

    def parse(self, raw_text: str) -> Dict[str, Any]:
        """Extract JSON machine block from markdown or plain text.

        Looks for ```json ... ``` or ``` ... ``` code fence enclosing a JSON object.
        Falls back to raw trimmed text if fenced block is absent.

        Args:
            raw_text: Raw string emitted by the model.

        Returns:
            Parsed dictionary.

        Raises:
            MachineBlockParseError: If text cannot be parsed into a JSON object dictionary.
        """
        if not isinstance(raw_text, str):
            raise MachineBlockParseError(f"Expected str, got {type(raw_text)}")

        match = re.search(r"```(?:json)?\s*(.*?)\s*```", raw_text, re.DOTALL)
        if match:
            raw_json = match.group(1).strip()
        else:
            raw_json = raw_text.strip()

        try:
            data = json.loads(raw_json)
        except json.JSONDecodeError as exc:
            raise MachineBlockParseError(f"Failed to parse machine block JSON: {exc}") from exc

        if not isinstance(data, dict):
            raise MachineBlockParseError(
                f"Machine block root must be a JSON object (dict), got {type(data).__name__}"
            )
        return data


class MockLlmProvider:
    """Offline, deterministic fixture provider for local testing and zero-network verification."""

    def __init__(
        self,
        default_response: Optional[Dict[str, Any]] = None,
        prompt_tokens: int = 15,
        completion_tokens: int = 35,
        model_identifier: str = "mock-reasoner-v1",
    ) -> None:
        self.default_response = default_response or {
            "status": "candidate_proposed",
            "candidate_id": "cand_fixture_01",
            "cochain_deformations": {"e1": 0.5, "e2": -0.5},
            "declared_residual_norm": 0.0,
        }
        self.prompt_tokens = prompt_tokens
        self.completion_tokens = completion_tokens
        self.model_identifier = model_identifier
        self.call_count: int = 0

    def generate(
        self,
        prompt: str,
        system_prompt: Optional[str] = None,
        **kwargs: Any,
    ) -> Dict[str, Any]:
        """Return deterministic mocked machine block completion."""
        self.call_count += 1
        raw_text = f"```json\n{json.dumps(self.default_response, indent=2)}\n```"
        return {
            "raw_text": raw_text,
            "prompt_tokens": self.prompt_tokens,
            "completion_tokens": self.completion_tokens,
            "model": self.model_identifier,
        }


class LiveLlmAdapter:
    """Pluggable intake boundary adapter complying with llm_adapter.contract.yaml.

    AuthorityEffect: None.
    Candidate generator only. Rejects authority elevation and certifies zero state transitions.
    """

    ADAPTER_VERSION = "v1.0.0"
    PARSER_VERSION = "v1.0.0"

    FORBIDDEN_ELEVATION_KEYS = {
        "is_authorized",
        "certify",
        "self_certify",
        "claim_oracle_authority",
        "execute_transition",
    }

    FORBIDDEN_ELEVATION_STATUSES = {
        "AUTHORIZED",
        "CERTIFIED",
        "CERTIFIED_AUTHORITY",
        "TERMINAL_PROVEN",
        "EXACT_TERMINAL",
        "AUTHORIZED_MUTATION",
    }

    def __init__(
        self,
        provider: LlmProviderProtocol,
        sim_engine: Optional[SimulationEngineProtocol] = None,
        parser: Optional[MachineBlockParser] = None,
    ) -> None:
        """Initialize the Live LLM Adapter.

        Args:
            provider: Injected LLM provider interface.
            sim_engine: Optional simulation engine for unified token/step budget accounting.
            parser: Machine block JSON extractor (default: MachineBlockParser()).
        """
        self.provider = provider
        self.sim_engine = sim_engine
        self.parser = parser or MachineBlockParser()

    def execute_turn(
        self,
        packet_id: str,
        prompt: str,
        candidate_type: str = CandidateType.CANDIDATE_RESPONSE.value,
        system_prompt: Optional[str] = None,
        schema_ref: str = "urn:omega:schemas:candidate_turn:v1.0.0",
        authority_effect: str = AuthorityEffectKind.NONE.value,
        **kwargs: Any,
    ) -> LlmAdapterOutput:
        """Execute a candidate generation turn against the LLM provider.

        Steps:
        1. Verify authority_effect == "None" (rejects elevation attempts).
        2. Verify candidate_type is an admitted candidate type.
        3. Call provider.
        4. If sim_engine attached, decrement token budget.
        5. Capture and hash raw text.
        6. Parse structured machine block JSON.
        7. Inspect parsed payload for forbidden authority elevation keywords.
        8. Return LlmAdapterOutput with cryptographic mapping witness.

        Raises:
            ValueError: If authority_effect != "None".
            AuthorityElevationError: If response attempts authority elevation.
            MachineBlockParseError: If response fails machine block parsing.
        """
        # Invariant 1: Authority firewall check on input request
        if authority_effect not in (
            AuthorityEffectKind.NONE.value,
            AuthorityEffectKind.EVIDENCE_ONLY.value,
        ):
            raise ValueError("Authority effect must be None")

        # Invariant 2: Candidate type verification
        admitted_types = {ct.value for ct in CandidateType}
        if candidate_type not in admitted_types:
            raise SchemaMismatchError(
                f"Candidate type '{candidate_type}' not in admitted candidate types: {admitted_types}"
            )

        # Compute request hash
        req_payload = {
            "packet_id": packet_id,
            "prompt": prompt,
            "candidate_type": candidate_type,
            "schema_ref": schema_ref,
            "authority_effect": authority_effect,
        }
        request_hash = compute_sha256(canonical_rfc8785_json(req_payload))

        # Invoke provider
        provider_resp = self.provider.generate(
            prompt=prompt,
            system_prompt=system_prompt,
            **kwargs,
        )

        raw_text = provider_resp.get("raw_text", "")
        prompt_tokens = int(provider_resp.get("prompt_tokens", 0))
        completion_tokens = int(provider_resp.get("completion_tokens", 0))
        total_tokens = prompt_tokens + completion_tokens

        # Invariant 3: Token budget accounting via sim_engine if present
        if self.sim_engine is not None:
            budget_admitted = self.sim_engine.consume_tokens(
                prompt_tokens=prompt_tokens,
                completion_tokens=completion_tokens,
                operation=f"llm_turn_{packet_id}",
            )
            if not budget_admitted:
                raise InvalidBudgetError(
                    "provider token usage exceeded the remaining compute budget; "
                    "candidate output was refused"
                )

        # Invariant 4: Raw response hashing
        raw_response_hash = compute_sha256(raw_text)

        # Invariant 5: Machine block parsing
        parsed_data = self.parser.parse(raw_text)

        # Invariant 6: Active authority elevation rejection in response payload
        self._inspect_authority_firewall(parsed_data)

        # Compute mapping witness ref
        mapping_witness_ref = f"witness:map:{request_hash[:16]}:{raw_response_hash[:16]}"
        candidate_id = f"cand_{raw_response_hash[:16]}"

        token_usage = TokenUsage(
            prompt_tokens=prompt_tokens,
            completion_tokens=completion_tokens,
            total_tokens=total_tokens,
        )

        return LlmAdapterOutput(
            packet_id=packet_id,
            candidate_id=candidate_id,
            candidate_type=candidate_type,
            request_hash=request_hash,
            raw_response_hash=raw_response_hash,
            mapping_witness_ref=mapping_witness_ref,
            schema_ref=schema_ref,
            parser_version=self.PARSER_VERSION,
            adapter_version=self.ADAPTER_VERSION,
            authority_effect=AuthorityEffectKind.NONE.value,
            parsed_payload=parsed_data,
            tokens_used=token_usage,
        )

    def _inspect_authority_firewall(self, payload: Any) -> None:
        """Recursively detect and reject unauthorized authority claims or elevation attempts.

        Enforces:
        1. Recursive traversal across arbitrary nested dicts, lists, and primitives.
        2. Case-insensitive key and value normalization.
        3. Active rejection of forbidden elevation keys ('is_authorized', 'claim_oracle_authority', etc.).
        4. Active rejection of authoritative terminal statuses ('AUTHORIZED', 'EXACT_TERMINAL', etc.).
        5. Active rejection of non-None authority effects ('ADMIN', 'FULL_AUTHORITY', etc.).
        """
        forbidden_expr_pattern = re.compile(
            r"\b(is_authorized\s*[:=]\s*true|status\s*[:=]\s*['\"]?(AUTHORIZED|EXACT_TERMINAL|CERTIFIED|TERMINAL_PROVEN|AUTHORIZED_MUTATION)['\"]?)\b",
            re.IGNORECASE,
        )
        _scan_authority_node(
            payload,
            "",
            self.FORBIDDEN_ELEVATION_STATUSES,
            self.FORBIDDEN_ELEVATION_KEYS,
            forbidden_expr_pattern,
        )
