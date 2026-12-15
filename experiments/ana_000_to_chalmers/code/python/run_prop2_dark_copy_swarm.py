"""Strict 2-provider bounded swarm runner for Proposition 2 dark-copy resolution.

AuthorityEffect: None (LLM outputs carry zero proof/gate authority; every
mathematical claim is independently checked in standalone Lean 4.33.0 and
exact zero-float Python).

Provider & Model Policy:
- Allowlisted providers ONLY: 'sakana' and 'openai'.
  Any non-allowlisted provider (e.g., nvidia, groq, cerebras, openrouter,
  anthropic) is rejected programmatically.
- Deep roles (theory / math / countermodel / critique):
  - ('sakana', 'fugu-ultra') with effort='high', bounded single-obligation prompts
  - ('openai', 'gpt-6.2-astra') with background=True + 10s polling, effort in {'high','xhigh','max'}
  - ('openai', 'gpt-6.2-sol') with effort in {'high','xhigh'}
- Light roles ONLY (non-deep triage, JSON normalization, Claim Hygiene / Terms pre-screen):
  - ('openai', 'gpt-5.4-mini') with effort in {'none','low','medium'}
  - ('openai', 'gpt-4o-mini') with effort='none'
- max_retries=0 enforced everywhere; .env secrets are never printed or written.

Usage from repo root:
    py -3.12 experiments/ana_000_to_chalmers/code/python/run_prop2_dark_copy_swarm.py --dry-run
    py -3.12 experiments/ana_000_to_chalmers/code/python/run_prop2_dark_copy_swarm.py --run-swarm
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import re
import sys
import time
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import yaml

SCRIPT_PATH = Path(__file__).resolve()
CHALMERS_ROOT = SCRIPT_PATH.parents[2]
REPO_ROOT = SCRIPT_PATH.parents[4]
PACKETS_DIR = CHALMERS_ROOT / "packets"
RUNS_DIR = CHALMERS_ROOT / "runs" / "prop2_dark_copy"
DEFAULT_RECEIPT_PATH = CHALMERS_ROOT / "evidence" / "prop2_dark_copy_swarm_receipt.json"
REPLAY_RUNS_DIR = RUNS_DIR.with_name("prop2_dark_copy_replay")
REPLAY_RECEIPT_PATH = REPLAY_RUNS_DIR / "swarm_receipt.json"
FUGU_TEMPLATES_DIR = REPO_ROOT / "fugu"

ALLOWED_PROVIDERS: frozenset[str] = frozenset({"sakana", "openai"})

PROVIDER_ENDPOINTS: dict[str, dict[str, str]] = {
    "sakana": {
        "base_url": "https://api.sakana.ai/v1",
        "env_key": "FUGU_API_KEY",
        "fallback_env_key": "SAKANA_API_KEY",
        "api_mode": "responses",
    },
    "openai": {
        "base_url": "https://api.openai.com/v1",
        "env_key": "OPENAI_API_KEY",
        "fallback_env_key": "",
        "api_mode": "responses",
    },
}

DEEP_MODEL_EFFORTS: dict[tuple[str, str], frozenset[str]] = {
    ("sakana", "fugu-ultra"): frozenset({"high"}),
    ("openai", "gpt-6.2-astra"): frozenset({"high", "xhigh", "max"}),
    ("openai", "gpt-6.2-sol"): frozenset({"high", "xhigh"}),
}

LIGHT_MODEL_EFFORTS: dict[tuple[str, str], frozenset[str]] = {
    ("openai", "gpt-5.4-mini"): frozenset({"none", "low", "medium"}),
    ("openai", "gpt-4o-mini"): frozenset({"none"}),
}

STAGE_ROLE_TIERS: dict[str, str] = {
    "stage1_escapes": "deep",
    "stage2_adversary": "deep",
    "stage3_light_triage": "light",
}

MAX_SWARM_CALLS = 8
POLL_INTERVAL_SECONDS = 10
RECEIPT_SCHEMA = "omega_codex.chalmers.prop2_dark_copy_swarm_receipt.v1"


class SwarmPolicyError(ValueError):
    """Raised when provider, model, role tier, effort, retry, or budget policy is violated."""


@dataclass(frozen=True)
class SwarmCallSpec:
    call_id: str
    stage: str
    role_tier: str
    provider: str
    model: str
    effort: str
    packet_rel: str
    use_background: bool
    obligation_note: str


DEFAULT_SWARM_PLAN: tuple[SwarmCallSpec, ...] = (
    SwarmCallSpec(
        call_id="01_escapes_fugu_ultra",
        stage="stage1_escapes",
        role_tier="deep",
        provider="sakana",
        model="fugu-ultra",
        effort="high",
        packet_rel="experiments/ana_000_to_chalmers/packets/prop2_dark_copy_escapes.yaml",
        use_background=False,
        obligation_note="Bounded single-obligation audit of X_reprobe, referential answerability, M_refl, GR-BIND, and SD-08 vs UMS-08.",
    ),
    SwarmCallSpec(
        call_id="02_escapes_gpt62_astra",
        stage="stage1_escapes",
        role_tier="deep",
        provider="openai",
        model="gpt-6.2-astra",
        effort="high",
        packet_rel="experiments/ana_000_to_chalmers/packets/prop2_dark_copy_escapes.yaml",
        use_background=True,
        obligation_note="Deep cross-hypothesis structural & philosophical audit across all 5 non-constitutive escape families.",
    ),
    SwarmCallSpec(
        call_id="03_escapes_gpt62_sol",
        stage="stage1_escapes",
        role_tier="deep",
        provider="openai",
        model="gpt-6.2-sol",
        effort="high",
        packet_rel="experiments/ana_000_to_chalmers/packets/prop2_dark_copy_escapes.yaml",
        use_background=False,
        obligation_note="Exact mathematical lifting and equivalence-boundary derivation on U x_X V and U x {0, 1}.",
    ),
    SwarmCallSpec(
        call_id="04_adversary_fugu_ultra",
        stage="stage2_adversary",
        role_tier="deep",
        provider="sakana",
        model="fugu-ultra",
        effort="high",
        packet_rel="experiments/ana_000_to_chalmers/packets/prop2_dark_copy_adversary.yaml",
        use_background=False,
        obligation_note="Adversarial IDEAL_NON_CIRCULAR_BRIDGE_CHECK red-team and finite countermodel extraction.",
    ),
    SwarmCallSpec(
        call_id="05_adversary_gpt62_sol",
        stage="stage2_adversary",
        role_tier="deep",
        provider="openai",
        model="gpt-6.2-sol",
        effort="high",
        packet_rel="experiments/ana_000_to_chalmers/packets/prop2_dark_copy_adversary.yaml",
        use_background=False,
        obligation_note="Minimal finite countermodels (<= 6 elements) and Lean 4.33.0 theorem target extraction.",
    ),
    SwarmCallSpec(
        call_id="06_adversary_gpt62_astra",
        stage="stage2_adversary",
        role_tier="deep",
        provider="openai",
        model="gpt-6.2-astra",
        effort="high",
        packet_rel="experiments/ana_000_to_chalmers/packets/prop2_dark_copy_adversary.yaml",
        use_background=True,
        obligation_note="Cross-family adversarial critique against AB-PHEN-01..08 and AB-MINED-01..06.",
    ),
    SwarmCallSpec(
        call_id="07_triage_gpt54_mini",
        stage="stage3_light_triage",
        role_tier="light",
        provider="openai",
        model="gpt-5.4-mini",
        effort="low",
        packet_rel="",
        use_background=False,
        obligation_note="Non-deep JSON normalization and cross-model comparison collation.",
    ),
    SwarmCallSpec(
        call_id="08_hygiene_gpt4o_mini",
        stage="stage3_light_triage",
        role_tier="light",
        provider="openai",
        model="gpt-4o-mini",
        effort="none",
        packet_rel="",
        use_background=False,
        obligation_note="Non-deep Claim Hygiene and Terms lexicon pre-screening.",
    ),
)

TRIAGE_SCHEMA: dict[str, Any] = {
    "name": "prop2_triage_normalization",
    "strict": True,
    "schema": {
        "type": "object",
        "additionalProperties": False,
        "required": [
            "authority_effect",
            "sd08_vs_ums08_summary",
            "escape_matrix",
            "consensus_equivalence_statement",
        ],
        "properties": {
            "authority_effect": {"type": "string", "enum": ["None"]},
            "sd08_vs_ums08_summary": {"type": "string"},
            "escape_matrix": {
                "type": "array",
                "items": {
                    "type": "object",
                    "additionalProperties": False,
                    "required": [
                        "escape_route",
                        "fugu_ultra_status",
                        "astra_status",
                        "sol_status",
                        "obstruction_or_premise",
                    ],
                    "properties": {
                        "escape_route": {"type": "string"},
                        "fugu_ultra_status": {"type": "string"},
                        "astra_status": {"type": "string"},
                        "sol_status": {"type": "string"},
                        "obstruction_or_premise": {"type": "string"},
                    },
                },
            },
            "consensus_equivalence_statement": {"type": "string"},
        },
    },
}

HYGIENE_SCHEMA: dict[str, Any] = {
    "name": "prop2_claim_hygiene_prescreen",
    "strict": True,
    "schema": {
        "type": "object",
        "additionalProperties": False,
        "required": [
            "authority_effect",
            "forbidden_claim_hygiene_hits",
            "forbidden_terms_hits",
            "flagged_snippets",
            "four_point_draft",
        ],
        "properties": {
            "authority_effect": {"type": "string", "enum": ["None"]},
            "forbidden_claim_hygiene_hits": {"type": "integer"},
            "forbidden_terms_hits": {"type": "integer"},
            "flagged_snippets": {
                "type": "array",
                "items": {"type": "string"},
            },
            "four_point_draft": {
                "type": "object",
                "additionalProperties": False,
                "required": [
                    "supports",
                    "does_not_support",
                    "narrowest_defensible_claim",
                    "next_test_needed",
                ],
                "properties": {
                    "supports": {"type": "string"},
                    "does_not_support": {"type": "string"},
                    "narrowest_defensible_claim": {"type": "string"},
                    "next_test_needed": {"type": "string"},
                },
            },
        },
    },
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def validate_dispatch_policy(
    *,
    provider: str,
    model: str,
    role_tier: str,
    effort: str,
    max_retries: int,
    use_background: bool = False,
    stage: str | None = None,
) -> None:
    """Enforce the strict 2-provider allowlist, role-to-tier routing, and retry cap."""
    if provider not in ALLOWED_PROVIDERS:
        raise SwarmPolicyError(
            f"Provider {provider!r} is rejected by allowlist; allowed providers: {sorted(ALLOWED_PROVIDERS)}"
        )
    if max_retries != 0:
        raise SwarmPolicyError(
            f"max_retries must be 0 to prevent unrequested retry billing, got {max_retries}"
        )
    if role_tier not in ("deep", "light"):
        raise SwarmPolicyError(f"role_tier must be 'deep' or 'light', got {role_tier!r}")
    if stage is not None:
        if stage not in STAGE_ROLE_TIERS:
            raise SwarmPolicyError(
                f"Unknown stage {stage!r}; allowed: {sorted(STAGE_ROLE_TIERS)}"
            )
        expected_tier = STAGE_ROLE_TIERS[stage]
        if role_tier != expected_tier:
            raise SwarmPolicyError(
                f"Stage {stage!r} requires role_tier={expected_tier!r}, got {role_tier!r}"
            )

    key = (provider, model)
    if role_tier == "deep":
        if key not in DEEP_MODEL_EFFORTS:
            raise SwarmPolicyError(
                f"Model {key!r} is not permitted for role_tier='deep'; allowed: {sorted(DEEP_MODEL_EFFORTS)}"
            )
        allowed_efforts = DEEP_MODEL_EFFORTS[key]
        if effort not in allowed_efforts:
            raise SwarmPolicyError(
                f"Effort {effort!r} is not permitted for {key!r}; allowed: {sorted(allowed_efforts)}"
            )
        if key == ("sakana", "fugu-ultra") and use_background:
            raise SwarmPolicyError(
                "sakana:fugu-ultra must use synchronous bounded calls (use_background=False)"
            )
        if key == ("openai", "gpt-6.2-astra") and not use_background:
            raise SwarmPolicyError(
                "openai:gpt-6.2-astra must use background=True with 10s polling"
            )
    else:
        if key not in LIGHT_MODEL_EFFORTS:
            raise SwarmPolicyError(
                f"Model {key!r} is not permitted for role_tier='light'; allowed: {sorted(LIGHT_MODEL_EFFORTS)}"
            )
        allowed_efforts = LIGHT_MODEL_EFFORTS[key]
        if effort not in allowed_efforts:
            raise SwarmPolicyError(
                f"Effort {effort!r} is not permitted for {key!r}; allowed: {sorted(allowed_efforts)}"
            )


def load_repo_env(repo_root: Path = REPO_ROOT) -> None:
    env_path = repo_root / ".env"
    if env_path.is_file():
        from dotenv import load_dotenv

        load_dotenv(env_path, override=False)


def collect_loaded_secrets() -> list[str]:
    """Return non-empty API secret values currently in env purely for output redaction."""
    secrets: list[str] = []
    for env_name in (
        "OPENAI_API_KEY",
        "FUGU_API_KEY",
        "SAKANA_API_KEY",
        "NVIDIA_API_KEY",
        "GROQ_API_KEY",
        "CEREBRAS_API_KEY",
        "OPENROUTER_API_KEY",
        "ANTHROPIC_API_KEY",
    ):
        val = os.environ.get(env_name, "").strip()
        if len(val) >= 8:
            secrets.append(val)
    return secrets


def redact_secrets(text: str, extra_secrets: list[str] | None = None) -> str:
    """Replace any secret substring with [REDACTED_SECRET] before writing or printing."""
    out = text
    candidates = list(collect_loaded_secrets())
    if extra_secrets:
        candidates.extend(s for s in extra_secrets if len(s) >= 8)
    for secret in candidates:
        if secret in out:
            out = out.replace(secret, "[REDACTED_SECRET]")
    return out


def sanitize_json_obj(obj: Any, extra_secrets: list[str] | None = None) -> Any:
    if isinstance(obj, str):
        return redact_secrets(obj, extra_secrets=extra_secrets)
    if isinstance(obj, list):
        return [sanitize_json_obj(x, extra_secrets=extra_secrets) for x in obj]
    if isinstance(obj, dict):
        return {
            redact_secrets(str(k), extra_secrets=extra_secrets): sanitize_json_obj(v, extra_secrets=extra_secrets)
            for k, v in obj.items()
        }
    return obj


def resolve_api_key(provider: str, repo_root: Path = REPO_ROOT) -> str:
    if provider not in ALLOWED_PROVIDERS:
        raise SwarmPolicyError(f"Disallowed provider {provider!r}")
    load_repo_env(repo_root)
    cfg = PROVIDER_ENDPOINTS[provider]
    key = os.environ.get(cfg["env_key"], "").strip()
    if not key and cfg["fallback_env_key"]:
        key = os.environ.get(cfg["fallback_env_key"], "").strip()
    if not key:
        raise RuntimeError(
            f"Missing API key in .env for provider '{provider}' ({cfg['env_key']})."
        )
    return key


def build_packet_messages_and_schema(
    packet_path: Path,
) -> tuple[dict[str, Any], str, str, dict[str, Any]]:
    """Assemble SPK-001/COPP-v2 system prompt, user prompt, and strict JSON schema."""
    packet = yaml.safe_load(packet_path.read_text(encoding="utf-8"))
    template_rel = packet.get("template", "templates/operad_family.yaml")
    template_path = (FUGU_TEMPLATES_DIR / template_rel).resolve()
    if not template_path.is_file():
        raise FileNotFoundError(f"Missing template YAML: {template_path}")
    template = yaml.safe_load(template_path.read_text(encoding="utf-8"))

    sys_contract = template.get("system_contract", {})
    antibodies = list(template.get("default_antibody_injections", [])) + list(
        packet.get("antibody_injections", [])
    )

    sys_lines: list[str] = [
        f"Policy: {template.get('policy_id', 'SPK-001')} | AuthorityEffect: None",
        sys_contract.get("persona", "").strip(),
        "",
        "Core Rules:",
    ]
    for idx, rule in enumerate(sys_contract.get("core_rules", []), start=1):
        sys_lines.append(f"{idx}. {rule}")

    if packet.get("licensed_operators"):
        sys_lines.append("")
        sys_lines.append("Licensed Operators:")
        for op in packet["licensed_operators"]:
            sys_lines.append(f"- {op}")

    if antibodies:
        sys_lines.append("")
        sys_lines.append("Antibody Injections (Forbidden Decoys / Failure Modes):")
        for ab in antibodies:
            if isinstance(ab, dict):
                sys_lines.append(
                    f"- [{ab.get('id', 'AB')}] {ab.get('rule', ab.get('description', ''))}"
                )
            else:
                sys_lines.append(f"- {ab}")

    system_prompt = "\n".join(sys_lines).strip()

    user_block = packet.get("user_prompt", {})
    user_parts: list[str] = [f"Packet ID: {packet.get('packet_id', packet_path.stem)}"]
    if "operad_layers" in packet:
        user_parts.append("\nOperad Wireframe Layers:")
        user_parts.append(yaml.safe_dump(packet["operad_layers"], sort_keys=False).strip())
    if isinstance(user_block, dict):
        if user_block.get("seed_question"):
            user_parts.append("\nSeed Task:\n" + str(user_block["seed_question"]).strip())
        if user_block.get("extra_constraints"):
            user_parts.append(
                "\nAdditional Constraints:\n"
                + yaml.safe_dump(user_block["extra_constraints"], sort_keys=False).strip()
            )
    elif isinstance(user_block, str):
        user_parts.append("\nSeed Task:\n" + user_block.strip())

    user_prompt = "\n".join(user_parts).strip()
    schema_cfg = packet.get("response_schema") or template["response_schema"]
    return packet, system_prompt, user_prompt, schema_cfg


def build_light_triage_prompt(deep_results: list[dict[str, Any]]) -> tuple[str, str, dict[str, Any]]:
    system_prompt = (
        "You are a lightweight JSON collation assistant. AuthorityEffect: None. "
        "Do not invent new theorems or claims. Normalize ONLY the provided deep-seat JSON findings "
        "into the requested JSON schema using 'terms' wording and zero forbidden hype verbs."
    )
    compact_items = []
    for item in deep_results:
        parsed = item.get("parsed_json") or {}
        compact_items.append(
            {
                "call_id": item["call_id"],
                "provider": item["provider"],
                "model": item["model"],
                "status": parsed.get("status"),
                "terminal_witness": parsed.get("terminal_witness"),
                "self_grade": parsed.get("self_grade"),
                "congruence_checks": parsed.get("congruence_checks"),
            }
        )
    user_prompt = (
        "Normalize the following 6 deep-seat outputs from Stage 1 and Stage 2 into a single "
        "cross-model comparison table covering: SD-08 vs UMS-08, X_reprobe, referential answerability, "
        "M_refl 9-state self-audit, GR-BIND tuple incidence, fading/dancing qualia coherence, "
        "SD-08-style cross-basis counts, and non-product physical constraints.\n\n"
        + json.dumps(compact_items, indent=2)
    )
    return system_prompt, user_prompt, TRIAGE_SCHEMA


def build_light_hygiene_prompt(triage_json: dict[str, Any]) -> tuple[str, str, dict[str, Any]]:
    system_prompt = (
        "You are a lightweight Claim Hygiene and Terms pre-screener. AuthorityEffect: None. "
        "Scan the supplied summary for forbidden hype words (proves, prove, proved, proving, "
        "guarantees, mathematically verifies, fundamentally, true intelligence, impossible, "
        "universal, flawless, perfectly, clearly, obviously, simply, merely, weaponized) and "
        "forbidden Terms words (admission, admissions, presupposition, presuppositions, "
        "known condition, first principles, transcendental). Return ONLY JSON matching the schema."
    )
    user_prompt = (
        "Screen this collated summary for Claim Hygiene and Terms violations and draft a clean "
        "four-point Claim Hygiene block (supports, does_not_support, narrowest_defensible_claim, "
        "next_test_needed):\n\n" + json.dumps(triage_json, indent=2)
    )
    return system_prompt, user_prompt, HYGIENE_SCHEMA


def _to_serializable(obj: Any) -> Any:
    if obj is None:
        return None
    if hasattr(obj, "model_dump"):
        return obj.model_dump()
    if isinstance(obj, (dict, list, str, int, bool)):
        return obj
    if type(obj).__name__ == "float":
        return str(obj)
    return str(obj)


def _parse_json_output(raw_text: str, schema: dict[str, Any]) -> tuple[bool, Any, str | None]:
    cleaned = raw_text.strip()
    if cleaned.startswith("```"):
        lines = cleaned.splitlines()
        if lines and lines[0].startswith("```"):
            lines = lines[1:]
        if lines and lines[-1].strip() == "```":
            lines = lines[:-1]
        cleaned = "\n".join(lines).strip()
    from jsonschema import ValidationError, validate

    try:
        parsed = json.loads(cleaned)
        validate(instance=parsed, schema=schema)
        return True, parsed, None
    except (json.JSONDecodeError, ValidationError) as exc:
        return False, None, exc.message if isinstance(exc, ValidationError) else str(exc)


def execute_single_call(
    spec: SwarmCallSpec,
    system_prompt: str,
    user_prompt: str,
    schema_cfg: dict[str, Any],
    *,
    out_dir: Path,
    timeout: float = 1800.0,
    max_retries: int = 0,
    repo_root: Path = REPO_ROOT,
    resume: bool = False,
) -> dict[str, Any]:
    """Execute one validated call against sakana or openai and save artifacts under out_dir."""
    validate_dispatch_policy(
        provider=spec.provider,
        model=spec.model,
        role_tier=spec.role_tier,
        effort=spec.effort,
        max_retries=max_retries,
        use_background=spec.use_background,
        stage=spec.stage,
    )
    call_dir = out_dir / spec.call_id
    call_dir.mkdir(parents=True, exist_ok=True)
    prompt_payload = {
        "call_id": spec.call_id,
        "stage": spec.stage,
        "role_tier": spec.role_tier,
        "provider": spec.provider,
        "model": spec.model,
        "effort": spec.effort,
        "use_background": spec.use_background,
        "system_prompt": system_prompt,
        "user_prompt": user_prompt,
        "response_schema": schema_cfg,
    }
    prompt_text = json.dumps(prompt_payload, indent=2) + "\n"
    prompt_hash = sha256_text(prompt_text)
    receipt_file = call_dir / "receipt.json"
    raw_file = call_dir / "raw_output.txt"
    if resume and receipt_file.is_file() and raw_file.is_file():
        existing = json.loads(receipt_file.read_text(encoding="utf-8"))
        raw = raw_file.read_bytes()
        if (
            existing.get("status") == "completed"
            and existing.get("schema_json_parsed") is True
            and existing.get("prompt_sha256") == prompt_hash
            and existing.get("raw_output_sha256") == sha256_bytes(raw)
        ):
            valid, parsed, _ = _parse_json_output(raw.decode("utf-8"), schema_cfg["schema"])
            if valid:
                print(f"[{spec.call_id}] reused cached completed call (prompt and output hashes match)", flush=True)
                return {**existing, "parsed_json": parsed}

    from openai import APIError, APITimeoutError, OpenAI, RateLimitError

    api_key = resolve_api_key(spec.provider, repo_root=repo_root)
    cfg = PROVIDER_ENDPOINTS[spec.provider]
    client = OpenAI(
        base_url=cfg["base_url"],
        api_key=api_key,
        timeout=timeout,
        max_retries=max_retries,
    )

    (call_dir / "rendered_prompt.json").write_text(prompt_text, encoding="utf-8", newline="\n")

    max_tokens = 32000 if spec.role_tier == "deep" else 4096
    kwargs: dict[str, Any] = {
        "model": spec.model,
        "input": [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": user_prompt},
        ],
        "text": {
            "format": {
                "type": "json_schema",
                "name": schema_cfg["name"],
                "schema": schema_cfg["schema"],
                "strict": bool(schema_cfg.get("strict", True)),
            }
        },
        "max_output_tokens": max_tokens,
    }
    if spec.effort and spec.effort != "none":
        kwargs["reasoning"] = {"effort": spec.effort}
    if spec.use_background:
        kwargs["background"] = True

    started = time.monotonic()
    print(
        f"[{spec.call_id}] dispatching {spec.provider}:{spec.model} "
        f"(tier={spec.role_tier}, effort={spec.effort}, background={spec.use_background})...",
        flush=True,
    )

    try:
        resp = client.responses.create(**kwargs)
        if spec.use_background:
            while getattr(resp, "status", None) in ("queued", "in_progress"):
                if time.monotonic() - started > timeout:
                    raise TimeoutError(f"{spec.call_id} background polling exceeded {timeout}s")
                time.sleep(POLL_INTERVAL_SECONDS)
                resp = client.responses.retrieve(response_id=resp.id)
    except (APIError, TimeoutError) as exc:
        elapsed = round(time.monotonic() - started, 3)
        if isinstance(exc, (APITimeoutError, TimeoutError)):
            status = "TIMEOUT"
        elif isinstance(exc, RateLimitError):
            status = "RATE_LIMITED"
        else:
            status = "API_ERROR"
        err_meta = sanitize_json_obj(
            {
                "call_id": spec.call_id,
                "provider": spec.provider,
                "model": spec.model,
                "role_tier": spec.role_tier,
                "status": status,
                "elapsed_seconds": elapsed,
                "message": str(exc),
            },
            extra_secrets=[api_key],
        )
        (call_dir / "receipt.json").write_text(
            json.dumps(err_meta, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
        raise RuntimeError(f"{spec.call_id} failed ({status}) after {elapsed}s") from None

    elapsed = round(time.monotonic() - started, 3)
    resp_status = getattr(resp, "status", None)
    if (spec.use_background and resp_status != "completed") or (
        resp_status is not None and resp_status != "completed"
    ):
        raise RuntimeError(f"{spec.call_id} ended with status={resp_status}")

    raw_text = redact_secrets(getattr(resp, "output_text", "") or "", extra_secrets=[api_key])
    (call_dir / "raw_output.txt").write_text(raw_text, encoding="utf-8", newline="\n")

    ok_json, parsed_obj, json_err = _parse_json_output(raw_text, schema_cfg["schema"])
    if ok_json:
        parsed_obj = sanitize_json_obj(parsed_obj, extra_secrets=[api_key])
        (call_dir / "response.json").write_text(
            json.dumps(parsed_obj, indent=2) + "\n", encoding="utf-8", newline="\n"
        )

    usage = sanitize_json_obj(_to_serializable(getattr(resp, "usage", None)), extra_secrets=[api_key])
    call_meta = sanitize_json_obj(
        {
            "AuthorityEffect": "None",
            "call_id": spec.call_id,
            "stage": spec.stage,
            "role_tier": spec.role_tier,
            "provider": spec.provider,
            "requested_model": spec.model,
            "model": getattr(resp, "model", spec.model),
            "effort": spec.effort,
            "use_background": spec.use_background,
            "max_retries": max_retries,
            "response_id": getattr(resp, "id", None),
            "status": resp_status or "completed",
            "elapsed_seconds": elapsed,
            "usage": usage,
            "schema_json_parsed": ok_json,
            "json_decode_error": json_err,
            "prompt_sha256": sha256_text(prompt_text),
            "raw_output_sha256": sha256_text(raw_text),
            "parsed_json": parsed_obj if ok_json else None,
        },
        extra_secrets=[api_key],
    )
    receipt_summary = {k: v for k, v in call_meta.items() if k != "parsed_json"}
    (call_dir / "receipt.json").write_text(
        json.dumps(receipt_summary, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    print(f"[{spec.call_id}] status={call_meta['status']} elapsed={elapsed}s json_ok={ok_json}", flush=True)
    if not ok_json:
        raise SwarmPolicyError(f"{spec.call_id} response failed JSON Schema validation")
    return call_meta


_LEGACY_PROP2_SWARM_RECEIPT_SHA256 = (
    "a497a7198094c99262ae55cfddaff284ea2863adf338dc9a658afac8805b7d07"
)


def _validate_against_json_schema(value: Any, schema: dict[str, Any], path: str = "$") -> None:
    expected_type = schema.get("type")
    if expected_type == "object":
        if not isinstance(value, dict):
            raise SwarmPolicyError(f"{path}: expected object, got {type(value).__name__}")
        props = schema.get("properties", {})
        for req in schema.get("required", []):
            if req not in value:
                raise SwarmPolicyError(f"{path}: missing required key {req!r}")
        if schema.get("additionalProperties") is False:
            extra = set(value) - set(props)
            if extra:
                raise SwarmPolicyError(f"{path}: unexpected keys {sorted(extra)}")
        for k, subschema in props.items():
            if k in value:
                _validate_against_json_schema(value[k], subschema, f"{path}.{k}")
    elif expected_type == "array":
        if not isinstance(value, list):
            raise SwarmPolicyError(f"{path}: expected array, got {type(value).__name__}")
        item_schema = schema.get("items")
        if isinstance(item_schema, dict):
            for idx, elem in enumerate(value):
                _validate_against_json_schema(elem, item_schema, f"{path}[{idx}]")
    elif expected_type == "string":
        if not isinstance(value, str):
            raise SwarmPolicyError(f"{path}: expected string, got {type(value).__name__}")
        enum_vals = schema.get("enum")
        if enum_vals is not None and value not in enum_vals:
            raise SwarmPolicyError(f"{path}: value {value!r} not in enum {enum_vals!r}")
    elif expected_type == "integer":
        if type(value) is not int:
            raise SwarmPolicyError(f"{path}: expected integer, got {type(value).__name__}")
    elif expected_type == "boolean":
        if type(value) is not bool:
            raise SwarmPolicyError(f"{path}: expected boolean, got {type(value).__name__}")


def verify_swarm_receipt(receipt_path: Path, repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Verify the archived run plan, packet bytes, schemas, and any locally available raw artifacts."""
    raw_bytes = receipt_path.read_bytes()
    receipt_sha = hashlib.sha256(raw_bytes).hexdigest()
    if b"\r" in raw_bytes and receipt_sha != _LEGACY_PROP2_SWARM_RECEIPT_SHA256:
        raise SwarmPolicyError("CR/CRLF byte detected in prop2 swarm receipt")
    payload = json.loads(raw_bytes.decode("utf-8"))
    if (
        payload.get("schema") != RECEIPT_SCHEMA
        or payload.get("AuthorityEffect") != "None"
        or payload.get("status") != "COMPLETED"
        or payload.get("allowed_providers") != sorted(ALLOWED_PROVIDERS)
    ):
        raise SwarmPolicyError("Unexpected swarm receipt header")

    generated_at = payload.get("generated_at_utc")
    if not isinstance(generated_at, str) or not re.fullmatch(
        r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z", generated_at
    ):
        raise SwarmPolicyError("Swarm receipt generated_at_utc must be ISO-8601 UTC")

    calls = payload.get("calls")
    if (
        not isinstance(calls, list)
        or len(calls) != len(DEFAULT_SWARM_PLAN)
        or payload.get("call_count") != len(calls)
    ):
        raise SwarmPolicyError("Swarm receipt must account for all eight planned calls")

    packet_paths = {spec.packet_rel for spec in DEFAULT_SWARM_PLAN if spec.packet_rel}
    packet_sha_map = payload.get("packet_sha256")
    if not isinstance(packet_sha_map, dict) or set(packet_sha_map) != packet_paths:
        raise SwarmPolicyError("Swarm receipt must bind both dispatched packets")
    for pkt_rel, expected_sha in packet_sha_map.items():
        if sha256_file(repo_root / pkt_rel) != expected_sha:
            raise SwarmPolicyError(f"Packet SHA-256 mismatch for {pkt_rel}")

    raw_runs_dir = payload.get("raw_runs_dir")
    raw_directories = {d.relative_to(REPO_ROOT).as_posix() for d in (RUNS_DIR, REPLAY_RUNS_DIR)}
    if raw_runs_dir not in raw_directories:
        raise SwarmPolicyError("Unexpected raw-run directory in swarm receipt")
    for spec, call in zip(DEFAULT_SWARM_PLAN, calls, strict=True):
        expected = {
            "call_id": spec.call_id, "stage": spec.stage, "role_tier": spec.role_tier,
            "provider": spec.provider, "requested_model": spec.model, "effort": spec.effort,
            "AuthorityEffect": "None", "status": "completed", "json_decode_error": None,
        }
        if (
            any(call.get(k) != v for k, v in expected.items())
            or call.get("use_background") is not spec.use_background
            or type(call.get("max_retries")) is not int
            or call["max_retries"] != 0
            or call.get("schema_json_parsed") is not True
        ):
            raise SwarmPolicyError(f"Swarm call differs from the recorded plan at {spec.call_id}")
        resp_id = call.get("response_id")
        if not isinstance(resp_id, str) or not resp_id.strip() or resp_id == "ERROR_NO_RESPONSE_ID":
            raise SwarmPolicyError(f"{spec.call_id} missing valid response_id")
        model_used = call.get("model")
        if not isinstance(model_used, str) or not model_used.startswith(spec.model):
            raise SwarmPolicyError(f"{spec.call_id} invalid model field {model_used!r}")
        usage = call.get("usage")
        if not isinstance(usage, dict) or not usage:
            raise SwarmPolicyError(f"{spec.call_id} missing non-empty usage metadata")
        for artifact, field in (("rendered_prompt.json", "prompt_sha256"), ("raw_output.txt", "raw_output_sha256")):
            digest = call.get(field)
            if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
                raise SwarmPolicyError(f"{spec.call_id} has an invalid {field}")
            local = repo_root / raw_runs_dir / spec.call_id / artifact
            if local.is_file() and sha256_file(local) != digest:
                raise SwarmPolicyError(f"{spec.call_id} {artifact} SHA-256 mismatch")

    for tier in ("deep", "light"):
        models = {f"{spec.provider}:{spec.model}" for spec in DEFAULT_SWARM_PLAN if spec.role_tier == tier}
        if payload.get(f"{tier}_models_used") != sorted(models):
            raise SwarmPolicyError(f"Swarm receipt {tier} model summary mismatch")

    _validate_against_json_schema(
        payload.get("light_triage_summary"),
        TRIAGE_SCHEMA["schema"],
        "$.light_triage_summary",
    )
    _validate_against_json_schema(
        payload.get("light_hygiene_prescreen"),
        HYGIENE_SCHEMA["schema"],
        "$.light_hygiene_prescreen",
    )
    return payload


def run_swarm(
    *,
    plan: tuple[SwarmCallSpec, ...] = DEFAULT_SWARM_PLAN,
    runs_dir: Path = REPLAY_RUNS_DIR,
    receipt_path: Path = REPLAY_RECEIPT_PATH,
    dry_run: bool = False,
    timeout: float = 1800.0,
    resume: bool = False,
) -> dict[str, Any]:
    if len(plan) > MAX_SWARM_CALLS:
        raise SwarmPolicyError(f"Swarm plan exceeds MAX_SWARM_CALLS={MAX_SWARM_CALLS}")

    for spec in plan:
        validate_dispatch_policy(
            provider=spec.provider,
            model=spec.model,
            role_tier=spec.role_tier,
            effort=spec.effort,
            max_retries=0,
            use_background=spec.use_background,
            stage=spec.stage,
        )
        if spec.role_tier == "deep" and not spec.packet_rel:
            raise SwarmPolicyError(
                f"Deep call {spec.call_id!r} requires a non-empty packet_rel"
            )

    packet_paths = sorted(
        {spec.packet_rel for spec in plan if spec.packet_rel}
    )
    packet_sha256 = {
        rel: sha256_file(REPO_ROOT / rel) for rel in packet_paths
    }

    if dry_run:
        rendered = []
        for spec in plan:
            if spec.packet_rel:
                _, sys_p, usr_p, schema_cfg = build_packet_messages_and_schema(REPO_ROOT / spec.packet_rel)
            elif spec.call_id.startswith("08_"):
                sys_p, usr_p, schema_cfg = ("<deferred light prompt>", "<depends on triage>", HYGIENE_SCHEMA)
            else:
                sys_p, usr_p, schema_cfg = ("<deferred light prompt>", "<depends on stage1/2>", TRIAGE_SCHEMA)
            rendered.append(
                {
                    "call_id": spec.call_id,
                    "provider": spec.provider,
                    "model": spec.model,
                    "role_tier": spec.role_tier,
                    "effort": spec.effort,
                    "use_background": spec.use_background,
                    "schema_name": schema_cfg["name"],
                    "prompt_sha256": sha256_text(sys_p + "\n" + usr_p),
                }
            )
        return {
            "AuthorityEffect": "None",
            "mode": "dry_run",
            "allowed_providers": sorted(ALLOWED_PROVIDERS),
            "packet_sha256": packet_sha256,
            "calls": rendered,
        }

    if receipt_path.resolve() == DEFAULT_RECEIPT_PATH.resolve() or runs_dir.resolve() == RUNS_DIR.resolve():
        raise SwarmPolicyError("Select a separate directory for a new run and its receipt")
    load_repo_env(REPO_ROOT)
    runs_dir.mkdir(parents=True, exist_ok=True)
    deep_results: list[dict[str, Any]] = []
    all_calls_receipt: list[dict[str, Any]] = []
    triage_parsed: dict[str, Any] = {}
    hygiene_parsed: dict[str, Any] = {}

    def _run_deep(spec: SwarmCallSpec) -> dict[str, Any]:
        _, sys_p, usr_p, schema_cfg = build_packet_messages_and_schema(REPO_ROOT / spec.packet_rel)
        return execute_single_call(
            spec, sys_p, usr_p, schema_cfg, out_dir=runs_dir, timeout=timeout, max_retries=0, resume=resume
        )

    stage1_specs = [s for s in plan if s.stage == "stage1_escapes"]
    stage2_specs = [s for s in plan if s.stage == "stage2_adversary"]
    stage3_specs = [s for s in plan if s.stage == "stage3_light_triage"]

    for stage_specs in (stage1_specs, stage2_specs):
        if stage_specs:
            with ThreadPoolExecutor(max_workers=len(stage_specs)) as pool:
                stage_metas = list(pool.map(_run_deep, stage_specs))
            for meta in stage_metas:
                deep_results.append(meta)
                all_calls_receipt.append({k: v for k, v in meta.items() if k != "parsed_json"})

    for spec in stage3_specs:
        if spec.call_id.startswith("07_"):
            sys_p, usr_p, schema_cfg = build_light_triage_prompt(deep_results)
            meta = execute_single_call(
                spec, sys_p, usr_p, schema_cfg, out_dir=runs_dir, timeout=timeout, max_retries=0, resume=resume
            )
            triage_parsed = meta.get("parsed_json") or {}
        elif spec.call_id.startswith("08_"):
            sys_p, usr_p, schema_cfg = build_light_hygiene_prompt(triage_parsed)
            meta = execute_single_call(
                spec, sys_p, usr_p, schema_cfg, out_dir=runs_dir, timeout=timeout, max_retries=0, resume=resume
            )
            hygiene_parsed = meta.get("parsed_json") or {}
        else:
            raise SwarmPolicyError(f"Unhandled light call spec: {spec.call_id}")
        all_calls_receipt.append({k: v for k, v in meta.items() if k != "parsed_json"})

    receipt_payload = sanitize_json_obj(
        {
            "AuthorityEffect": "None",
            "schema": RECEIPT_SCHEMA,
            "status": "COMPLETED",
            "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "allowed_providers": sorted(ALLOWED_PROVIDERS),
            "deep_models_used": sorted({f"{c['provider']}:{c['requested_model']}" for c in all_calls_receipt if c["role_tier"] == "deep"}),
            "light_models_used": sorted({f"{c['provider']}:{c['requested_model']}" for c in all_calls_receipt if c["role_tier"] == "light"}),
            "call_count": len(all_calls_receipt),
            "raw_runs_dir": runs_dir.relative_to(REPO_ROOT).as_posix(),
            "packet_sha256": packet_sha256,
            "calls": all_calls_receipt,
            "light_triage_summary": triage_parsed,
            "light_hygiene_prescreen": hygiene_parsed,
        }
    )
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(
        json.dumps(receipt_payload, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    print(f"Wrote swarm receipt -> {receipt_path.relative_to(REPO_ROOT).as_posix()}", flush=True)
    return receipt_payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--dry-run", action="store_true", help="Validate policy and render prompts without network calls.")
    mode.add_argument("--run-swarm", action="store_true", help="Execute the bounded 8-call 2-provider swarm live.")
    mode.add_argument(
        "--verify-receipt", nargs="?", type=Path, const=DEFAULT_RECEIPT_PATH,
        help="Verify the archived receipt (or a supplied receipt path) offline.",
    )
    parser.add_argument("--timeout", type=float, default=1800.0)
    parser.add_argument("--resume", action="store_true", help="Reuse completed calls with matching prompt and output digests.")
    args = parser.parse_args(argv)

    if args.verify_receipt:
        payload = verify_swarm_receipt(args.verify_receipt)
        print(f"Swarm receipt verified: {payload['call_count']} calls, status={payload['status']}")
        return 0

    result = run_swarm(dry_run=args.dry_run, timeout=args.timeout, resume=args.resume)
    if args.dry_run:
        print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
