"""
--- yaml
title: fuel_gauge
file_name: fuel_gauge.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/service_components/fuel_gauge.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Anomalon Fuel Gauge: VRAM and API tier status for 4GB stack.

Pings Ollama /api/ps for local VRAM usage and checks API availability for
T3/T4/T5 (OpenAI, Anthropic, Google). No print(); use structlog. Config
injected; returns structured dataclass for presenter or API.

Sprint 126 / kernel_tiered_inference § II.C.
"""

from __future__ import annotations

from dataclasses import dataclass

import httpx
import structlog

logger = structlog.get_logger(__name__)

OLLAMA_PS_PATH = "/api/ps"
OLLAMA_DEFAULT_BASE = "http://localhost:11434"
VRAM_GB = 4.0


@dataclass(frozen=True)
class OllamaModelStatus:
    """Single model loaded in Ollama."""

    name: str
    size_vram_bytes: int
    vram_pct: float


@dataclass(frozen=True)
class LocalStatus:
    """Local (4GB) VRAM status from Ollama."""

    online: bool
    models: tuple[OllamaModelStatus, ...] = ()
    summary: str = ""


@dataclass(frozen=True)
class ApiProviderStatus:
    """Single API provider status."""

    provider: str
    ready: bool
    message: str = ""


@dataclass(frozen=True)
class FuelGaugeResult:
    """Full fuel gauge snapshot."""

    local: LocalStatus
    api: tuple[ApiProviderStatus, ...] = ()
    timestamp: str = ""


def _check_ollama(base_url: str) -> LocalStatus:
    """Query Ollama /api/ps; return LocalStatus. No I/O in caller."""
    try:
        with httpx.Client(base_url=base_url, timeout=5.0) as client:
            resp = client.get(OLLAMA_PS_PATH)
            resp.raise_for_status()
            data = resp.json()
    except Exception as e:
        logger.debug("fuel_gauge_ollama_failed", base_url=base_url, error=str(e))
        return LocalStatus(online=False, summary="Ollama offline")

    models_raw = data.get("models") or []
    total_vram = VRAM_GB * (1024**3)
    models: list[OllamaModelStatus] = []
    for m in models_raw:
        name = m.get("name", "unknown")
        size = int(m.get("size_vram", 0) or 0)
        pct = (size / total_vram * 100.0) if total_vram else 0.0
        models.append(OllamaModelStatus(name=name, size_vram_bytes=size, vram_pct=pct))

    if not models:
        summary = "VRAM clear (idle)"
    else:
        parts = [f"{m.name} ({m.vram_pct:.1f}% VRAM)" for m in models]
        summary = " | ".join(parts)

    return LocalStatus(online=True, models=tuple(models), summary=summary)


def _check_openai_usage(api_key: str) -> ApiProviderStatus:
    """Check OpenAI usage endpoint (2026); returns Ready or Maxed/Error."""
    if not api_key:
        return ApiProviderStatus(provider="OpenAI", ready=False, message="No key")
    try:
        from datetime import datetime

        import httpx

        url = "https://api.openai.com/v1/usage"
        params = {"start_date": datetime.now().strftime("%Y-%m-%d")}
        headers = {"Authorization": f"Bearer {api_key}"}
        with httpx.Client(timeout=10.0) as client:
            resp = client.get(url, headers=headers, params=params)
        if resp.status_code == 200:
            return ApiProviderStatus(provider="OpenAI", ready=True, message="Ready")
        return ApiProviderStatus(
            provider="OpenAI",
            ready=False,
            message=f"Maxed/Error ({resp.status_code})",
        )
    except Exception as e:
        logger.debug("fuel_gauge_openai_failed", error=str(e))
        return ApiProviderStatus(provider="OpenAI", ready=False, message=f"Error: {e!s}"[:80])


def _check_anthropic(api_key: str) -> ApiProviderStatus:
    """Simplified: Pro plan assumed available if key present."""
    if not api_key:
        return ApiProviderStatus(provider="Anthropic", ready=False, message="No key")
    return ApiProviderStatus(provider="Anthropic", ready=True, message="Ready")


def _check_gemini(api_key: str) -> ApiProviderStatus:
    """Simplified: key present => Ready."""
    if not api_key:
        return ApiProviderStatus(provider="Gemini", ready=False, message="No key")
    return ApiProviderStatus(provider="Gemini", ready=True, message="Ready")


def get_fuel_status(
    ollama_base_url: str = OLLAMA_DEFAULT_BASE,
    openai_api_key: str = "",
    anthropic_api_key: str = "",
    gemini_api_key: str = "",
) -> FuelGaugeResult:
    """Build FuelGaugeResult from config. No os.getenv here; inject at call site."""
    from datetime import datetime, timezone

    local = _check_ollama(ollama_base_url)
    api_list: list[ApiProviderStatus] = [
        _check_openai_usage(openai_api_key),
        _check_anthropic(anthropic_api_key),
        _check_gemini(gemini_api_key),
    ]
    ts = datetime.now(timezone.utc).strftime("%H:%M")
    return FuelGaugeResult(
        local=local,
        api=tuple(api_list),
        timestamp=ts,
    )


def render_dashboard(result: FuelGaugeResult) -> str:
    """Presenter: render FuelGaugeResult to a string for CLI display."""
    lines: list[str] = []
    lines.append(f"--- ANOMALON INTELLIGENCE FUEL ({result.timestamp}) ---")
    local_label = "VRAM clear (idle)" if result.local.summary == "VRAM clear (idle)" else result.local.summary
    status_local = local_label if result.local.online else "Ollama offline"
    lines.append(f"LOCAL (4GB): {status_local}")
    for p in result.api:
        lines.append(f"CLOUD ({p.provider}): {p.message}")
    lines.append("-" * 45)
    return "\n".join(lines)
