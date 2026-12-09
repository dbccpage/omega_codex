"""Live local OEOS security composition root.

Fixture protectors and alternate state roots are rejected here even though
they remain available to focused tests. Provider dispatch is composed here so
no production caller can silently construct an untraced gateway.
AuthorityEffect: None.
"""

from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

from omega_engine_woland.domain.providers.allowlist import ModelAllowlist
from omega_engine_woland.domain.providers.budget import (
    DEFAULT_BUDGET_MICROUSD,
    DEFAULT_MAX_OUTPUT_TOKENS,
    PriceTable,
    utc_now,
)
from omega_engine_woland.domain.providers.types import Provider
from omega_engine_woland.infrastructure.providers.gateway import TransportFn
from anomalon.omega_engine.pfp.infrastructure.trace import (
    DURABILITY_FSYNC_LIVE,
    ExecutionTrace,
    RunMode,
    TracedGateway,
    live_gateway,
)

from .adapters.intelligence_custody.ic_routing import intelligence_path
from .adapters.security import WindowsDpapiKeyProtector
from .application import KeyProtectorPort, SecurityPortError
from .infrastructure import CheckoutLeaseManager, EncryptedArtifactCas


@dataclass(frozen=True, slots=True)
class LiveSecurityBoundary:
    artifact_store: EncryptedArtifactCas
    checkout_lease: CheckoutLeaseManager
    state_path: Path
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if type(self.artifact_store.protector) is not WindowsDpapiKeyProtector:
            raise SecurityPortError("LIVE_PROTECTOR_REQUIRED", "live boundary requires exact DPAPI")
        if self.authority_effect != "None":
            raise SecurityPortError("AUTHORITY_EFFECT_FORBIDDEN", "composition grants no authority")


@dataclass(frozen=True, slots=True)
class LiveProviderBoundary:
    """A live provider gateway with its trace and encrypted custody attached."""

    gateway: TracedGateway
    trace: ExecutionTrace
    provider: Provider
    model_deployment_id: str
    authority_effect: str = "None"


_EXECUTION_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,127}\Z")


def compose_live_security(
    repository_root: Path, *, protector: KeyProtectorPort
) -> LiveSecurityBoundary:
    """Compose the only V1 live security boundary at the exact OEOS state root."""

    if not isinstance(repository_root, Path):
        raise SecurityPortError("INVALID_CHECKOUT_PATH", "repository root must be pathlib.Path")
    if type(protector) is not WindowsDpapiKeyProtector:
        raise SecurityPortError(
            "LIVE_PROTECTOR_REQUIRED",
            "live composition requires exact Windows DPAPI CurrentUser protection",
        )
    root = repository_root.absolute()
    state_root = intelligence_path(root, "_intelligence/_oeos")
    checkout_lease = CheckoutLeaseManager(root, state_root=state_root)
    checkout_lease.verify_configuration()
    artifact_store = EncryptedArtifactCas(state_root / "artifacts", protector)
    return LiveSecurityBoundary(
        artifact_store=artifact_store,
        checkout_lease=checkout_lease,
        state_path=state_root / "daemon-state.json",
    )


def compose_live_provider_gateway(
    security: LiveSecurityBoundary,
    *,
    execution_id: str,
    provider: Provider,
    model_deployment_id: str,
    transport: TransportFn,
    allowlist: ModelAllowlist,
    prices: PriceTable,
    budget_microusd: int = DEFAULT_BUDGET_MICROUSD,
    max_output_tokens: int = DEFAULT_MAX_OUTPUT_TOKENS,
    pricing_clock: Callable[[], str] = utc_now,
) -> LiveProviderBoundary:
    """Compose the sole live provider door under OEOS-owned encrypted custody."""

    if type(security) is not LiveSecurityBoundary:
        raise SecurityPortError(
            "LIVE_SECURITY_REQUIRED", "exact OEOS live security boundary required"
        )
    if type(execution_id) is not str or _EXECUTION_ID.fullmatch(execution_id) is None:
        raise SecurityPortError(
            "INVALID_EXECUTION_ID", "execution id is not safe for local custody"
        )
    if type(provider) is not Provider or provider is Provider.FIXTURE:
        raise SecurityPortError(
            "LIVE_PROVIDER_REQUIRED", "a real exact provider identity is required"
        )
    if type(model_deployment_id) is not str or not model_deployment_id:
        raise SecurityPortError("MODEL_DEPLOYMENT_REQUIRED", "model deployment id is required")
    if type(allowlist) is not ModelAllowlist or type(prices) is not PriceTable:
        raise SecurityPortError(
            "PROVIDER_POLICY_REQUIRED", "exact allowlist and price table required"
        )
    trace = ExecutionTrace(
        security.artifact_store.root.parent / "traces" / f"{execution_id}.jsonl",
        execution_id=execution_id,
        durability=DURABILITY_FSYNC_LIVE,
        live_transport=True,
        run_mode=RunMode.LIVE,
    )
    gateway = live_gateway(
        trace,
        transport,
        artifact_store=security.artifact_store,
        provider=provider,
        model=model_deployment_id,
        allowlist=allowlist,
        prices=prices,
        budget_microusd=budget_microusd,
        max_output_tokens=max_output_tokens,
        pricing_clock=pricing_clock,
    )
    return LiveProviderBoundary(
        gateway=gateway,
        trace=trace,
        provider=provider,
        model_deployment_id=model_deployment_id,
    )


__all__ = [
    "LiveProviderBoundary",
    "LiveSecurityBoundary",
    "compose_live_provider_gateway",
    "compose_live_security",
]
