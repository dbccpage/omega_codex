"""Semiotic Arbitrage Scanner (SAS) -- Marketing Engine Package.

The SAS detects market gaps where public demand for a topic (Signifier)
exceeds the supply of high-quality, rigorous content (Signified).  When
the ArbitrageIndex crosses the deployment threshold, the MarketingLoop
autonomously triggers content production and publishing.

Sprint 133: Semiotic Arbitrage Scanner.

Engines:
    TrendScanner      -- Ingests trending keywords, projects into Signifier Space.
    ArbitrageTrigger   -- Calculates ArbitrageIndex, fires the "3 a.m. wake-up".
    MarketingLoop      -- Orchestrates autonomous posting (WordPress, X, YouTube).
    KillSwitch         -- Halts the loop on Epistemic Drift detection.
"""

from anomalon_kernel.application.services.marketing.arbitrage_trigger import (
    ArbitrageIndex,
    ArbitrageTriggerConfig,
    ArbitrageTriggerEngine,
)
from anomalon_kernel.application.services.marketing.crystallizer_hardener import (
    CrystallizerHardenerEngine,
    HardeningReport,
    HardeningResult,
    harden_registry,
)
from anomalon_kernel.application.services.marketing.kill_switch import (
    DriftVerdict,
    KillSwitchConfig,
    KillSwitchEngine,
)
from anomalon_kernel.application.services.marketing.langwire_bridge import (
    LangwireBridgeEngine,
    LangwireCoverage,
    compute_supply_score,
)
from anomalon_kernel.application.services.marketing.marketing_loop import (
    LoopState,
    MarketingLoopConfig,
    MarketingLoopEngine,
)
from anomalon_kernel.application.services.marketing.sas_orchestrator import (
    SASConfig,
    SASOrchestrator,
)
from anomalon_kernel.application.services.marketing.trend_scanner import (
    Language,
    SignifierVector,
    TrendScannerConfig,
    TrendScannerEngine,
    detect_language,
)
from anomalon_kernel.application.services.marketing.x_publisher import (
    XPostResult,
    XPublisher,
    XPublisherConfig,
    format_arbitrage_tweet,
)

__all__ = [
    # Trend Scanner
    "Language",
    "SignifierVector",
    "TrendScannerConfig",
    "TrendScannerEngine",
    "detect_language",
    # Arbitrage Trigger
    "ArbitrageIndex",
    "ArbitrageTriggerConfig",
    "ArbitrageTriggerEngine",
    # Marketing Loop
    "LoopState",
    "MarketingLoopConfig",
    "MarketingLoopEngine",
    # Kill Switch
    "DriftVerdict",
    "KillSwitchConfig",
    "KillSwitchEngine",
    # SAS Orchestrator
    "SASConfig",
    "SASOrchestrator",
    # Langwire Bridge
    "LangwireBridgeEngine",
    "LangwireCoverage",
    "compute_supply_score",
    # X Publisher
    "XPostResult",
    "XPublisher",
    "XPublisherConfig",
    "format_arbitrage_tweet",
    # Crystallizer Hardener
    "CrystallizerHardenerEngine",
    "HardeningReport",
    "HardeningResult",
    "harden_registry",
]
