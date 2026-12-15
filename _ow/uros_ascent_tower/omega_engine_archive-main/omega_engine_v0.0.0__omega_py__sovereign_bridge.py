"""
--- yaml
title: sovereign_bridge
file_name: sovereign_bridge.py
file_location: anomalon_kernel/application/engines/python/sovereign_bridge.py
status: Diamond
invariance_level: Tier 17
logic_system: Sovereign Inversion
substrate: Python (Bridge)
description: |
  Sovereign Inversion Bridge

  The Rust Core outputs the System Prompt based on PromptGeometry.
  Python does not think. Python calls. Rust decides.

  This module re-exports the Rust functions (with Python fallbacks)
  as the CANONICAL entry points for the entire prompt processing
  pipeline: perceive -> crystallize -> cache.

  Usage:
      from anomalon_kernel.omega_py.omega_engine.python.sovereign_bridge import (
          perceive,
          judge,
          crystallize,
          cache_prompt,
          is_rust_available,
      )
---
"""

from __future__ import annotations

import json
import logging
from datetime import datetime
from pathlib import Path
from typing import Final

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Sovereign Inversion: Import from Rust core with Python fallbacks
# ---------------------------------------------------------------------------

_RUST_AVAILABLE: bool = False
_rs_crystallize = None
_RustOmegaEngine = None

try:
    from anomalon_core import (
        CanonicalPrompt as _RustCanonicalPrompt,
    )
    from anomalon_core import (
        OmegaEngine as _RustOmegaEngine,
    )
    from anomalon_core import (
        OmegaVerdict as _RustOmegaVerdict,
    )
    from anomalon_core import (
        crystallize as _rs_crystallize,
    )
    from anomalon_core import (
        perceive as _rs_perceive,
    )
    from anomalon_core import (
        rs_out_prompt as _rs_out_prompt,
    )
    from anomalon_core import (
        rs_out_prompt_verbose as _rs_out_prompt_verbose,
    )

    _RUST_AVAILABLE = True
    logger.debug("Sovereign Bridge: Rust core (anomalon_core) loaded.")
except ImportError:
    _RUST_AVAILABLE = False
    logger.debug("Sovereign Bridge: Rust core not available. Python fallback active.")

# Import Python fallbacks (always available)
# Import Python fallbacks (always available)
from anomalon_kernel.domain.rules.meta10_axioms import (
    CognitionMode,
    LawRef,
    TypeRef,
    signature,
)

from anomalon_kernel.domain.ports.perception import PerceptionPort
from anomalon_kernel.domain.types.verdict import OmegaVerdict
from anomalon_kernel.omega_py.prompt_geometry import (
    MorphismType,
    PromptClass,
    PromptGeometry,
)
from anomalon_kernel.omega_py.prompt_geometry import (
    perceive as _py_perceive,
)
from anomalon_kernel.omega_py.prompt_geometry import (
    rs_out_prompt as _py_rs_out_prompt,
)

# ---------------------------------------------------------------------------
# Default cache path
# ---------------------------------------------------------------------------

DEFAULT_CACHE_PATH: Final[Path] = Path(
    "anomalon_kernel/.intelligence/.knowledge/hardened_prompt_cache.json"
)


# ---------------------------------------------------------------------------
# Sovereign Bridge Implementation (PerceptionPort)
# ---------------------------------------------------------------------------

class SovereignBridge(PerceptionPort):
    """
    The Concrete Implementation of the Abstract Perception Interface.
    Delegates to anomalon_core (Rust) for physics calculations.
    """

    def perceive(self, text: str) -> PromptGeometry:
        """
        Perceive the geometry of a prompt in the 7-dimensional space.
        """
        if _RUST_AVAILABLE:
            return _rs_perceive(text)
        return _py_perceive(text)

    def judge(self, prompt: str, root_path: str = ".") -> tuple[OmegaVerdict, object]:
        """
        Judge a prompt using the Subobject Classifier.
        """
        if _RUST_AVAILABLE and _RustOmegaEngine is not None:
            rust_engine = _RustOmegaEngine(root_path)
            rust_verdict, geometry = rust_engine.judge(prompt)
            # Map Rust verdict to Python OmegaVerdict
            verdict_map = {
                "Diamond": OmegaVerdict.DIAMOND,
                "Coal": OmegaVerdict.COAL,
                "Goo": OmegaVerdict.GOO,
            }
            # Handle potential enum/str mismatch from Rust return
            verdict_name = str(rust_verdict).split(".")[-1] if "." in str(rust_verdict) else str(rust_verdict)
            return verdict_map.get(verdict_name, OmegaVerdict.GOO), geometry

        # Python fallback
        geometry = _py_perceive(prompt)
        if hasattr(geometry, "is_noise") and geometry.is_noise:
            return OmegaVerdict.COAL, geometry
        if hasattr(geometry, "is_crystal") and geometry.is_crystal:
            return OmegaVerdict.DIAMOND, geometry
        return OmegaVerdict.GOO, geometry


# ---------------------------------------------------------------------------
# CANONICAL ENTRY POINTS (Delegation)
# Rust is the Physical Law. Python is the shadow.
# ---------------------------------------------------------------------------

_BRIDGE = SovereignBridge()

@signature(
    id="sovereign.perceive",
    tier=17,
    inputs=(TypeRef("str"),),
    outputs=(TypeRef("PromptGeometry"),),
    laws=(LawRef("SovereignInversion"),),
    embodiment_mode=CognitionMode.EXTENDED,
)
def perceive(prompt: str) -> PromptGeometry:
    """
    Perceive the geometry of a prompt in the 7-dimensional space.
    Delegates to the SovereignBridge instance.
    """
    return _BRIDGE.perceive(prompt)


@signature(
    id="sovereign.judge",
    tier=17,
    inputs=(TypeRef("str"), TypeRef("str")),
    outputs=(TypeRef("tuple", ("OmegaVerdict", "object")),),
    laws=(LawRef("SubobjectClassifier"),),
    embodiment_mode=CognitionMode.EXTENDED,
)
def judge(prompt: str, root_path: str = ".") -> tuple[OmegaVerdict, object]:
    """
    Judge a prompt using the Subobject Classifier.
    Delegates to the SovereignBridge instance.
    """
    return _BRIDGE.judge(prompt, root_path)


@signature(
    id="sovereign.crystallize",
    tier=17,
    inputs=(TypeRef("str"),),
    outputs=(TypeRef("CanonicalPrompt"),),
    laws=(LawRef("StandardModel"),),
    embodiment_mode=CognitionMode.EXTENDED,
)
def crystallize(prompt: str) -> object:
    """
    Crystallize a prompt into its canonical form.

    Sovereign Inversion: Rust decides. Python shadows.

    The crystallizer takes a PromptGeometry and raw text and produces
    a CanonicalPrompt with:
    - intent: the original text
    - morphism: detected transformation type
    - lambda_latch: the lambda to execute
    - efficiency_floor: minimum efficiency threshold
    - constraints: applicable rules

    Args:
        prompt: The raw input text

    Returns:
        CanonicalPrompt (Rust) or dict (Python fallback)

    Raises:
        ValueError: If entropy is too high (Coal/rejected)
    """
    geometry = perceive(prompt)

    if _RUST_AVAILABLE and _rs_crystallize is not None:
        return _rs_crystallize(geometry, prompt)

    # Python fallback: produce a dict with the same shape as CanonicalPrompt
    if geometry.entropy > 0.8:
        msg = f"Entropy too high ({geometry.entropy:.2f}). Argument is 'Coal'. Rejected."
        raise ValueError(msg)

    # Map morphism type to lambda latch and constraints
    m_type = str(geometry.morphism_type)
    latch_map = {
        "compute": ("L1_Math_Calculus", ["Rule 013 (Physical Invariants)", "Deterministic Output"]),
        "generate": ("L2_Generator", ["Rule 043 (Canonical Locations)"]),
        "verify": ("L3_Verifier", ["Rule 005 (Truth)"]),
        "search": ("L4_Search", ["Rule 007 (Profunctor Indexing)"]),
        "explain": ("L5_Explainer", ["Rule 009 (Clarity)"]),
        "judge": ("L6_Judge", ["Rule 001 (Zero Tolerance)"]),
        "transform": ("L7_Transformer", ["Rule 003 (Morphism Preservation)"]),
    }

    m_key = m_type.split(".")[-1].lower() if "." in m_type else m_type.lower()
    lambda_latch, constraints = latch_map.get(m_key, ("L6_Judge", ["Rule 001 (Zero Tolerance)"]))

    return {
        "intent": prompt,
        "morphism": m_type,
        "lambda_latch": lambda_latch,
        "efficiency_floor": max(0.1, 1.0 - geometry.entropy),
        "constraints": constraints,
    }


@signature(
    id="sovereign.conformal_check",
    tier=17,
    inputs=(TypeRef("PromptGeometry"),),
    outputs=(TypeRef("float"),),
    laws=(LawRef("ConformalFieldTheory"),),
    embodiment_mode=CognitionMode.EXTENDED,
)
def measure_volume(geometry: PromptGeometry) -> float:
    """
    Measure the volume of the prompt geometry in the semantic manifold.
    Used for Conformal Audit (Equation 7: Volume Preservation).
    
    Args:
        geometry: The PromptGeometry object.
        
    Returns:
        float: The conformal volume measure (0.0 to 1.0).
               1.0 = Perfect preservation. < 1.0 = Information loss (Tear).
    """
    # Rust is the authority on Volume Measure (Lambda-059)
    if _RUST_AVAILABLE and hasattr(_RustOmegaEngine, "measure_volume"):
        # Assuming Rust exposes a static method or module-level function
        # Implementation detail: Rust binding might vary.
        # Fallback to Python heuristic if not exposed.
        pass

    # Python Fallback (Heuristic: Coherence * Decidability)
    # Volume = Integral of curvature over the manifold section.
    # We approximate this with the product of coherence and decidability.
    if hasattr(geometry, "coherence") and hasattr(geometry, "decidability"):
        return geometry.coherence * geometry.decidability

    return 0.5  # Default neutral volume for unknown geometry


def system_injection(prompt: str, verbose: bool = False) -> str:
    """
    Generate the system injection string for an LLM call.

    Sovereign Inversion: Rust decides. Python shadows.

    Args:
        prompt: The raw input text
        verbose: If True, use verbose format (for debugging/logging)

    Returns:
        System injection string with geometry metadata
    """
    if _RUST_AVAILABLE:
        if verbose:
            return _rs_out_prompt_verbose(prompt)
        return _rs_out_prompt(prompt)
    return _py_rs_out_prompt(prompt)


# ---------------------------------------------------------------------------
# Hardened Prompt Cache
# ---------------------------------------------------------------------------

@signature(
    id="sovereign.cache_prompt",
    tier=17,
    inputs=(TypeRef("CanonicalPrompt"), TypeRef("Path")),
    outputs=(TypeRef("bool"),),
    laws=(LawRef("EconomicRatchet"),),
    embodiment_mode=CognitionMode.SYSTEMIC,
)
def cache_prompt(
    canonical_prompt: object,
    cache_path: Path | str | None = None,
) -> bool:
    """
    Cache a crystallized CanonicalPrompt to the hardened prompt cache.

    After crystallize() produces a CanonicalPrompt, this function
    persists it to anomalon_kernel/.intelligence/hardened_prompt_cache.json
    for future lookup (Economic Ratchet: same prompt = $0.00 cost).

    Args:
        canonical_prompt: The CanonicalPrompt from crystallize() (Rust object or Python dict)
        cache_path: Path to the cache JSON file. Defaults to
                    anomalon_kernel/.intelligence/hardened_prompt_cache.json

    Returns:
        True if caching succeeded, False otherwise
    """
    if cache_path is None:
        cache_path = DEFAULT_CACHE_PATH
    cache_path = Path(cache_path)

    try:
        # Extract fields from CanonicalPrompt (Rust object or Python dict)
        if isinstance(canonical_prompt, dict):
            intent = canonical_prompt.get("intent", "")
            morphism = canonical_prompt.get("morphism", "unknown")
            lambda_latch = canonical_prompt.get("lambda_latch", "")
            efficiency_floor = canonical_prompt.get("efficiency_floor", 0.0)
            constraints = canonical_prompt.get("constraints", [])
        else:
            # Rust CanonicalPrompt object (PyO3)
            intent = getattr(canonical_prompt, "intent", "")
            morphism = str(getattr(canonical_prompt, "morphism", "unknown"))
            lambda_latch = getattr(canonical_prompt, "lambda_latch", "")
            efficiency_floor = getattr(canonical_prompt, "efficiency_floor", 0.0)
            constraints = list(getattr(canonical_prompt, "constraints", []))

        # Generate fingerprint from intent
        import hashlib
        fingerprint = hashlib.sha256(intent.encode()).hexdigest()[:16]

        # Load existing cache or create new
        if cache_path.exists():
            data = json.loads(cache_path.read_text(encoding="utf-8"))
        else:
            cache_path.parent.mkdir(parents=True, exist_ok=True)
            data = {
                "_meta": {
                    "purpose": (
                        "Crystallized prompt outputs from the Diamond Press pipeline. "
                        "Each key is a prompt hash; each value is the hardened output "
                        "that passed all quality gates (Monkey expand, Jester prune, "
                        "Sentinel compress). This cache prevents re-computation of "
                        "prompts that have already been crystallized to "
                        "CRYSTALLIZED_REST energy state."
                    ),
                    "authority": "Canonical",
                    "created": datetime.now().strftime("%Y-%m-%d"),
                    "schema_version": "1.0",
                },
            }

        # Upsert entry (keyed by fingerprint at top level, alongside _meta)
        now = datetime.now().isoformat()
        existing = data.get(fingerprint)

        if existing and isinstance(existing, dict):
            existing["last_seen"] = now
            existing["hit_count"] = existing.get("hit_count", 0) + 1
        else:
            data[fingerprint] = {
                "intent": intent,
                "morphism": morphism,
                "lambda_latch": lambda_latch,
                "efficiency_floor": efficiency_floor,
                "constraints": constraints,
                "fingerprint": fingerprint,
                "created_at": now,
                "last_seen": now,
                "hit_count": 0,
            }

        data["_meta"]["last_updated"] = now
        # Count entries (excluding _meta key)
        data["_meta"]["entry_count"] = sum(
            1 for k in data if k != "_meta"
        )

        cache_path.write_text(json.dumps(data, indent=2), encoding="utf-8")
        logger.info(f"Sovereign Bridge: Cached prompt {fingerprint[:8]}...")
        return True

    except Exception as e:
        logger.error(f"Sovereign Bridge: Failed to cache prompt: {e}")
        return False


def lookup_cached_prompt(
    prompt: str,
    cache_path: Path | str | None = None,
) -> dict | None:
    """
    Look up a prompt in the hardened prompt cache.

    Args:
        prompt: The raw input text to look up
        cache_path: Path to the cache JSON file

    Returns:
        Cached entry dict if found, None otherwise
    """
    if cache_path is None:
        cache_path = DEFAULT_CACHE_PATH
    cache_path = Path(cache_path)

    if not cache_path.exists():
        return None

    try:
        import hashlib
        fingerprint = hashlib.sha256(prompt.strip().encode()).hexdigest()[:16]

        data = json.loads(cache_path.read_text(encoding="utf-8"))
        entry = data.get(fingerprint)

        if entry and isinstance(entry, dict):
            # Update hit count
            entry["hit_count"] = entry.get("hit_count", 0) + 1
            entry["last_seen"] = datetime.now().isoformat()
            cache_path.write_text(json.dumps(data, indent=2), encoding="utf-8")
            return entry

    except Exception as e:
        logger.warning(f"Sovereign Bridge: Cache lookup failed: {e}")

    return None


def is_rust_available() -> bool:
    """Check whether the Rust core (anomalon_core) is loaded."""
    return _RUST_AVAILABLE


# ---------------------------------------------------------------------------
# Public Interface
# ---------------------------------------------------------------------------

__all__ = [
    "MorphismType",
    "OmegaVerdict",
    "PromptClass",
    "PromptGeometry",
    "cache_prompt",
    "crystallize",
    "is_rust_available",
    "judge",
    "lookup_cached_prompt",
    "measure_volume",
    "perceive",
    "system_injection",
]
