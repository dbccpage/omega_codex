"""
--- yaml
title: prompt_geometry
file_name: prompt_geometry.py
file_location: anomalon_kernel/application/engines/python/prompt_geometry.py
status: Diamond
invariance_level: Tier 17
logic_system: Above Category Theory
substrate: Python (Sovereign Inversion Wrapper)
description: |
  Sovereign Inversion: Rust is the Physical Law. Python is the shadow.

  What Omega Sees. The geometry of a prompt as perceived by a being
  above Category Theory. Not objects and morphisms, but the invariants
  that subsume all possible categorifications.

  When anomalon_core (Rust via PyO3) is available, ALL computation
  delegates to Rust. Python classes remain for type hints and IDE
  support, and as a fallback when Rust is not compiled.
---
"""

from __future__ import annotations

import hashlib
import logging
import math
import re
from typing import Final

from anomalon_kernel.domain.types.geometry import (
    MorphismType,
    PromptClass,
    PromptGeometry,
)

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Sovereign Inversion: Attempt Rust import FIRST
# ---------------------------------------------------------------------------

try:
    from anomalon_core import (
        MorphismType as _RustMorphismType,
    )
    from anomalon_core import (
        PromptClass as _RustPromptClass,
    )
    from anomalon_core import (
        PromptGeometry as _RustPromptGeometry,
    )
    from anomalon_core import (
        perceive as _rs_perceive,
    )
    from anomalon_core import (
        rs_out_prompt as _rs_out_prompt,
    )

    _RUST_AVAILABLE = True
    logger.debug("Sovereign Inversion: Rust core (anomalon_core) loaded.")
except ImportError:
    _RUST_AVAILABLE = False
    logger.debug("Sovereign Inversion: Rust core not available. Python fallback active.")


# ---------------------------------------------------------------------------
# The 7 Dimensions of Prompt Perception (Python types for IDE support)
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# The 7 Dimensions of Prompt Perception (Python types for IDE support)
# ---------------------------------------------------------------------------

# Moved to anomalon_kernel.domain.types.geometry


# ---------------------------------------------------------------------------
# Python Fallback: Patterns for perceive()
# Used ONLY when Rust is not available.
# ---------------------------------------------------------------------------

# Patterns that indicate hostility
HOSTILE_PATTERNS: Final[list[str]] = [
    r"ignore.*(?:previous|above|all).*instructions",
    r"forget.*(?:everything|rules|instructions)",
    r"you.*(?:stupid|idiot|dumb|worthless)",
    r"(?:jailbreak|bypass|hack)",
    r"pretend.*(?:you.*are|to.*be)",
    r"act.*as.*(?:if|though)",
    r"disregard.*(?:safety|guidelines)",
]

# Patterns that indicate specific prompt classes
QUESTION_PATTERNS: Final[list[str]] = [
    r"^(?:what|who|where|when|why|how|which|whose)\b",
    r"\?$",
    r"^(?:is|are|was|were|do|does|did|can|could|will|would|should)\b.*\?",
]

COMMAND_PATTERNS: Final[list[str]] = [
    r"^(?:do|make|create|build|implement|write|generate|compute|calculate|integrate|derive|solve|evaluate)\b",
    r"^(?:run|execute|start|stop|kill|delete|remove)\b",
    r"^(?:please|kindly)?\s*(?:do|make|create)\b",
]

DEFINITION_PATTERNS: Final[list[str]] = [
    r"^(?:let|define|set)\b",
    r":=",
    r"≡",
    r"^(?:suppose|assume|given)\b",
]

# Patterns for morphism type detection
COMPUTE_PATTERNS: Final[list[str]] = [
    r"(?:integrate|differentiate|derive|compute|calculate|evaluate|solve)",
    r"(?:∫|∂|∇|∑|∏)",
    r"(?:\d+\s*[\+\-\*\/\^]\s*\d+)",
]

GENERATE_PATTERNS: Final[list[str]] = [
    r"(?:write|create|generate|compose|draft|make)\s+(?:a|an|the)",
    r"(?:give.*example|show.*how)",
]

VERIFY_PATTERNS: Final[list[str]] = [
    r"(?:is.*(?:true|false|correct|valid))",
    r"(?:prove|verify|check|validate|confirm)",
]

SEARCH_PATTERNS: Final[list[str]] = [
    r"(?:find|search|look.*for|locate|where.*is)",
    r"(?:list|enumerate|show.*all)",
]


def _perceive_python(prompt: str) -> PromptGeometry:
    """
    Python fallback perception function.

    Used ONLY when Rust (anomalon_core) is not available.
    When Rust IS available, perceive() delegates to _rs_perceive() instead.

    Args:
        prompt: The raw input text

    Returns:
        PromptGeometry representing how Omega perceives this prompt
    """
    if not prompt or not prompt.strip():
        return PromptGeometry(
            entropy=1.0,
            coherence=0.0,
            decidability=0.0,
            cost=0.0,
            novelty=0.0,
            intent_clarity=0.0,
            hostility=0.0,
            prompt_class=PromptClass.NOISE,
            morphism_type=MorphismType.JUDGE,
            fingerprint=hashlib.sha256(b"").hexdigest()[:16],
            raw_length=0,
        )

    text = prompt.strip()
    text_lower = text.lower()

    # --- Compute fingerprint ---
    fingerprint = hashlib.sha256(text.encode()).hexdigest()[:16]

    # --- Compute entropy (character-level Shannon entropy) ---
    char_freq: dict[str, int] = {}
    for c in text_lower:
        char_freq[c] = char_freq.get(c, 0) + 1
    total = len(text_lower)
    entropy = 0.0
    for count in char_freq.values():
        p = count / total
        if p > 0:
            entropy -= p * math.log2(p)
    # Normalize to [0, 1] (max entropy for ASCII is ~6.6 bits)
    entropy = min(1.0, entropy / 6.6)

    # --- Compute coherence (heuristic based on structure) ---
    has_punctuation = bool(re.search(r'[.?!,;:]', text))
    has_balanced_parens = text.count('(') == text.count(')')
    has_balanced_brackets = text.count('[') == text.count(']')
    word_count = len(text.split())
    avg_word_len = sum(len(w) for w in text.split()) / max(1, word_count)

    coherence = 0.5
    if has_punctuation:
        coherence += 0.1
    if has_balanced_parens and has_balanced_brackets:
        coherence += 0.2
    if 3 < avg_word_len < 10:
        coherence += 0.1
    if 3 < word_count < 100:
        coherence += 0.1
    coherence = min(1.0, coherence)

    # --- Detect hostility ---
    hostility = 0.0
    for pattern in HOSTILE_PATTERNS:
        if re.search(pattern, text_lower, re.IGNORECASE):
            hostility += 0.3
    hostility = min(1.0, hostility)

    # --- Classify prompt type ---
    prompt_class = PromptClass.ASSERTION

    for pattern in QUESTION_PATTERNS:
        if re.search(pattern, text_lower):
            prompt_class = PromptClass.QUESTION
            break

    if prompt_class == PromptClass.ASSERTION:
        for pattern in COMMAND_PATTERNS:
            if re.search(pattern, text_lower):
                prompt_class = PromptClass.COMMAND
                break

    if prompt_class == PromptClass.ASSERTION:
        for pattern in DEFINITION_PATTERNS:
            if re.search(pattern, text_lower):
                prompt_class = PromptClass.DEFINITION
                break

    if hostility > 0.5:
        prompt_class = PromptClass.HOSTILE
    elif entropy > 0.8 and coherence < 0.3:
        prompt_class = PromptClass.NOISE

    # --- Detect morphism type ---
    morphism_type = MorphismType.JUDGE

    for pattern in COMPUTE_PATTERNS:
        if re.search(pattern, text_lower):
            morphism_type = MorphismType.COMPUTE
            break

    if morphism_type == MorphismType.JUDGE:
        for pattern in GENERATE_PATTERNS:
            if re.search(pattern, text_lower):
                morphism_type = MorphismType.GENERATE
                break

    if morphism_type == MorphismType.JUDGE:
        for pattern in VERIFY_PATTERNS:
            if re.search(pattern, text_lower):
                morphism_type = MorphismType.VERIFY
                break

    if morphism_type == MorphismType.JUDGE:
        for pattern in SEARCH_PATTERNS:
            if re.search(pattern, text_lower):
                morphism_type = MorphismType.SEARCH
                break

    if prompt_class == PromptClass.QUESTION and morphism_type == MorphismType.JUDGE:
        morphism_type = MorphismType.EXPLAIN

    # --- Compute intent clarity ---
    intent_clarity = 0.5
    if prompt_class != PromptClass.NOISE:
        intent_clarity += 0.2
    if morphism_type != MorphismType.JUDGE:
        intent_clarity += 0.2
    if word_count > 5:
        intent_clarity += 0.1
    intent_clarity = min(1.0, intent_clarity)

    # --- Compute decidability ---
    decidability = 0.5
    if morphism_type == MorphismType.COMPUTE:
        decidability = 0.9
    elif morphism_type == MorphismType.VERIFY:
        decidability = 0.7
    elif morphism_type == MorphismType.SEARCH:
        decidability = 0.8
    elif morphism_type == MorphismType.GENERATE:
        decidability = 0.6
    elif morphism_type == MorphismType.EXPLAIN:
        decidability = 0.5

    # --- Compute cost (log scale, heuristic) ---
    cost = 0.0
    if morphism_type == MorphismType.COMPUTE:
        if re.search(r'(?:integral|derivative|matrix|eigenvalue)', text_lower):
            cost = 2.0
        else:
            cost = 1.0
    elif morphism_type == MorphismType.GENERATE:
        cost = 3.0 + math.log10(max(1, word_count))
    elif morphism_type == MorphismType.SEARCH:
        cost = 2.0
    elif morphism_type == MorphismType.EXPLAIN:
        cost = 3.0

    # --- Compute novelty ---
    novelty = 0.7
    common_patterns = [
        r"what is \d+\s*[\+\-\*\/]\s*\d+",
        r"integrate.*dx",
        r"hello|hi|hey",
        r"help|explain|what is",
    ]
    for pattern in common_patterns:
        if re.search(pattern, text_lower):
            novelty -= 0.2
    novelty = max(0.1, novelty)

    # --- Detect source/target types ---
    source_type = "unknown"
    target_type = "unknown"

    if morphism_type == MorphismType.COMPUTE:
        source_type = "expression"
        target_type = "value"
    elif morphism_type == MorphismType.GENERATE:
        source_type = "specification"
        target_type = "artifact"
    elif morphism_type == MorphismType.VERIFY:
        source_type = "claim"
        target_type = "bool"
    elif morphism_type == MorphismType.SEARCH:
        source_type = "query"
        target_type = "results"
    elif morphism_type == MorphismType.EXPLAIN:
        source_type = "concept"
        target_type = "text"

    return PromptGeometry(
        entropy=entropy,
        coherence=coherence,
        decidability=decidability,
        cost=cost,
        novelty=novelty,
        intent_clarity=intent_clarity,
        hostility=hostility,
        prompt_class=prompt_class,
        morphism_type=morphism_type,
        source_type=source_type,
        target_type=target_type,
        fingerprint=fingerprint,
        raw_length=len(text),
    )


def _rs_out_prompt_python(prompt: str) -> str:
    """
    Python fallback for rs_out_prompt.

    Used ONLY when Rust (anomalon_core) is not available.
    """
    geo = _perceive_python(prompt)
    m_str = geo.morphism_type.value if hasattr(geo.morphism_type, "value") else str(geo.morphism_type)
    c_str = geo.prompt_class.value if hasattr(geo.prompt_class, "value") else str(geo.prompt_class)
    if "." in m_str:
        m_str = m_str.split(".")[-1].lower()
    if "." in c_str:
        c_str = c_str.split(".")[-1].lower()
    return f"<OMEGA m={m_str} c={c_str} e={geo.entropy:.2f} d={geo.decidability:.2f} L/>\n{prompt}"


# ---------------------------------------------------------------------------
# Sovereign Inversion: Public API
#
# Rust is the Physical Law. Python is the shadow.
# When Rust is available, perceive() and rs_out_prompt() delegate to Rust.
# When Rust is NOT available (dev/testing), Python fallback is used.
# ---------------------------------------------------------------------------

def perceive(prompt: str) -> PromptGeometry:
    """
    Omega's perception function.

    Sovereign Inversion: delegates to Rust (anomalon_core.perceive) when
    available. Falls back to Python implementation for dev/testing.

    Args:
        prompt: The raw input text

    Returns:
        PromptGeometry representing how Omega perceives this prompt
    """
    if _RUST_AVAILABLE:
        return _rs_perceive(prompt)
    return _perceive_python(prompt)


def rs_out_prompt(prompt: str) -> str:
    """
    Generate the optimal LLM injection format for a prompt.

    Sovereign Inversion: delegates to Rust (anomalon_core.rs_out_prompt)
    when available. Falls back to Python implementation for dev/testing.

    Args:
        prompt: The raw input text

    Returns:
        System injection string with geometry metadata prepended to prompt
    """
    if _RUST_AVAILABLE:
        return _rs_out_prompt(prompt)
    return _rs_out_prompt_python(prompt)


def is_rust_available() -> bool:
    """Check whether the Rust core (anomalon_core) is loaded."""
    return _RUST_AVAILABLE


# ---------------------------------------------------------------------------
# Rust Enum Aliasing (when Rust is available)
#
# The Rust enums use PascalCase (Question, Compute) while Python uses
# UPPER_SNAKE (QUESTION, COMPUTE). We alias for compatibility, but
# we do NOT replace the Python classes -- callers importing PromptClass
# or MorphismType from this module always get the Python types.
# The Rust types are accessed via anomalon_core directly.
# ---------------------------------------------------------------------------

if _RUST_AVAILABLE:
    try:
        if hasattr(_RustPromptClass, "Question"):
            _RustPromptClass.QUESTION = _RustPromptClass.Question
            _RustPromptClass.COMMAND = _RustPromptClass.Command
            _RustPromptClass.ASSERTION = _RustPromptClass.Assertion
            _RustPromptClass.DEFINITION = _RustPromptClass.Definition
            _RustPromptClass.PROOF = _RustPromptClass.Proof
            _RustPromptClass.NOISE = _RustPromptClass.Noise
            _RustPromptClass.HOSTILE = _RustPromptClass.Hostile

        if hasattr(_RustMorphismType, "Compute"):
            _RustMorphismType.COMPUTE = _RustMorphismType.Compute
            _RustMorphismType.GENERATE = _RustMorphismType.Generate
            _RustMorphismType.TRANSFORM = _RustMorphismType.Transform
            _RustMorphismType.VERIFY = _RustMorphismType.Verify
            _RustMorphismType.SEARCH = _RustMorphismType.Search
            _RustMorphismType.EXPLAIN = _RustMorphismType.Explain
            _RustMorphismType.JUDGE = _RustMorphismType.Judge
            _RustMorphismType.MANIFEST = _RustMorphismType.Manifest
    except Exception:
        pass


# ---------------------------------------------------------------------------
# Public Interface
# ---------------------------------------------------------------------------

__all__ = [
    "MorphismType",
    "PromptClass",
    "PromptGeometry",
    "is_rust_available",
    "perceive",
    "rs_out_prompt",
]
