"""
--- yaml
title: language_comprehension
file_name: language_comprehension.py
file_location: ~/anomalon/anomalon_kernel/application/services/glossa/domain/language_comprehension.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Language Comprehension Domain Models for Glossa Council.

This module defines the core abstractions for multi-layer language comprehension,
style transfer, and confidence tracking.

Sprint 031 - STORY-031-008: LanguageComprehension abstractions
"""

from dataclasses import dataclass, field
from enum import Enum


class ComprehensionLayer(Enum):
    """Layers of language comprehension, from surface to deep."""

    LEXICAL = "lexical"  # Word-level: vocabulary, morphology
    SYNTACTIC = "syntactic"  # Structure: grammar, word order
    SEMANTIC = "semantic"  # Meaning: denotation, connotation
    PRAGMATIC = "pragmatic"  # Intent: context, implicature, speech acts


@dataclass(frozen=True)
class ConfidenceLevels:
    """Multi-layer confidence assessment for language comprehension.

    Each layer represents a different depth of understanding.
    Values are probabilities in [0, 1].

    Attributes:
        lexical: Confidence in word-level understanding (vocabulary, morphology).
        syntactic: Confidence in structural understanding (grammar, word order).
        semantic: Confidence in meaning understanding (denotation, connotation).
        pragmatic: Confidence in intent understanding (context, implicature).
    """

    lexical: float
    syntactic: float
    semantic: float
    pragmatic: float

    def __post_init__(self) -> None:
        """Validate all confidence values are in [0, 1]."""
        for layer in ["lexical", "syntactic", "semantic", "pragmatic"]:
            value = getattr(self, layer)
            if not 0.0 <= value <= 1.0:
                raise ValueError(f"{layer} confidence must be in [0, 1], got {value}")

    @property
    def overall(self) -> float:
        """Compute overall confidence as geometric mean of all layers.

        Geometric mean penalizes low values more than arithmetic mean,
        reflecting that weak links in comprehension chain matter.
        """
        product = self.lexical * self.syntactic * self.semantic * self.pragmatic
        return product**0.25

    @property
    def weakest_layer(self) -> ComprehensionLayer:
        """Identify the weakest layer of comprehension."""
        min_value = min(self.lexical, self.syntactic, self.semantic, self.pragmatic)
        if self.lexical == min_value:
            return ComprehensionLayer.LEXICAL
        elif self.syntactic == min_value:
            return ComprehensionLayer.SYNTACTIC
        elif self.semantic == min_value:
            return ComprehensionLayer.SEMANTIC
        else:
            return ComprehensionLayer.PRAGMATIC

    def meets_threshold(
        self,
        lexical: float = 0.9,
        syntactic: float = 0.8,
        semantic: float = 0.7,
        pragmatic: float = 0.6,
    ) -> bool:
        """Check if all layers meet their respective thresholds.

        Default thresholds reflect that higher layers are more uncertain
        and have naturally lower confidence floors.
        """
        return (
            self.lexical >= lexical
            and self.syntactic >= syntactic
            and self.semantic >= semantic
            and self.pragmatic >= pragmatic
        )


@dataclass(frozen=True)
class LanguageComprehension:
    """Multi-layer language comprehension result.

    Represents the result of comprehending text in a source language,
    with confidence levels at each layer of understanding.

    Attributes:
        text: The source text being comprehended.
        language: ISO 639-1 language code (e.g., 'ru' for Russian).
        confidence: Multi-layer confidence assessment.
        tokens: Number of tokens/words in the text.
        unknown_words: List of words not confidently understood.
        ambiguities: List of structural or semantic ambiguities detected.
        cultural_references: Cultural references that require context.
    """

    text: str
    language: str = "ru"
    confidence: ConfidenceLevels = field(
        default_factory=lambda: ConfidenceLevels(lexical=0.0, syntactic=0.0, semantic=0.0, pragmatic=0.0)
    )
    tokens: int = 0
    unknown_words: tuple[str, ...] = ()
    ambiguities: tuple[str, ...] = ()
    cultural_references: tuple[str, ...] = ()

    @property
    def lexical_coverage(self) -> float:
        """Percentage of words confidently understood."""
        if self.tokens == 0:
            return 0.0
        return 1.0 - (len(self.unknown_words) / self.tokens)

    @property
    def is_publishable(self) -> bool:
        """Check if comprehension is reliable enough to act on."""
        return self.confidence.meets_threshold()

    @property
    def needs_clarification(self) -> bool:
        """Check if text has ambiguities that need human review."""
        return len(self.ambiguities) > 0 or len(self.cultural_references) > 0


@dataclass(frozen=True)
class StyleTransferResult:
    """Result of style transfer between languages.

    Preserves the voice/style of the original author while
    transferring content to target language.

    Attributes:
        source_text: Original text in source language.
        target_text: Translated text in target language.
        source_language: ISO 639-1 code for source.
        target_language: ISO 639-1 code for target.
        voice_preservation: Confidence that author's voice is preserved [0,1].
        formality_match: How well formality level is preserved [0,1].
        idiom_handling: Quality of idiom/metaphor translation [0,1].
        notes: Any notes about translation choices.
    """

    source_text: str
    target_text: str
    source_language: str = "en"
    target_language: str = "ru"
    voice_preservation: float = 0.0
    formality_match: float = 0.0
    idiom_handling: float = 0.0
    notes: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        """Validate all scores are in [0, 1]."""
        for score_name in ["voice_preservation", "formality_match", "idiom_handling"]:
            value = getattr(self, score_name)
            if not 0.0 <= value <= 1.0:
                raise ValueError(f"{score_name} must be in [0, 1], got {value}")

    @property
    def overall_quality(self) -> float:
        """Overall style transfer quality (geometric mean)."""
        product = self.voice_preservation * self.formality_match * self.idiom_handling
        return product ** (1 / 3)

    @property
    def is_acceptable(self) -> bool:
        """Check if style transfer meets quality threshold (>= 0.7)."""
        return self.overall_quality >= 0.7
