"""
--- yaml
title: face_comparison
file_name: face_comparison.py
file_location: ~/anomalon/anomalon_kernel/application/services/analysis/face_comparison.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Face Comparison Analysis using Claude Vision API.

Compares multiple images to determine if they show the same person,
providing detailed analysis of facial features and confidence scores.

Refactored to OOP with abstract base class for extensibility.
"""

import base64
import json
from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional

import anthropic
from anthropic.types import TextBlock

from ..logging_config import get_logger
from ..settings import get_settings

log = get_logger(__name__)


# =============================================================================
# Data Classes
# =============================================================================


@dataclass
class ImageInput:
    """Represents an image to be analyzed."""

    image_data: bytes
    mime_type: str = "image/jpeg"
    label: Optional[str] = None

    def to_base64(self) -> str:
        """Encode image bytes to base64 string."""
        return base64.standard_b64encode(self.image_data).decode("utf-8")

    def get_media_type(self) -> str:
        """Convert MIME type to Anthropic-compatible media type."""
        mime_map = {
            "image/jpeg": "image/jpeg",
            "image/jpg": "image/jpeg",
            "image/png": "image/png",
            "image/gif": "image/gif",
            "image/webp": "image/webp",
        }
        return mime_map.get(self.mime_type.lower(), "image/jpeg")


@dataclass
class AnalysisResult:
    """Base result class for image analysis."""

    success: bool = False
    error: Optional[str] = None
    message: Optional[str] = None
    raw_response: Optional[str] = None


@dataclass
class FaceComparisonResult(AnalysisResult):
    """Results from face comparison analysis."""

    individual_analysis: List[Dict] = field(default_factory=list)
    pairwise_comparisons: List[Dict] = field(default_factory=list)
    identity_groups: List[Dict] = field(default_factory=list)
    overall_assessment: Optional[Dict] = None
    markdown_report: Optional[str] = None
    parsed: bool = True

    def to_dict(self) -> Dict[str, Any]:
        """Convert result to dictionary."""
        return {
            "success": self.success,
            "error": self.error,
            "message": self.message,
            "raw_response": self.raw_response,
            "individual_analysis": self.individual_analysis,
            "pairwise_comparisons": self.pairwise_comparisons,
            "identity_groups": self.identity_groups,
            "overall_assessment": self.overall_assessment,
            "markdown_report": self.markdown_report,
            "parsed": self.parsed,
        }


# =============================================================================
# Exceptions
# =============================================================================


class AnalysisError(Exception):
    """Base exception for analysis errors."""


class APIKeyError(AnalysisError):
    """Raised when API key is missing or invalid."""


class ImageValidationError(AnalysisError):
    """Raised when image validation fails."""


class APIRequestError(AnalysisError):
    """Raised when API request fails."""


# =============================================================================
# Abstract Base Class
# =============================================================================


class ImageAnalyzer(ABC):
    """
    Abstract base class for image analyzers.

    Provides common interface for different types of image analysis
    (face comparison, forensics, object detection, etc.)
    """

    def __init__(self, api_key: Optional[str] = None):
        """
        Initialize analyzer with optional API key.

        Args:
            api_key: API key for external services. If None, uses config.
        """
        self._api_key = api_key
        self._settings = get_settings()

    @property
    def api_key(self) -> Optional[str]:
        """Get the API key, falling back to config if not set."""
        return self._api_key or self._settings.anthropic_api_key

    @abstractmethod
    async def analyze(self, images: List[ImageInput]) -> AnalysisResult:
        """
        Perform analysis on the provided images.

        Args:
            images: List of ImageInput objects to analyze

        Returns:
            AnalysisResult with analysis data
        """

    @abstractmethod
    def validate_input(self, images: List[ImageInput]) -> None:
        """
        Validate input images before analysis.

        Args:
            images: List of ImageInput objects to validate

        Raises:
            ImageValidationError: If validation fails
        """


# =============================================================================
# Face Comparison Analyzer
# =============================================================================


class FaceComparisonAnalyzer(ImageAnalyzer):
    """
    Analyzer for comparing faces across multiple images.

    Uses Claude Vision API to determine if images show the same person,
    detecting potential catfishing and identity fraud.
    """

    MIN_IMAGES = 2
    MAX_IMAGES = 10
    MODEL = "claude-sonnet-4-20250514"
    MAX_TOKENS = 4096

    PROMPT_TEMPLATE = """You are an expert forensic analyst specializing in facial recognition and identity verification.

I'm providing you with {num_images} images that need to be compared to determine if they show the same person or different people.

Please analyze these images and provide:

1. **Individual Analysis**: For each image, describe:
   - Estimated age
   - Hair color and style
   - Eye color
   - Face shape
   - Skin tone
   - Any distinguishing features (moles, freckles, scars, etc.)
   - Image quality and lighting conditions

2. **Pairwise Comparisons**: For each pair of images, determine:
   - Are they the same person? (YES/NO)
   - Confidence level (0-100%)
   - Key similarities
   - Key differences

3. **Grouping**: Group the images by identity. For example:
   - Group A (Images 1, 3): Same person
   - Group B (Images 2, 4, 5): Same person (different from Group A)

4. **Overall Assessment**:
   - How many distinct individuals are shown?
   - Confidence in this assessment
   - Any red flags for potential catfishing/identity fraud

5. **Summary Table**: Create a markdown table showing all pairwise comparisons.

Please structure your response as JSON with the following format:
{{
    "individual_analysis": [
        {{
            "image_number": 1,
            "estimated_age": "30-35",
            "hair_color": "blonde",
            "hair_style": "shoulder length, wavy",
            "eye_color": "blue",
            "face_shape": "oval",
            "skin_tone": "fair",
            "distinguishing_features": ["small mole on left cheek"],
            "image_quality": "high",
            "notes": "Professional photo, good lighting"
        }}
    ],
    "pairwise_comparisons": [
        {{
            "image_a": 1,
            "image_b": 2,
            "same_person": true,
            "confidence": 95,
            "similarities": ["same eye color", "same face shape", "matching mole"],
            "differences": ["different lighting", "different hairstyle"]
        }}
    ],
    "identity_groups": [
        {{
            "group_id": "A",
            "images": [1, 2],
            "description": "Blonde woman, approximately 30 years old"
        }}
    ],
    "overall_assessment": {{
        "distinct_individuals": 2,
        "confidence": 98,
        "red_flags": ["Images from different identity groups mixed together"],
        "catfish_likelihood": "HIGH",
        "summary": "Two distinct individuals detected. Images 1-2 show one person, images 3-5 show a different person."
    }},
    "markdown_report": "| Comparison | Same Person | Confidence | Key Findings |\\n|---|---|---|---|\\n| 1 vs 2 | YES | 95% | Same person, different context |"
}}

Respond ONLY with valid JSON, no additional text."""

    def validate_input(self, images: List[ImageInput]) -> None:
        """
        Validate images meet requirements for face comparison.

        Args:
            images: List of ImageInput objects

        Raises:
            APIKeyError: If API key is not configured
            ImageValidationError: If images don't meet requirements
        """
        if not self.api_key:
            raise APIKeyError("Anthropic API key not configured. Please set ANTHROPIC_API_KEY in your .env file")

        if len(images) < self.MIN_IMAGES:
            raise ImageValidationError(f"At least {self.MIN_IMAGES} images required for comparison")

        if len(images) > self.MAX_IMAGES:
            raise ImageValidationError(f"Maximum {self.MAX_IMAGES} images allowed per comparison")

        for i, img in enumerate(images):
            if not img.image_data:
                raise ImageValidationError(f"Image {i + 1} has no data")

    def _build_message_content(self, images: List[ImageInput]) -> List[Dict[str, Any]]:
        """
        Build the message content array for the API request.

        Args:
            images: List of ImageInput objects

        Returns:
            List of content blocks for the API
        """
        content: List[Dict[str, Any]] = []

        for i, img in enumerate(images):
            label = img.label or f"Image {i + 1}"
            content.append({"type": "text", "text": f"--- {label} ---"})
            content.append(
                {
                    "type": "image",
                    "source": {"type": "base64", "media_type": img.get_media_type(), "data": img.to_base64()},
                }
            )

        # Add the analysis prompt
        content.append({"type": "text", "text": self.PROMPT_TEMPLATE.format(num_images=len(images))})

        return content

    def _parse_response(self, response_text: str) -> FaceComparisonResult:
        """
        Parse the API response into a structured result.

        Args:
            response_text: Raw response text from API

        Returns:
            FaceComparisonResult with parsed data
        """
        result = FaceComparisonResult(success=True, raw_response=response_text)

        try:
            # Find JSON in response (in case there's wrapper text)
            json_start = response_text.find("{")
            json_end = response_text.rfind("}") + 1

            if json_start >= 0 and json_end > json_start:
                json_str = response_text[json_start:json_end]
                parsed = json.loads(json_str)

                result.individual_analysis = parsed.get("individual_analysis", [])
                result.pairwise_comparisons = parsed.get("pairwise_comparisons", [])
                result.identity_groups = parsed.get("identity_groups", [])
                result.overall_assessment = parsed.get("overall_assessment")
                result.markdown_report = parsed.get("markdown_report")
                result.parsed = True
            else:
                result.parsed = False
                result.message = "Response received but could not locate JSON"

        except json.JSONDecodeError as e:
            log.warning("Failed to parse face comparison response as JSON", error=str(e))
            result.parsed = False
            result.message = "Response received but could not parse as structured JSON"

        return result

    async def analyze(self, images: List[ImageInput]) -> FaceComparisonResult:
        """
        Compare faces across multiple images.

        Args:
            images: List of ImageInput objects to analyze

        Returns:
            FaceComparisonResult with comparison data
        """
        try:
            self.validate_input(images)
        except APIKeyError as e:
            return FaceComparisonResult(
                success=False, error=str(e), message="Please set ANTHROPIC_API_KEY in your .env file"
            )
        except ImageValidationError as e:
            return FaceComparisonResult(success=False, error=str(e))

        try:
            client = anthropic.Anthropic(api_key=self.api_key)
            content = self._build_message_content(images)

            message = client.messages.create(
                model=self.MODEL,
                max_tokens=self.MAX_TOKENS,
                messages=[{"role": "user", "content": content}],  # type: ignore[arg-type, typeddict-item]
            )

            # Extract text from the first TextBlock in the response
            response_text = ""
            for block in message.content:
                if isinstance(block, TextBlock):
                    response_text = block.text
                    break

            if not response_text:
                return FaceComparisonResult(success=False, error="No text content in API response")

            return self._parse_response(response_text)

        except anthropic.APIError as e:
            log.error("Anthropic API error during face comparison", error=str(e))
            return FaceComparisonResult(success=False, error="Anthropic API error occurred during face comparison.")
        except Exception as e:
            log.error("Unexpected error during face comparison", error=str(e))
            return FaceComparisonResult(success=False, error="Internal error occurred during face comparison.")


# =============================================================================
# Convenience Functions (Backward Compatibility)
# =============================================================================

# Module-level analyzer instance for simple usage
_default_analyzer: Optional[FaceComparisonAnalyzer] = None


def _get_analyzer(api_key: Optional[str] = None) -> FaceComparisonAnalyzer:
    """Get or create the default analyzer instance."""
    global _default_analyzer
    if api_key:
        # Create new instance with specific key
        return FaceComparisonAnalyzer(api_key=api_key)
    if _default_analyzer is None:
        _default_analyzer = FaceComparisonAnalyzer()
    return _default_analyzer


async def compare_faces(images: List[Dict[str, Any]], api_key: Optional[str] = None) -> Dict[str, Any]:
    """
    Compare multiple images to determine if they show the same person.

    Backward-compatible function that wraps FaceComparisonAnalyzer.

    Args:
        images: List of dicts with 'image_data' (bytes), 'mime_type' (str),
                and optional 'label' (str)
        api_key: Optional Anthropic API key (uses config if not provided)

    Returns:
        Dict containing comparison results, confidence scores, and analysis
    """
    # Convert dict format to ImageInput objects
    image_inputs = [
        ImageInput(image_data=img["image_data"], mime_type=img.get("mime_type", "image/jpeg"), label=img.get("label"))
        for img in images
    ]

    analyzer = _get_analyzer(api_key)
    result = await analyzer.analyze(image_inputs)
    return result.to_dict()


async def compare_profile_images(
    profile_id: int, image_ids: List[int], db_session, api_key: Optional[str] = None
) -> Dict[str, Any]:
    """
    Compare images from a profile in the database.

    Args:
        profile_id: The profile ID
        image_ids: List of image IDs to compare
        db_session: SQLAlchemy database session
        api_key: Optional Anthropic API key

    Returns:
        Comparison results
    """
    from ..models import ProfileImage

    images = []
    for img_id in image_ids:
        image = db_session.get(ProfileImage, img_id)
        if image and image.image_data:
            images.append(
                ImageInput(
                    image_data=image.image_data, mime_type=image.mime_type or "image/jpeg", label=f"Image {img_id}"
                )
            )

    if len(images) < FaceComparisonAnalyzer.MIN_IMAGES:
        return {"error": f"Could not find at least {FaceComparisonAnalyzer.MIN_IMAGES} valid images", "success": False}

    analyzer = _get_analyzer(api_key)
    result = await analyzer.analyze(images)
    return result.to_dict()
