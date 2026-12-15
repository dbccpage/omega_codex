"""
--- yaml
title: image_forensics
file_name: image_forensics.py
file_location: ~/anomalon/anomalon_kernel/application/services/analysis/image_forensics.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Image Forensics Analysis Module

Detects signs of image manipulation, AI generation, and editing using:
- EXIF metadata analysis
- JPEG quantization table analysis
- Error Level Analysis (ELA)
- Noise pattern analysis
- Color histogram analysis
- Software signature detection
"""

import hashlib
import logging
import math
import struct
from dataclasses import dataclass, field
from datetime import datetime
from io import BytesIO
from typing import Any, Dict, List, Optional, Tuple, Union

from PIL import Image, ImageChops, ImageFilter, ImageStat
from PIL.ExifTags import GPSTAGS, TAGS

# Module logger for internal error tracking
_log = logging.getLogger(__name__)


@dataclass
class ForensicsResult:
    """Results from image forensics analysis."""

    # Basic info
    width: int = 0
    height: int = 0
    format: str = ""
    mode: str = ""
    file_size: int = 0

    # Hashes
    md5_hash: str = ""
    sha256_hash: str = ""
    perceptual_hash: str = ""

    # EXIF Analysis
    has_exif: bool = False
    exif_data: Dict[str, str] = field(default_factory=dict)
    camera_make: str = ""
    camera_model: str = ""
    software_used: str = ""
    date_taken: Optional[datetime] = None
    date_modified: Optional[datetime] = None
    gps_latitude: Optional[float] = None
    gps_longitude: Optional[float] = None

    # Manipulation Detection
    manipulation_score: float = 0.0  # 0-1, higher = more likely manipulated
    manipulation_indicators: List[str] = field(default_factory=list)

    # JPEG-specific
    is_jpeg: bool = False
    jpeg_quality: int = 0
    quantization_tables: List[List[int]] = field(default_factory=list)
    known_software_signature: str = ""
    double_compression_detected: bool = False

    # ELA (Error Level Analysis)
    ela_score: float = 0.0
    ela_suspicious_regions: int = 0

    # Noise Analysis
    noise_level: float = 0.0
    noise_uniformity: float = 0.0
    noise_pattern_suspicious: bool = False

    # Color Analysis
    color_histogram_anomaly: bool = False
    color_distribution_score: float = 0.0

    # AI Detection Indicators
    ai_generation_indicators: List[str] = field(default_factory=list)
    ai_probability: float = 0.0

    # Metadata Consistency
    metadata_stripped: bool = False
    metadata_inconsistencies: List[str] = field(default_factory=list)


# Known JPEG quantization tables for software identification
KNOWN_QUANTIZATION_SIGNATURES = {
    # Standard Photoshop quality levels
    "photoshop_12": [1, 1, 1, 1, 1, 1, 1, 1],  # Quality 12 (max)
    "photoshop_10": [2, 1, 1, 2, 2, 4, 5, 6],  # Quality 10
    # Standard GIMP
    "gimp_high": [2, 1, 1, 2, 3, 5, 6, 7],
    # iPhone default
    "iphone": [3, 2, 2, 3, 5, 8, 10, 12],
    # Android default
    "android": [4, 3, 3, 4, 6, 9, 11, 13],
    # AI generators often use specific quality settings
    "midjourney_v5": [2, 2, 2, 2, 3, 4, 5, 6],
    "dalle_3": [3, 2, 2, 3, 4, 5, 6, 7],
    "stable_diffusion": [2, 2, 2, 3, 3, 4, 5, 6],
}

# Software that strips EXIF (suspicious for profile photos)
EXIF_STRIPPING_SOFTWARE = [
    "photoshop",
    "gimp",
    "lightroom",
    "canva",
    "remove.bg",
    "faceapp",
]


def analyze_image(image_data: bytes) -> ForensicsResult:
    """
    Perform comprehensive forensics analysis on image data.

    Args:
        image_data: Raw image bytes

    Returns:
        ForensicsResult with all analysis data
    """
    result = ForensicsResult()
    result.file_size = len(image_data)

    # Compute hashes (MD5 used for fingerprinting only, not security)
    result.md5_hash = hashlib.md5(image_data, usedforsecurity=False).hexdigest()
    result.sha256_hash = hashlib.sha256(image_data).hexdigest()

    try:
        img = Image.open(BytesIO(image_data))
        result.width = img.width
        result.height = img.height
        result.format = img.format or "UNKNOWN"
        result.mode = img.mode

        # EXIF Analysis
        _analyze_exif(img, result)

        # JPEG-specific analysis
        if result.format == "JPEG":
            result.is_jpeg = True
            _analyze_jpeg(image_data, result)

        # Error Level Analysis
        _perform_ela(img, result)

        # Noise Analysis
        _analyze_noise(img, result)

        # Color Analysis
        _analyze_colors(img, result)

        # AI Detection
        _detect_ai_indicators(img, result)

        # Compute perceptual hash
        result.perceptual_hash = _compute_phash(img)

        # Calculate overall manipulation score
        _calculate_manipulation_score(result)

    except Exception:
        # Log full error for internal debugging, but expose only sanitized message
        _log.exception("Exception during image forensics analysis")
        result.manipulation_indicators.append("Image analysis failed: internal error.")

    return result


def _parse_gps_coordinate(coord_data: Tuple[Any, ...], ref_data: str) -> float:
    """Parse GPS coordinate from EXIF data."""
    coord = float(coord_data[0]) + float(coord_data[1]) / 60 + float(coord_data[2]) / 3600
    return -coord if ref_data in ("S", "W") else coord


def _process_exif_gps(gps_value: Dict[int, Any], result: ForensicsResult) -> None:
    """Process GPS information from EXIF."""
    gps_data: Dict[Union[str, int], Any] = {
        GPSTAGS.get(gps_tag_id, gps_tag_id): val for gps_tag_id, val in gps_value.items()
    }

    if "GPSLatitude" in gps_data and "GPSLatitudeRef" in gps_data:
        result.gps_latitude = _parse_gps_coordinate(gps_data["GPSLatitude"], gps_data["GPSLatitudeRef"])

    if "GPSLongitude" in gps_data and "GPSLongitudeRef" in gps_data:
        result.gps_longitude = _parse_gps_coordinate(gps_data["GPSLongitude"], gps_data["GPSLongitudeRef"])


def _process_exif_date(tag: str, value: Any, result: ForensicsResult) -> None:
    """Process date fields from EXIF."""
    try:
        dt = datetime.strptime(str(value), "%Y:%m:%d %H:%M:%S")
        if tag == "DateTimeOriginal":
            result.date_taken = dt
        else:
            result.date_modified = dt
    except (ValueError, TypeError):
        # Ignore malformed or missing EXIF date fields; not all images have standard-compliant dates
        pass


def _serialize_exif_value(value: Any) -> str:
    """Convert EXIF value to serializable string."""
    if isinstance(value, bytes):
        return value.decode("utf-8", errors="ignore")
    elif hasattr(value, "numerator"):
        return str(float(value))
    else:
        return str(value)


def _process_exif_software(value: Any, result: ForensicsResult) -> None:
    """Process Software EXIF tag."""
    result.software_used = str(value).lower()
    if any(sw in result.software_used for sw in EXIF_STRIPPING_SOFTWARE):
        result.manipulation_indicators.append(f"Edited with {result.software_used}")


def _store_exif_value(tag: Union[str, int], value: Any, parsed: Dict[str, str]) -> None:
    """Store serializable EXIF value in parsed dict."""
    try:
        parsed[str(tag)] = _serialize_exif_value(value)
    except (ValueError, TypeError, UnicodeDecodeError) as e:
        _log.warning("Skipping EXIF value for tag '%s': could not serialize (%s: %s)", tag, type(e).__name__, e)


# Tag dispatcher mapping tag names to handler functions
_EXIF_TAG_HANDLERS: Dict[str, str] = {
    "Make": "camera_make",
    "Model": "camera_model",
}


def _process_exif_tag(tag: Union[str, int], value: Any, result: ForensicsResult, parsed: Dict[str, str]) -> None:
    """Process a single EXIF tag."""
    tag_str = str(tag) if isinstance(tag, int) else tag

    # Handle attribute-setting tags
    if tag_str in _EXIF_TAG_HANDLERS:
        setattr(result, _EXIF_TAG_HANDLERS[tag_str], str(value))
    elif tag_str == "Software":
        _process_exif_software(value, result)
    elif tag_str in ("DateTimeOriginal", "DateTime"):
        _process_exif_date(tag_str, value, result)
    elif tag_str == "GPSInfo":
        _process_exif_gps(value, result)

    _store_exif_value(tag, value, parsed)


def _validate_exif_metadata(result: ForensicsResult) -> None:
    """Validate EXIF metadata for inconsistencies."""
    if result.date_taken and result.date_modified and result.date_modified < result.date_taken:
        result.metadata_inconsistencies.append("Modified date before taken date")

    if not result.camera_make and not result.camera_model:
        result.manipulation_indicators.append("EXIF present but no camera info")


def _analyze_exif(img: Image.Image, result: ForensicsResult) -> None:
    """Extract and analyze EXIF metadata."""
    try:
        exif_data = img.getexif()
        if not exif_data:
            result.metadata_stripped = True
            result.manipulation_indicators.append("No EXIF data - possibly stripped")
            return

        result.has_exif = True
        parsed: Dict[str, str] = {}

        for tag_id, value in exif_data.items():
            tag = TAGS.get(tag_id, tag_id)
            _process_exif_tag(tag, value, result, parsed)

        result.exif_data = parsed
        _validate_exif_metadata(result)

    except Exception:
        result.metadata_stripped = True


def _parse_quantization_table(qt_data: bytes, idx: int) -> Tuple[List[int], int]:
    """Parse a single quantization table from JPEG data."""
    precision = (qt_data[idx] >> 4) & 0x0F
    table_size = 64 if precision == 0 else 128
    qt = (
        list(qt_data[idx + 1 : idx + 1 + table_size])
        if precision == 0
        else list(struct.unpack(">" + "H" * 64, qt_data[idx + 1 : idx + 1 + table_size]))
    )
    return qt[:8], 1 + table_size


def _check_qt_signatures(result: ForensicsResult) -> None:
    """Check quantization table against known software signatures."""
    if not result.quantization_tables:
        return

    avg_q = sum(result.quantization_tables[0]) / len(result.quantization_tables[0])
    result.jpeg_quality = max(1, min(100, int(100 - (avg_q - 1) * 2)))

    for name, sig in KNOWN_QUANTIZATION_SIGNATURES.items():
        if result.quantization_tables[0][: len(sig)] == sig:
            result.known_software_signature = name
            if any(ai in name for ai in ("midjourney", "dalle", "stable_diffusion")):
                result.ai_generation_indicators.append(f"QT matches {name}")
            break


def _process_dqt_marker(data: BytesIO, result: ForensicsResult) -> None:
    """Process DQT (Define Quantization Table) marker."""
    length = struct.unpack(">H", data.read(2))[0] - 2
    qt_data = data.read(length)

    idx = 0
    while idx < len(qt_data):
        qt, offset = _parse_quantization_table(qt_data, idx)
        result.quantization_tables.append(qt)
        idx += offset

    _check_qt_signatures(result)


def _skip_jpeg_marker(data: BytesIO) -> bool:
    """Skip a JPEG marker segment. Returns False if skip failed."""
    try:
        data.read(struct.unpack(">H", data.read(2))[0] - 2)
        return True
    except (struct.error, OSError):
        return False


def _analyze_jpeg(image_data: bytes, result: ForensicsResult) -> None:
    """Analyze JPEG-specific data including quantization tables."""
    try:
        data = BytesIO(image_data)
        data.read(2)  # Skip SOI marker

        while True:
            marker = data.read(2)
            if len(marker) < 2 or marker[0] != 0xFF:
                break

            marker_type = marker[1]

            if marker_type == 0xDB:  # DQT - Define Quantization Table
                _process_dqt_marker(data, result)
            elif marker_type not in (0xD8, 0xD9, 0x00):
                if not _skip_jpeg_marker(data):
                    break
            else:
                break

    except Exception as e:
        # JPEG quantization analysis is best-effort; continue with other forensics if this fails
        _log.debug("JPEG quantization analysis failed: %s", e)


def _get_max_diff_from_extrema(extrema: Any) -> int:
    """Extract maximum difference value from image extrema."""
    first_elem = extrema[0]
    if isinstance(first_elem, tuple):
        # Multi-channel: tuple of (min, max) tuples
        return max(ex[1] for ex in extrema if isinstance(ex, tuple))
    # Single channel: (min, max)
    return int(extrema[1])  # type: ignore[arg-type]


def _count_suspicious_pixels(diff: Image.Image, threshold: int = 128) -> Tuple[int, int]:  # Midpoint of 8-bit pixel range (0-255). Standard binarization threshold.
    """Count pixels above threshold. Returns (suspicious_count, total_pixels)."""
    diff_gray = diff.convert("L")
    pixel_data: List[int] = list(diff_gray.getdata())  # type: ignore[arg-type]
    suspicious = sum(1 for p in pixel_data if p > threshold)
    total_pixels = diff_gray.width * diff_gray.height
    return suspicious, total_pixels


def _analyze_ela_diff(diff: Image.Image, result: ForensicsResult) -> None:
    """Analyze amplified difference image for ELA results."""
    stat = ImageStat.Stat(diff)
    result.ela_score = sum(stat.mean) / (3 * 255)  # Normalize to 0-1

    suspicious, total_pixels = _count_suspicious_pixels(diff)
    result.ela_suspicious_regions = suspicious

    # HEURISTIC: 5% suspicious pixels triggers investigation. Typical for ELA analysis.
    if suspicious / total_pixels > 0.05:
        result.manipulation_indicators.append(f"ELA shows {suspicious} suspicious pixels")


def _perform_ela(img: Image.Image, result: ForensicsResult) -> None:
    """
    Perform Error Level Analysis.

    ELA works by re-saving the image at a known quality and comparing.
    Edited regions will show different error levels than original regions.
    """
    try:
        if img.mode != "RGB":
            img = img.convert("RGB")

        # ELA standard: resave at 95% JPEG quality per Neal Krawetz methodology
        buffer = BytesIO()
        img.save(buffer, format="JPEG", quality=95)
        buffer.seek(0)
        resaved = Image.open(buffer)

        # Calculate and amplify difference
        diff = ImageChops.difference(img, resaved)
        max_diff = _get_max_diff_from_extrema(diff.getextrema())

        if max_diff > 0:
            scale = 255.0 / max_diff
            diff = diff.point(lambda x: x * scale)
            _analyze_ela_diff(diff, result)

    except Exception as e:
        # ELA processing is best-effort; allows forensics to continue with other analyses
        _log.debug("ELA analysis failed: %s", e)


def _analyze_noise(img: Image.Image, result: ForensicsResult) -> None:
    """
    Analyze noise patterns in the image.

    AI-generated images often have different noise characteristics:
    - More uniform noise distribution
    - Lack of sensor-specific noise patterns
    - Unusual noise in flat color regions
    """
    try:
        if img.mode != "RGB":
            img = img.convert("RGB")

        # Noise extraction: radius=2 is standard for separating signal from noise
        blurred = img.filter(ImageFilter.GaussianBlur(radius=2))
        noise = ImageChops.difference(img, blurred)

        # Analyze noise statistics
        stat = ImageStat.Stat(noise)
        result.noise_level = sum(stat.mean) / (3 * 255)

        # Check noise uniformity (AI images tend to have very uniform noise)
        stddevs = stat.stddev
        if len(stddevs) >= 3:
            avg_stddev = sum(stddevs) / 3
            variance_of_stddev = sum((s - avg_stddev) ** 2 for s in stddevs) / 3
            result.noise_uniformity = 1.0 / (1.0 + variance_of_stddev)

            # AI-generated images tend to have >95% noise uniformity (synthetic texture)
            if result.noise_uniformity > 0.95:
                result.noise_pattern_suspicious = True
                result.ai_generation_indicators.append("Unusually uniform noise pattern")

        # Very low noise in a "photo" is suspicious (over-processed)
        if result.noise_level < 0.005:
            result.manipulation_indicators.append("Suspiciously low noise level")

    except Exception as e:
        # Noise analysis is best-effort; allows forensics to continue with other analyses
        _log.debug("Noise analysis failed: %s", e)


def _count_histogram_gaps(hist: List[int]) -> int:
    """Count gaps in histogram (sign of manipulation)."""
    gaps = 0
    in_gap = False
    for count in hist[10:246]:  # Ignore extremes
        if count == 0:
            if not in_gap:
                gaps += 1
                in_gap = True
        else:
            in_gap = False
    return gaps


def _calc_histogram_entropy(hist: List[int], total_pixels: int) -> float:
    """Calculate entropy of histogram."""
    return sum(-((count / total_pixels) * math.log2(count / total_pixels)) for count in hist if count > 0)


def _analyze_colors(img: Image.Image, result: ForensicsResult) -> None:
    """
    Analyze color distribution and histogram.

    Edited images often show:
    - Unnatural color distributions
    - Gaps in histograms
    - Over-saturated or clipped colors
    """
    try:
        if img.mode != "RGB":
            img = img.convert("RGB")

        histogram = img.histogram()
        r_hist, g_hist, b_hist = histogram[0:256], histogram[256:512], histogram[512:768]

        # Check for gaps in histogram
        total_gaps = sum(_count_histogram_gaps(h) for h in (r_hist, g_hist, b_hist))
        if total_gaps > 30:
            result.color_histogram_anomaly = True
            result.manipulation_indicators.append(f"Color histogram has {total_gaps} gaps")

        # Calculate color distribution score (entropy)
        total_pixels = sum(r_hist)
        entropies = [_calc_histogram_entropy(h, total_pixels) for h in (r_hist, g_hist, b_hist)]
        result.color_distribution_score = sum(entropies) / (3 * 8)

    except Exception as e:
        # Color analysis is best-effort; allows forensics to continue with other analyses
        _log.debug("Color analysis failed: %s", e)


def _detect_ai_indicators(img: Image.Image, result: ForensicsResult) -> None:
    """
    Detect specific indicators of AI-generated images.
    """
    # Common AI image characteristics:

    # 1. Perfect symmetry in faces (AI tends to generate symmetric faces)
    # Would need face detection - skip for now

    # 2. Unusual aspect ratios (many AI tools use specific ratios)
    aspect = img.width / img.height if img.height > 0 else 0
    # Common AI model output aspect ratios (DALL-E, Midjourney, SD)
    ai_aspects = [1.0, 1.5, 0.667, 1.778, 0.5625]
    for ai_aspect in ai_aspects:
        if abs(aspect - ai_aspect) < 0.01:
            result.ai_generation_indicators.append(f"Common AI aspect ratio: {aspect:.3f}")
            break

    # 3. Specific resolutions used by AI tools
    ai_resolutions = [
        (512, 512),
        (768, 768),
        (1024, 1024),  # Stable Diffusion
        (1024, 1792),
        (1792, 1024),  # DALL-E 3
        (1024, 1024),
        (1456, 816),  # Midjourney
    ]
    if (img.width, img.height) in ai_resolutions:
        result.ai_generation_indicators.append(f"Common AI resolution: {img.width}x{img.height}")

    # 4. Missing EXIF + specific characteristics
    if result.metadata_stripped and result.noise_uniformity > 0.9:
        result.ai_generation_indicators.append("No EXIF + uniform noise (AI signature)")

    # HEURISTIC: Weighted indicator sum. Weights reflect relative diagnostic value.
    indicator_weights = {
        "QT matches": 0.3,
        "uniform noise": 0.2,
        "AI aspect ratio": 0.1,
        "AI resolution": 0.15,
        "No EXIF": 0.1,
    }

    score = 0.0
    for indicator in result.ai_generation_indicators:
        for key, weight in indicator_weights.items():
            if key.lower() in indicator.lower():
                score += weight

    result.ai_probability = min(1.0, score)


def _compute_phash(img: Image.Image) -> str:
    """Compute perceptual hash of image."""
    try:
        # Perceptual hash: 32x32 is industry standard (ImageHash library convention)
        img = img.convert("L").resize((32, 32), Image.Resampling.LANCZOS)

        # Compute DCT (simplified - just use pixel differences)
        pixels = list(img.getdata())
        avg = sum(pixels) / len(pixels)

        # Generate hash based on pixels above/below average
        bits = "".join("1" if p > avg else "0" for p in pixels[:64])
        return hex(int(bits, 2))[2:].zfill(16)
    except Exception:
        return ""


def _calculate_manipulation_score(result: ForensicsResult) -> None:
    """Calculate overall manipulation probability score."""
    score = 0.0

    # EXIF factors
    score += 0.15 if result.metadata_stripped else 0
    score += 0.1 * len(result.metadata_inconsistencies)

    # ELA factors
    score += min(0.3, result.ela_score * 2) if result.ela_score > 0.1 else 0

    # Noise factors
    score += 0.15 if result.noise_pattern_suspicious else 0
    score += 0.1 if result.noise_level < 0.005 else 0

    # Color factors
    score += 0.1 if result.color_histogram_anomaly else 0

    # Software signatures
    software_scores = {
        "photoshop": 0.2,
        "midjourney": 0.4,
        "dalle": 0.4,
        "stable_diffusion": 0.4,
    }
    if result.known_software_signature:
        sig_lower = result.known_software_signature.lower()
        score += next((v for k, v in software_scores.items() if k in sig_lower), 0)

    # AI indicators and other manipulation indicators
    score += result.ai_probability * 0.3 + 0.05 * len(result.manipulation_indicators)

    result.manipulation_score = min(1.0, score)


def analyze_for_scam_detection(image_data: bytes) -> dict:
    """
    Simplified analysis for scam detection use case.

    Returns a dict with key findings relevant to profile authenticity.
    """
    result = analyze_image(image_data)

    return {
        "is_likely_authentic": result.manipulation_score < 0.3 and result.ai_probability < 0.3,
        "manipulation_score": result.manipulation_score,
        "ai_probability": result.ai_probability,
        "has_camera_info": bool(result.camera_make or result.camera_model),
        "has_gps": result.gps_latitude is not None,
        "metadata_stripped": result.metadata_stripped,
        "editing_software_detected": bool(result.software_used),
        "software_name": result.software_used,
        "red_flags": result.manipulation_indicators + result.ai_generation_indicators,
        "dimensions": f"{result.width}x{result.height}",
        "file_size_kb": result.file_size // 1024,
    }
