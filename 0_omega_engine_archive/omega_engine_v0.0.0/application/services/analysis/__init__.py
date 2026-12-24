"""
Analysis modules for the scam detection system.
"""

from .image_forensics import ForensicsResult, analyze_for_scam_detection, analyze_image

__all__ = ["analyze_image", "analyze_for_scam_detection", "ForensicsResult"]
