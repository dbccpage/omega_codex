"""Constants for Claim Hygiene Linter (U22).

AuthorityEffect: None.
"""
from __future__ import annotations

import re

# Banned link patterns in markdown files
BANNED_LINK_PATTERNS = [
    re.compile(r"file:///[^\s\)\"\'>]+", re.IGNORECASE),
    re.compile(r"\.gemini/[^\s\)\"\'>]+", re.IGNORECASE),
    re.compile(r"[A-Za-z]:[/\\][^\s\)\"\'>]+"),
    re.compile(r"/Users/[^\s\)\"\'>]+"),
]

# Forbidden hype verbs and superlatives (unless explicitly fenced or justified)
FORBIDDEN_HYPE_WORDS = (
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
)

# Regex to detect historical context where past claims/doctrine are fenced
HISTORICAL_FENCE_PATTERN = re.compile(
    r"(STALE_RULE|historical|former|superseded|not a live promotion)",
    re.IGNORECASE,
)
