"""
--- yaml
title: constants
file_name: constants.py
file_location: ~/anomalon/anomalon_kernel/domain/constants.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from typing import Final

# --- Verdicts (Sovereign) ---
VERDICT_DIAMOND: Final[str] = "Diamond"
VERDICT_COAL: Final[str] = "Coal"
VERDICT_GOO: Final[str] = "Goo"
VERDICT_666: Final[str] = "666"

# --- Encodings & Formats ---
ENC_UTF8: Final[str] = "utf-8"
FMT_JSON: Final[str] = "json"
FMT_YAML: Final[str] = "yaml"
FMT_MD: Final[str] = "markdown"

# --- Kernel Paths ---
PATH_KERNEL: Final[str] = "anomalon_kernel"
PATH_INTELLIGENCE: Final[str] = ".intelligence"
PATH_KNOWLEDGE: Final[str] = ".intelligence/.knowledge"
PATH_RULES: Final[str] = ".rules"
PATH_PROMPTS: Final[str] = ".prompts"

# --- Network & APIs ---
URL_LOCALHOST_OLLAMA: Final[str] = "http://localhost:11434"
ENV_OLLAMA_BASE: Final[str] = "OLLAMA_BASE_URL"

# --- Logging & Status ---
LOG_INFO: Final[str] = "INFO"
LOG_WARN: Final[str] = "WARN"
LOG_ERROR: Final[str] = "ERROR"
# --- Witness ---
CONST_EMPTY_DAG: Final[str] = "EMPTY_DAG"
