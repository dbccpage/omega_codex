"""
Domain Rules — Rules context and governance for engine processes.

This module provides:
1. RulesContext and related types for engine rule loading
2. Re-exports of lambda loader from infrastructure (for backward compatibility)

The lambda loader has moved to infrastructure/lambda_loader/. Direct imports
should use that path. Re-exports here are for backward compatibility only.

version: 0.4.0
"""

from __future__ import annotations

__all__ = [
    # Rules context (front-gate for engine rule loading) - DOMAIN
    "Rule",
    "RuleFamily",
    "RulesContext",
    "load_rules_context",
    "RULES_REGISTRY_PATH",
    # Lambda loading - re-exported from INFRASTRUCTURE (backward compat)
    "load_lambda",
    "load_lambda_by_path",
    "cache_size",
    "clear_cache",
    "LambdaEntrypoint",
    "LAMBDA_DIR",
    "ALLOWED_LAMBDA_PREFIXES",
]

# Domain exports - rules context
from anomalon_kernel.domain.rules.rules_context import (
    Rule,
    RuleFamily,
    RulesContext,
    load_rules_context,
    RULES_REGISTRY_PATH,
)

# Infrastructure re-exports - lambda loader (backward compat)
# Prefer: from anomalon_kernel.infrastructure.lambda_loader import ...
from anomalon_kernel.infrastructure.lambda_loader import (
    load_lambda,
    load_lambda_by_path,
    cache_size,
    clear_cache,
    LambdaEntrypoint,
    LAMBDA_DIR,
    ALLOWED_LAMBDA_PREFIXES,
)
