#!/usr/bin/env python3
"""Domain models, schemas, and policy definitions for agent-system A00 inventory.

Decomposed into pure Clean Architecture modules under domain/packaging:
- constants: Policy constants, hash modes, regexes, and quarantine lists
- enums: AssetDisposition, RuleDisposition, ContentHashMode, RuleSurface
- value_objects: AssetEntry, ValidationFinding, SourceAssetLockEntry
- errors: PackagingDomainError, QuarantineViolationError, InventoryValidationError
- protocols: InventoryScannerProtocol, InventoryValidatorProtocol, InventoryRendererProtocol

AuthorityEffect: None.
"""

from __future__ import annotations

from anomalon.omega_engine.operations.domain.packaging.constants import (
    A00_TOOLING_EXCLUDED_PATHS,
    ASSET_DISPOSITION_OVERRIDES,
    ASSET_DISPOSITIONS,
    AUTHORITY_REVIEW_CANDIDATE_RE,
    BASE_IGNORED_PATHS,
    BASE_TRACKED_PATHS,
    CANONICAL_LF_HASH_MODE,
    CLAUDE_A00_OVERRIDE,
    CLAUDE_NARROWED_RULE_RANGES,
    CLAUDE_PRESERVED_ORIGINAL_TARGET,
    CONTAINMENT_ROOT_METADATA,
    CONTAINMENT_TARGET_OVERRIDES,
    CONTENT_HASH_MODES,
    EXACT_RAW_HASH_MODE,
    EXCLUDED_PROVIDER_RUNTIME_ROOTS,
    FENCE_RE,
    FILESYSTEM_PROVIDER_EXACT_PATHS,
    FILESYSTEM_PROVIDER_ROOTS,
    GENERIC_CONSUMER_TOKENS,
    HEADING_RE,
    LIST_RE,
    LIVE_SURFACE_ALLOWED_DIRECTORIES,
    LIVE_SURFACE_ALLOWED_FILES,
    LIVE_SURFACE_ROOTS,
    LOCK_SELF_VERIFICATION_NOTE,
    MALFORMED_CLAUDE_AGENTS,
    MARKDOWN_SUFFIXES,
    OUTPUT_NAMES,
    POLICY,
    QUARANTINE_AGENTS,
    QUARANTINE_SKILLS,
    QUOTE_RE,
    REVIEWED_RULE_SHA256,
    REVIEWED_RULE_SHA256_OVERRIDES,
    RULE_DISPOSITIONS,
    RULE_SURFACES,
    SCHEMA_VERSION,
    SENSITIVE_KEY_RE,
    TABLE_DELIMITER_RE,
    TEXT_SUFFIXES,
    THEMATIC_RE,
    UNAVAILABLE_SKILL_ROUTES,
)
from anomalon.omega_engine.operations.domain.packaging.enums import (
    AssetDisposition,
    ContentHashMode,
    RuleDisposition,
    RuleSurface,
)
from anomalon.omega_engine.operations.domain.packaging.errors import (
    InventoryValidationError,
    PackagingDomainError,
    QuarantineViolationError,
)
from anomalon.omega_engine.operations.domain.packaging.protocols import (
    InventoryRendererProtocol,
    InventoryScannerProtocol,
    InventoryValidatorProtocol,
)
from anomalon.omega_engine.operations.domain.packaging.value_objects import (
    AssetEntry,
    SourceAssetLockEntry,
    ValidationFinding,
)

__all__ = [
    "A00_TOOLING_EXCLUDED_PATHS",
    "ASSET_DISPOSITION_OVERRIDES",
    "ASSET_DISPOSITIONS",
    "AUTHORITY_REVIEW_CANDIDATE_RE",
    "AssetDisposition",
    "AssetEntry",
    "BASE_IGNORED_PATHS",
    "BASE_TRACKED_PATHS",
    "CANONICAL_LF_HASH_MODE",
    "CLAUDE_A00_OVERRIDE",
    "CLAUDE_NARROWED_RULE_RANGES",
    "CLAUDE_PRESERVED_ORIGINAL_TARGET",
    "CONTAINMENT_ROOT_METADATA",
    "CONTAINMENT_TARGET_OVERRIDES",
    "CONTENT_HASH_MODES",
    "ContentHashMode",
    "EXACT_RAW_HASH_MODE",
    "EXCLUDED_PROVIDER_RUNTIME_ROOTS",
    "FENCE_RE",
    "FILESYSTEM_PROVIDER_EXACT_PATHS",
    "FILESYSTEM_PROVIDER_ROOTS",
    "GENERIC_CONSUMER_TOKENS",
    "HEADING_RE",
    "InventoryRendererProtocol",
    "InventoryScannerProtocol",
    "InventoryValidationError",
    "InventoryValidatorProtocol",
    "LIST_RE",
    "LIVE_SURFACE_ALLOWED_DIRECTORIES",
    "LIVE_SURFACE_ALLOWED_FILES",
    "LIVE_SURFACE_ROOTS",
    "LOCK_SELF_VERIFICATION_NOTE",
    "MALFORMED_CLAUDE_AGENTS",
    "MARKDOWN_SUFFIXES",
    "OUTPUT_NAMES",
    "POLICY",
    "PackagingDomainError",
    "QUARANTINE_AGENTS",
    "QUARANTINE_SKILLS",
    "QUOTE_RE",
    "QuarantineViolationError",
    "REVIEWED_RULE_SHA256",
    "REVIEWED_RULE_SHA256_OVERRIDES",
    "RULE_DISPOSITIONS",
    "RULE_SURFACES",
    "RuleDisposition",
    "RuleSurface",
    "SCHEMA_VERSION",
    "SENSITIVE_KEY_RE",
    "SourceAssetLockEntry",
    "TABLE_DELIMITER_RE",
    "TEXT_SUFFIXES",
    "THEMATIC_RE",
    "UNAVAILABLE_SKILL_ROUTES",
    "ValidationFinding",
]
