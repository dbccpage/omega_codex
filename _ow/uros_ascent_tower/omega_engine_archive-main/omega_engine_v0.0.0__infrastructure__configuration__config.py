"""
--- yaml
title: Central Configuration
file_name: config.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/configuration/config.py
description: The single source of truth for application settings, mirroring .NET appsettings.
status: Crystallized
invariance_level: Tier 0 (Substrate)
substrate: Python
---

Rule 042: No hardcoded paths. All configuration flows from here.

Delegates to omega_engine.yaml via loader.py for pipeline/storage/model/rules
settings. Secrets remain in .env via os.getenv(). VertexConfig/Neo4jConfig stay
here because they are pure-env (credentials).
"""

from __future__ import annotations

import os
from dataclasses import dataclass
from pathlib import Path

from anomalon_kernel.infrastructure.configuration.loader import (
    KERNEL_ROOT,
    load_omega_config,
)

# Re-export for backward compat
REPO_ROOT = KERNEL_ROOT.parent

# Load YAML config once
_omega = load_omega_config()


@dataclass(frozen=True)
class PathConfig:
    # Root
    REPO_ROOT: Path = KERNEL_ROOT.parent

    # Intelligence Layer
    INTELLIGENCE_DIR: Path = KERNEL_ROOT / ".intelligence"
    KNOWLEDGE_DIR: Path = _omega.storage.knowledge_dir

    # design_rules_document_v000 §12: universal_basis
    UNIVERSAL_BASIS_DIR: Path = _omega.storage.universal_basis_dir
    UNIVERSAL_BASIS: Path = _omega.storage.universal_basis_dir / "universal_basis.jsonl"
    CRYSTAL_VECTORS: Path = _omega.storage.knowledge_dir / "crystallized_vectors.jsonl"

    # design_rules_document_v000 §4: external knowledge
    EXTERNAL_KNOWLEDGE_RAW: Path = KERNEL_ROOT / ".cognition" / ".external_knowledge_raw_data_source"
    EXTERNAL_KNOWLEDGE_JSONL: Path = _omega.storage.knowledge_dir / ".external_knowledge"

    # design_rules_document_v000 §5: internal kernel knowledge
    INTERNAL_KNOWLEDGE_RAW: Path = KERNEL_ROOT / ".cognition" / ".internal_kernel_knowledge_raw_data_source"
    INTERNAL_KERNEL_BASIS: Path = _omega.storage.knowledge_dir / "universal_anomalon_kernel_basis.jsonl"

    # design_rules_document_v000 §§9,11: hardened lambdas + registry
    HARDENED_LAMBDAS_DIR: Path = _omega.storage.hardened_lambdas_dir
    LAMBDA_REGISTRY: Path = _omega.storage.lambda_registry

    # design_rules_document_v000 §10: promoted prompts
    PROMOTED_PROMPTS_DIR: Path = _omega.storage.promoted_dir

    # design_rules_document_v000 §13: prompt cache files
    PROMPT_CACHE_DIR: Path = _omega.storage.prompt_cache_dir
    CURATOR_JOURNAL: Path = _omega.storage.curator_journal
    HARDENED_PROMPT_CACHE: Path = _omega.storage.hardened_prompt_cache
    PROMPT_FITNESS: Path = _omega.storage.prompt_fitness

    # design_rules_document_v000 §§6-8: ALL transcripts
    FORGE_TRANSCRIPTS_DIR: Path = _omega.storage.forge_transcripts_dir

    # Rules Layer
    RULES_REGISTRY: Path = KERNEL_ROOT / ".rules" / "rules_registry.md"
    WORKFLOWS_DIR: Path = KERNEL_ROOT / ".workflows"
    PROMPTS_DIR: Path = KERNEL_ROOT / ".prompts"
    AGENTS_DIR: Path = KERNEL_ROOT / ".agents"
    SPRINTS_DIR: Path = KERNEL_ROOT / ".sprints"
    SAGAS_DIR: Path = KERNEL_ROOT / ".sagas"

    # Legacy / Source Paths (for consolidation)
    SOURCE_COGNITION: Path = KERNEL_ROOT / ".cognition"


@dataclass(frozen=True)
class ModelConfig:
    EMBEDDING_PROVIDER: str = _omega.models.embedding_provider
    EMBEDDING_MODEL: str = _omega.models.embedding_model
    VECTOR_DIMENSION: int = _omega.models.vector_dimension
    OLLAMA_BASE_URL: str = _omega.models.ollama_base_url
    BATCH_SIZE: int = _omega.models.batch_size


@dataclass(frozen=True)
class VertexConfig:
    """Sovereign Cloud Coordinates. Secrets from .env only."""
    API_ENDPOINT: str = os.environ.get("VERTEX_API_ENDPOINT", "")
    INDEX_ENDPOINT: str = os.environ.get("VERTEX_INDEX_ENDPOINT", "")
    DEPLOYED_INDEX_ID: str = os.environ.get("VERTEX_DEPLOYED_INDEX_ID", "")
    PROJECT_ID: str = os.environ.get("GCP_PROJECT_ID", "")
    LOCATION: str = os.environ.get("GCP_LOCATION", "us-central1")


@dataclass(frozen=True)
class Neo4jConfig:
    """Graph Database Connectivity. Secrets from .env only."""
    URI: str = os.environ.get("NEO4J_URI", "bolt://localhost:7687")
    USER: str = os.environ.get("NEO4J_USER", "neo4j")
    PASSWORD: str = os.environ.get("NEO4J_PASSWORD", "password")
    DATABASE: str = os.environ.get("NEO4J_DATABASE", "neo4j")
    CONFUCIUS_ENABLED: bool = os.environ.get("CONFUCIUS_ENABLED", "False").lower() == "true"


@dataclass(frozen=True)
class AnomalonRules:
    """Code quality thresholds. Source: omega_engine.yaml rules section."""
    MAX_LOC: int = _omega.rules.max_loc
    MAX_COMPLEXITY: int = _omega.rules.max_complexity
    MAX_NESTING: int = _omega.rules.max_nesting
    MAX_ARGS: int = _omega.rules.max_args
    REQUIRED_DOCSTRING: bool = _omega.rules.required_docstring
    REQUIRED_TYPE_HINTS: bool = _omega.rules.required_type_hints


class AppConfig:
    paths: PathConfig = PathConfig()
    model: ModelConfig = ModelConfig()
    vertex: VertexConfig = VertexConfig()
    neo4j: Neo4jConfig = Neo4jConfig()
    rules: AnomalonRules = AnomalonRules()

    @property
    def is_dev(self) -> bool:
        return os.getenv("ANOMALON_ENV", "dev") == "dev"


# Global Singleton
config = AppConfig()
