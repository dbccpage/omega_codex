"""
--- yaml
title: omega_engine_loader
file_name: loader.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/configuration/loader.py
status: Diamond
invariance_level: Tier 0 (Substrate)
substrate: Python
---

YAML Configuration Loader.

Loads omega_engine.yaml once at startup, resolves relative paths against
KERNEL_ROOT, and exposes frozen dataclasses matching the existing config.py
interface. Secrets stay in .env via os.getenv().
"""

from __future__ import annotations

import functools
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import yaml

# Resolve KERNEL_ROOT the same way config.py does
_THIS_DIR = Path(__file__).parent  # infrastructure/configuration/
_INFRA_DIR = _THIS_DIR.parent  # infrastructure/
KERNEL_ROOT = _INFRA_DIR.parent  # anomalon_kernel/
YAML_PATH = KERNEL_ROOT / "omega_engine.yaml"


def _load_yaml(path: Path = YAML_PATH) -> dict[str, Any]:
    """Load and return the raw YAML dict. Cached after first call."""
    with open(path, encoding="utf-8") as f:
        return yaml.safe_load(f) or {}


@functools.lru_cache(maxsize=1)
def load_omega_config(path: Path = YAML_PATH) -> OmegaEngineConfig:
    """Load omega_engine.yaml, resolve paths, and return frozen config."""
    raw = _load_yaml(path)
    return _build_config(raw)


# ---------------------------------------------------------------------------
# Dataclasses — mirror the YAML sections
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class StorageConfig:
    """Resolved storage paths from omega_engine.yaml."""
    knowledge_dir: Path
    hardened_lambdas_dir: Path
    lambda_registry: Path
    prompt_cache_dir: Path
    prompt_fitness: Path
    curator_journal: Path
    hardened_prompt_cache: Path
    promoted_dir: Path
    universal_basis_dir: Path
    prompt_genealogy_file: str
    forge_transcripts_dir: Path


@dataclass(frozen=True)
class ModelsConfig:
    embedding_provider: str
    embedding_model: str
    vector_dimension: int
    ollama_base_url: str
    batch_size: int


@dataclass(frozen=True)
class RulesConfig:
    max_loc: int
    max_complexity: int
    max_nesting: int
    max_args: int
    required_docstring: bool
    required_type_hints: bool


@dataclass(frozen=True)
class TierRoutingConfig:
    preferred_models: dict[str, str]
    cost_per_call: dict[str, float]
    kan_local_model: str
    kan_magic_gap_threshold: float


@dataclass(frozen=True)
class LearningGraduation:
    min_occurrences: int
    min_success_rate: float
    min_cost_savings: float
    max_complexity_score: int
    cooldown_hours: int


@dataclass(frozen=True)
class LearningConfig:
    enabled: bool
    auto_graduate: bool
    graduation: LearningGraduation


@dataclass(frozen=True)
class CostConfig:
    max_cost_per_problem: float
    max_tokens_per_run: int
    escalation_policy: str


@dataclass(frozen=True)
class OmegaEngineConfig:
    """Top-level config built from omega_engine.yaml."""
    storage: StorageConfig
    models: ModelsConfig
    rules: RulesConfig
    tier_routing: TierRoutingConfig
    learning: LearningConfig
    cost: CostConfig
    raw: dict[str, Any]  # Full YAML dict for sections not yet typed


# ---------------------------------------------------------------------------
# Builder
# ---------------------------------------------------------------------------

def _resolve(base: Path, relative: str) -> Path:
    """Resolve a YAML relative path against KERNEL_ROOT."""
    return base / relative


def _build_config(raw: dict[str, Any]) -> OmegaEngineConfig:
    s = raw.get("storage", {})
    m = raw.get("models", {})
    r = raw.get("rules", {})
    tr = raw.get("tier_routing", {})
    lr = raw.get("learning", {})
    c = raw.get("cost", {})

    storage = StorageConfig(
        knowledge_dir=_resolve(KERNEL_ROOT, s.get("knowledge_dir", ".intelligence/.knowledge")),
        hardened_lambdas_dir=_resolve(KERNEL_ROOT, s.get("hardened_lambdas_dir", ".intelligence/.knowledge/.hardened_lambdas")),
        lambda_registry=_resolve(KERNEL_ROOT, s.get("lambda_registry_file", ".intelligence/.knowledge/.hardened_lambdas/lambda_registry.jsonl")),
        prompt_cache_dir=_resolve(KERNEL_ROOT, s.get("prompt_cache_dir", ".intelligence/.knowledge/.promoted_prompts/.prompt_cache")),
        prompt_fitness=_resolve(KERNEL_ROOT, s.get("prompt_fitness_file", ".intelligence/.knowledge/.promoted_prompts/.prompt_cache/prompt_fitness.jsonl")),
        curator_journal=_resolve(KERNEL_ROOT, s.get("curator_journal_file", ".intelligence/.knowledge/.promoted_prompts/.prompt_cache/curator_journal.jsonl")),
        hardened_prompt_cache=_resolve(KERNEL_ROOT, s.get("hardened_prompt_cache_file", ".intelligence/.knowledge/.promoted_prompts/.prompt_cache/hardened_prompt_cache.jsonl")),
        promoted_dir=_resolve(KERNEL_ROOT, s.get("promoted_dir", ".intelligence/.promoted_prompts")),
        universal_basis_dir=_resolve(KERNEL_ROOT, s.get("universal_basis_dir", ".intelligence/.knowledge/.universal_basis")),
        prompt_genealogy_file=s.get("prompt_genealogy_file", "prompt_genealogy.jsonl"),
        forge_transcripts_dir=_resolve(KERNEL_ROOT, s.get("forge_transcripts_dir", ".vault/.forge_transcripts")),
    )

    models = ModelsConfig(
        embedding_provider=m.get("embedding_provider", "local"),
        embedding_model=m.get("embedding_model", "qwen2.5:0.5b"),
        vector_dimension=m.get("vector_dimension", 1536),
        ollama_base_url=m.get("ollama_base_url", "http://localhost:11434"),
        batch_size=m.get("batch_size", 100),
    )

    rules = RulesConfig(
        max_loc=r.get("max_loc", 50),
        max_complexity=r.get("max_complexity", 10),
        max_nesting=r.get("max_nesting", 3),
        max_args=r.get("max_args", 5),
        required_docstring=r.get("required_docstring", True),
        required_type_hints=r.get("required_type_hints", True),
    )

    tier_routing = TierRoutingConfig(
        preferred_models=tr.get("preferred_models", {}),
        cost_per_call=tr.get("cost_per_call", {}),
        kan_local_model=tr.get("kan_local_model", "qwen2.5:0.5b"),
        kan_magic_gap_threshold=tr.get("kan_magic_gap_threshold", 0.4),
    )

    grad = lr.get("graduation", {})
    learning = LearningConfig(
        enabled=lr.get("enabled", True),
        auto_graduate=lr.get("auto_graduate", False),
        graduation=LearningGraduation(
            min_occurrences=grad.get("min_occurrences", 5),
            min_success_rate=grad.get("min_success_rate", 0.95),
            min_cost_savings=grad.get("min_cost_savings", 0.10),
            max_complexity_score=grad.get("max_complexity_score", 3),
            cooldown_hours=grad.get("cooldown_hours", 24),
        ),
    )

    cost = CostConfig(
        max_cost_per_problem=c.get("max_cost_per_problem", 0.50),
        max_tokens_per_run=c.get("max_tokens_per_run", 50000),
        escalation_policy=c.get("escalation_policy", "lazy"),
    )

    return OmegaEngineConfig(
        storage=storage,
        models=models,
        rules=rules,
        tier_routing=tier_routing,
        learning=learning,
        cost=cost,
        raw=raw,
    )
