"""Deterministic Agent-System Inventory (Phase A00) package."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from anomalon.omega_engine.operations.domain.packaging.inventory_models import ASSET_DISPOSITIONS, CANONICAL_LF_HASH_MODE, EXACT_RAW_HASH_MODE, MALFORMED_CLAUDE_AGENTS, OUTPUT_NAMES, POLICY, QUARANTINE_AGENTS, QUARANTINE_SKILLS, RULE_DISPOSITIONS, SCHEMA_VERSION
    from anomalon.omega_engine.operations.use_cases.packaging.inventory.containment_verifier import verify_containment
    from anomalon.omega_engine.operations.use_cases.packaging.inventory.markdown_parser import markdown_blocks, narrow_claude_md
    from anomalon.omega_engine.operations.use_cases.packaging.inventory.orchestrator import main, parse_args, run
    from anomalon.omega_engine.operations.use_cases.packaging.inventory.renderer import build_inventory, render_outputs

__all__ = ['ASSET_DISPOSITIONS', 'CANONICAL_LF_HASH_MODE', 'EXACT_RAW_HASH_MODE', 'MALFORMED_CLAUDE_AGENTS', 'OUTPUT_NAMES', 'POLICY', 'QUARANTINE_AGENTS', 'QUARANTINE_SKILLS', 'RULE_DISPOSITIONS', 'SCHEMA_VERSION', 'build_inventory', 'main', 'markdown_blocks', 'narrow_claude_md', 'parse_args', 'render_outputs', 'run', 'verify_containment']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'ASSET_DISPOSITIONS': ('anomalon.omega_engine.operations.domain.packaging.inventory_models', 'ASSET_DISPOSITIONS'),
    'CANONICAL_LF_HASH_MODE': ('anomalon.omega_engine.operations.domain.packaging.inventory_models', 'CANONICAL_LF_HASH_MODE'),
    'EXACT_RAW_HASH_MODE': ('anomalon.omega_engine.operations.domain.packaging.inventory_models', 'EXACT_RAW_HASH_MODE'),
    'MALFORMED_CLAUDE_AGENTS': ('anomalon.omega_engine.operations.domain.packaging.inventory_models', 'MALFORMED_CLAUDE_AGENTS'),
    'OUTPUT_NAMES': ('anomalon.omega_engine.operations.domain.packaging.inventory_models', 'OUTPUT_NAMES'),
    'POLICY': ('anomalon.omega_engine.operations.domain.packaging.inventory_models', 'POLICY'),
    'QUARANTINE_AGENTS': ('anomalon.omega_engine.operations.domain.packaging.inventory_models', 'QUARANTINE_AGENTS'),
    'QUARANTINE_SKILLS': ('anomalon.omega_engine.operations.domain.packaging.inventory_models', 'QUARANTINE_SKILLS'),
    'RULE_DISPOSITIONS': ('anomalon.omega_engine.operations.domain.packaging.inventory_models', 'RULE_DISPOSITIONS'),
    'SCHEMA_VERSION': ('anomalon.omega_engine.operations.domain.packaging.inventory_models', 'SCHEMA_VERSION'),
    'verify_containment': ('anomalon.omega_engine.operations.use_cases.packaging.inventory.containment_verifier', 'verify_containment'),
    'markdown_blocks': ('anomalon.omega_engine.operations.use_cases.packaging.inventory.markdown_parser', 'markdown_blocks'),
    'narrow_claude_md': ('anomalon.omega_engine.operations.use_cases.packaging.inventory.markdown_parser', 'narrow_claude_md'),
    'main': ('anomalon.omega_engine.operations.use_cases.packaging.inventory.orchestrator', 'main'),
    'parse_args': ('anomalon.omega_engine.operations.use_cases.packaging.inventory.orchestrator', 'parse_args'),
    'run': ('anomalon.omega_engine.operations.use_cases.packaging.inventory.orchestrator', 'run'),
    'build_inventory': ('anomalon.omega_engine.operations.use_cases.packaging.inventory.renderer', 'build_inventory'),
    'render_outputs': ('anomalon.omega_engine.operations.use_cases.packaging.inventory.renderer', 'render_outputs'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
