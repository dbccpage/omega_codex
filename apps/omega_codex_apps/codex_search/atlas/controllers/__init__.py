"""Controllers and composition root for Omega Codex Atlas."""

from __future__ import annotations

from .cli_editions import (
    EXPORTS,
    run_build_dag_file_index,
    run_build_reconstruction_edition,
    run_build_reconstruction_map,
    run_build_wall_map,
    run_export_reconstruction,
    run_package_wall_atlas,
    run_refresh_wall_atlas,
    run_verify_derivation_sources,
)
from .cli_exporter import build_exporter_parser, run_exporter_cli
from .cli_memory import DEFAULT_OPENAI_STORES, build_memory_parser, run_memory_cli
from .container import AtlasContainer
from .presenters import emit_json_result, exit_with_refusal, unwrap_or_value_error

__all__ = [
    "AtlasContainer",
    "DEFAULT_OPENAI_STORES",
    "EXPORTS",
    "build_exporter_parser",
    "build_memory_parser",
    "emit_json_result",
    "exit_with_refusal",
    "run_build_dag_file_index",
    "run_build_reconstruction_edition",
    "run_build_reconstruction_map",
    "run_build_wall_map",
    "run_export_reconstruction",
    "run_exporter_cli",
    "run_memory_cli",
    "run_package_wall_atlas",
    "run_refresh_wall_atlas",
    "run_verify_derivation_sources",
    "unwrap_or_value_error",
]
