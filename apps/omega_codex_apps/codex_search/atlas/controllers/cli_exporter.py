"""CLI controller for the Omega Codex Research Memory & Markdown/Source Exporter."""

from __future__ import annotations

import argparse
from pathlib import Path
from typing import Sequence

from .container import AtlasContainer
from .presenters import emit_json_result, unwrap_or_value_error


def build_exporter_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Build local Research Memory & Markdown/Source export from committed revision.")
    parser.add_argument("--revision", default="HEAD", help="Git revision to export (default: HEAD)")
    parser.add_argument(
        "--output-dir",
        default=None,
        help="Output directory outside derivation source tree (defaults to <repo_root>/omega_engine_applications/omega_codex_apps/codex_search)",
    )
    parser.add_argument(
        "--repo-root",
        default=None,
        help="Optional explicit Git repository root (defaults to parent of omega_engine_applications/omega_codex_apps/codex_search/atlas/ or current working directory)",
    )
    parser.add_argument(
        "--max-chunk-words",
        type=int,
        default=320,
        help="Maximum words per child retrieval chunk including context header (default: 320, fitting within 512-token embedding models)",
    )
    parser.add_argument(
        "--include-code-and-experiments",
        action="store_true",
        default=True,
        help="Also export retrieval wrappers for cited Lean/Rust/Python sources and experiments/ Markdown (default: True)",
    )
    parser.add_argument(
        "--markdown-only",
        action="store_true",
        default=False,
        help="Restrict export strictly to tracked Markdown under dag/derivations/",
    )
    return parser


def run_exporter_cli(argv: Sequence[str] | None = None) -> int:
    parser = build_exporter_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    if args.repo_root:
        repo_root = Path(args.repo_root).resolve()
    else:
        cand = Path(__file__).resolve().parents[5]
        repo_root = cand if (cand / ".git").exists() else Path.cwd().resolve()

    out_dir = Path(args.output_dir).resolve() if args.output_dir else (repo_root / "apps" / "codex_search")
    container = AtlasContainer(repo_root=repo_root)
    summary = unwrap_or_value_error(
        container.export_snapshot().execute(
            revision=args.revision,
            out_dir=out_dir,
            max_chunk_words=args.max_chunk_words,
            include_code_and_experiments=args.include_code_and_experiments,
            markdown_only=args.markdown_only,
        )
    )
    emit_json_result(summary, compact=False)
    return 0
