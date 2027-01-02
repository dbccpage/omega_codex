"""CLI controllers for Atlas edition binding, crosswalk map, file index, wall maps, and source verification."""

from __future__ import annotations

import argparse
from pathlib import Path
from typing import Sequence

from ..domain.services.dag_v2_reader import ATLAS_HOME
from .container import AtlasContainer
from .presenters import unwrap_or_value_error

EXPORTS = {
    "fullsvg": "reconstruction_map.svg",
    "stepsout": "reconstruction_steps.tsv",
    "floorout": "reconstruction_floor.tsv",
    "distinctionout": "reconstruction_distinction.tsv",
    "successionout": "reconstruction_succession.tsv",
    "informationout": "reconstruction_information.tsv",
    "tfqmout": "reconstruction_tfqm.tsv",
    "openout": "reconstruction_open.tsv",
}


def _repo_root() -> Path:
    return Path(__file__).resolve().parents[5]


def run_build_reconstruction_edition(argv: Sequence[str] | None = None, page_path: Path | None = None) -> int:
    parser = argparse.ArgumentParser(description="Bind the later native and TFQM graphs to the Atlas without moving its claim references.")
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--revision", help="Git commit to publish; defaults to the current map edition")
    args = parser.parse_args(list(argv) if argv is not None else None)
    root = args.root.resolve()
    target_page = page_path or (_repo_root() / ATLAS_HOME / "reconstruction_map.html")
    container = AtlasContainer(repo_root=root)
    summary = unwrap_or_value_error(
        container.build_reconstruction_edition().execute(page_path=target_page, revision=args.revision)
    )
    print(
        f"{summary.revision[:12]} · {summary.native_node_count} native nodes · "
        f"{summary.tfqm_node_count} TFQM nodes · {summary.tfqm_route_count} TFQM routes"
    )
    return 0


def run_build_reconstruction_map(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Refresh the embedded snapshot in the Atlas reconstruction_map.html from the working tree.")
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--page", type=Path)
    args = parser.parse_args(list(argv) if argv is not None else None)
    root = args.root.resolve()
    page = args.page or (root / ATLAS_HOME / "reconstruction_map.html")
    container = AtlasContainer(repo_root=root)
    info = unwrap_or_value_error(container.build_reconstruction_map().execute(root=root, page_path=page))
    print(f"{info['page_name']}: {info['nodes']} nodes, {info['claims']} claims, {info['edges']} edges")
    return 0


def run_build_dag_file_index(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build the offline DAG file index and its TSV from the Git edition used by the map.")
    parser.add_argument("--revision", help="Git revision; defaults to the revision embedded in the atlas")
    parser.add_argument("--check", action="store_true", help="compare the files on disk to a fresh inventory")
    args = parser.parse_args(list(argv) if argv is not None else None)
    root = _repo_root()
    ops_dir = Path(__file__).resolve().parents[1]
    container = AtlasContainer(repo_root=root)
    result = container.build_dag_file_index().execute(
        atlas_dir=root / ATLAS_HOME,
        template_path=ops_dir / "dag_file_index.html",
        revision=args.revision,
        check=args.check,
    )
    if result.is_err:
        raise SystemExit(result.unwrap_err().message) if args.check else unwrap_or_value_error(result)
    count, distinct_blobs, rev = result.unwrap()
    print(f"{count:,} tracked paths, {distinct_blobs:,} distinct Git blobs, {rev[:12]}")
    return 0


def run_export_reconstruction(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Save or verify the Atlas page's own SVG and TSV downloads.")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(list(argv) if argv is not None else None)
    root = _repo_root()
    container = AtlasContainer(repo_root=root)
    exported = unwrap_or_value_error(
        container.export_reconstruction().execute(
            atlas_dir=root / ATLAS_HOME, button_to_filename=EXPORTS, check=args.check
        )
    )
    for filename in exported:
        print(filename)
    return 0


def run_build_wall_map(argv: Sequence[str] | None = None) -> int:
    del argv
    root = _repo_root()
    container = AtlasContainer(repo_root=root)
    unwrap_or_value_error(container.build_wall_map().execute(atlas_dir=root / ATLAS_HOME))
    return 0


def run_package_wall_atlas(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Package the wall editions and all indexed DAG files for offline browsing.")
    parser.add_argument("output", type=Path)
    args = parser.parse_args(list(argv) if argv is not None else None)
    root = _repo_root()
    container = AtlasContainer(repo_root=root)
    count, edition = unwrap_or_value_error(
        container.package_wall_atlas().execute(root=root, atlas_dir=root / ATLAS_HOME, output_path=args.output)
    )
    print(f"{count:,} DAG files from {edition[:12]} included in {args.output}")
    return 0


def run_refresh_wall_atlas(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Regenerate the map, file inventory, browser exports, and printable atlas together.")
    parser.add_argument("--revision", help="committed DAG revision; defaults to the map's current edition")
    parser.add_argument("--zip", type=Path, help="also write a complete offline wall atlas to this path")
    args = parser.parse_args(list(argv) if argv is not None else None)
    root = _repo_root()
    container = AtlasContainer(repo_root=root)
    unwrap_or_value_error(
        container.refresh_wall_atlas().execute(atlas_dir=root / ATLAS_HOME, revision=args.revision, zip_path=args.zip)
    )
    return 0


def run_verify_derivation_sources(argv: Sequence[str] | None = None) -> int:
    del argv
    root = _repo_root()
    container = AtlasContainer(repo_root=root)
    report = unwrap_or_value_error(container.verify_derivation_sources().execute(root=root))
    print(f"{report.relocated_lean_files} relocated Lean files and {report.recovered_sha256_entries} recovered-source SHA-256 entries verified.")
    return 0
