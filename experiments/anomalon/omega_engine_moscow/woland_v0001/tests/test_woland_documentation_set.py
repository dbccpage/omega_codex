"""Read the shipped Woland coverage ledger and the documentation set.

The ledger is not copied into this file. The three source trees are walked
on disk. AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
from pathlib import Path

ROLE_NAMES = ("researchers", "dev python", "dev lean", "opponent")
TEAM_LABELS = ("005_oewoland", "woland_v0001", "woland_swarm")

# Phrases the compressed set must still contain. This is the acceptance
# vocabulary, not a second copy of the coverage ledger.
ANCHORS = (
    "WOL-01",
    "WOL-02",
    "WOL-03",
    "WOL-04",
    "WOL-05",
    "WOL-06",
    "WOL-07",
    "WOL-08",
    "WOL-09",
    "WOL-10",
    "WOL-11",
    "WOL-12",
    "WOL-13",
    "WOL-14",
    "00_index.md",
    "01_woland_python_core_and_swarm.md",
    "02_woland_retinue_gates_and_teamwork.md",
    "03_woland_research_providers_and_digestion.md",
    "04_woland_tests_and_evidence_ledger.md",
    "05_rust_crates_woland_and_symbol_game.md",
    "06_rust_crates_math_operads_immune_pciv.md",
    "07_pfp_codex_strategies_workflows_eis_pciv.md",
    "08_anomalon_pfp_and_cross_repo_evolution.md",
    "90_decomposition_and_recomposition_blueprint.md",
    "does not support",
    "author-reported",
    "INCOMPLETE",
    "UNADMITTED",
    "thin zero-math",
    "five-seat blind protocol",
    "eight-letter DDC tape",
    "two-signal danger gate",
    "three-state budget ledger",
    "authorized_by stays None",
    "AuthorityEffect: None",
    "seven-act retinue",
    "OEARS stage count",
    "Teamwork stage count",
    "seven-stage perimeter",
    "literary cast",
    "PFP gate personas",
    "five protocol seats",
    "RQ-WOL-04",
    "Construct",
    "Discriminate",
    "Check",
    "Critique",
    "Integrate",
)


def repo_root() -> Path:
    here = Path(__file__).resolve()
    for parent in here.parents:
        marker = parent / "experiments" / "anomalon" / "omega_engine_moscow"
        if marker.is_dir():
            return parent
    raise AssertionError(
        "repo root that contains experiments/anomalon/omega_engine_moscow was not found"
    )


def _source_roots(root: Path) -> list[Path]:
    moscow = root / "experiments" / "anomalon" / "omega_engine_moscow"
    return [
        moscow / "woland_v0000" / "005_oewoland",
        moscow / "woland_v0001",
        moscow / "woland_v0000" / "woland_swarm",
    ]


# Generated trees a normal build or test run can create. A new source file
# outside these names still changes the inventory.
_GENERATED_DIR_NAMES = frozenset({"__pycache__", ".pytest_cache", ".lake"})


def _ignore_dir(path: Path, documentation: Path) -> bool:
    if path.name in _GENERATED_DIR_NAMES:
        return True
    try:
        path.relative_to(documentation)
    except ValueError:
        return False
    return True


def canonical_byte_size(path: Path) -> int:
    """Length after CRLF is rewritten to LF. Checkout line endings do not change it."""
    return len(path.read_bytes().replace(b"\r\n", b"\n"))


def iter_source_files(root: Path) -> dict[str, Path]:
    documentation = (
        root
        / "experiments"
        / "anomalon"
        / "omega_engine_moscow"
        / "woland_v0001"
        / "documentation"
    )
    found: dict[str, Path] = {}
    for base in _source_roots(root):
        assert base.is_dir(), base
        for path in base.rglob("*"):
            if not path.is_file():
                continue
            if path.suffix == ".pyc":
                continue
            if any(_ignore_dir(parent, documentation) for parent in path.parents):
                continue
            rel = path.relative_to(root).as_posix()
            found[rel] = path
    return found


def _kind(path: Path) -> str:
    return path.suffix.lower() if path.suffix else "(none)"


def _parse_ledger(text: str) -> list[tuple[str, int, str, str]]:
    rows: list[tuple[str, int, str, str]] = []
    started = False
    for line in text.splitlines():
        if line.startswith("source_path\t"):
            started = True
            continue
        if not started or not line.strip():
            continue
        parts = line.split("\t")
        assert len(parts) == 4, line
        source_path, byte_size, kind, recomposed_in = parts
        rows.append((source_path, int(byte_size), kind, recomposed_in))
    assert started, "coverage ledger has no source_path header"
    assert rows, "coverage ledger has no rows"
    return rows


def _sha256(path: Path) -> str:
    digest = hashlib.sha256()
    digest.update(path.read_bytes())
    return digest.hexdigest()


def test_documentation_set_covers_sources_and_keeps_anchors() -> None:
    root = repo_root()
    documentation = (
        root
        / "experiments"
        / "anomalon"
        / "omega_engine_moscow"
        / "woland_v0001"
        / "documentation"
    )
    assert documentation.is_dir()
    ledger_path = documentation / "01_coverage_ledger.md"
    assert ledger_path.is_file()

    sources = iter_source_files(root)
    rows = _parse_ledger(ledger_path.read_text(encoding="utf-8"))
    listed = [row[0] for row in rows]
    assert len(listed) == len(set(listed)), "ledger repeats a source path"
    assert set(listed) == set(sources), "ledger paths and on-disk source paths differ"

    doc_files = [path for path in documentation.rglob("*") if path.is_file()]
    assert doc_files, "documentation directory is empty"
    doc_names = {path.name for path in doc_files}

    for source_path, byte_size, kind, recomposed_in in rows:
        disk = sources[source_path]
        assert disk.is_file()
        assert canonical_byte_size(disk) == byte_size
        assert _kind(disk) == kind
        assert recomposed_in in doc_names
        assert (documentation / recomposed_in).is_file()
        assert not source_path.replace("\\", "/").startswith(
            "experiments/anomalon/omega_engine_moscow/woland_v0001/documentation/"
        )

    md_sources = [path for path in sources.values() if path.suffix.lower() == ".md"]
    assert len(doc_files) < len(md_sources)
    assert sum(canonical_byte_size(path) for path in doc_files) < sum(
        canonical_byte_size(path) for path in md_sources
    )

    source_hashes = {_sha256(path) for path in sources.values()}
    for doc in doc_files:
        assert _sha256(doc) not in source_hashes

    corpus = "\n".join(path.read_text(encoding="utf-8") for path in doc_files)
    folded = corpus.casefold()
    for role in ROLE_NAMES:
        assert role.casefold() in folded, role
    for team in TEAM_LABELS:
        assert team in corpus, team
    for anchor in ANCHORS:
        assert anchor.casefold() in folded, anchor
