"""Deterministic programme and paper target discovery.

Rules
-----
1. Explicit ordered manifest (when supplied) is the sole paper set. Never
   silently add README/ledger/receipt files when a manifest is present.
2. Without a manifest, recursively discover Markdown files under the programme
   root using documented include/exclude rules, then emit a deterministic plan
   before execution.
3. Every admitted paper is frozen by content hash and bound to the programme
   corpus hash from ``freeze_corpus``.

Include/exclude defaults
------------------------
- Include: files ending in ``.md`` (case-insensitive).
- Exclude directory parts: same as corpus defaults (``.git``, ``__pycache__``,
  ``.archive``, ``final_evidence``, ``target``, ``.pytest_cache``).
- Deny-name heuristics when no manifest is supplied: ``readme.md``, names
  containing ``ledger`` or ``receipt`` (case-insensitive). Numbered GTOC-style
  papers such as ``001_gtoc_time.md`` are always admitted.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Iterable, Sequence

from omega_pipelines.corpus import DEFAULT_EXCLUDED_DIRECTORIES, freeze_corpus

from .types import (
    IterationJob,
    IterationPlan,
    IterationState,
    IterationTargetKind,
    PaperTarget,
    ResearchProgramSpec,
    config_hash,
    require_relative_posix,
    sha256_bytes,
    stable_job_id,
)

_NUMBERED_PAPER = re.compile(r"^\d{3}_.+\.md$", re.IGNORECASE)
_DENY_NAME_MARKERS = ("ledger", "receipt")


def _is_denied_name(name: str) -> bool:
    lower = name.casefold()
    if lower == "readme.md":
        return True
    if _NUMBERED_PAPER.match(name):
        return False
    return any(marker in lower for marker in _DENY_NAME_MARKERS)


def discover_markdown_papers(
    root: Path,
    *,
    excluded_directories: Iterable[str] = DEFAULT_EXCLUDED_DIRECTORIES,
) -> list[Path]:
    """Recursive deterministic discovery of programme papers (no manifest)."""
    root = root.resolve()
    excluded = set(excluded_directories)
    candidates: list[Path] = []
    for path in sorted(root.rglob("*.md")):
        if not path.is_file():
            continue
        try:
            rel_parts = path.relative_to(root).parts
        except ValueError as error:
            raise ValueError(f"paper escaped programme root: {path}") from error
        if any(part in excluded for part in rel_parts[:-1]):
            continue
        if _is_denied_name(path.name):
            continue
        candidates.append(path)
    return candidates


def load_manifest(manifest_path: Path, root: Path) -> list[Path]:
    """Load an ordered paper manifest (one relative POSIX path per non-empty line)."""
    root = root.resolve()
    text = manifest_path.read_text(encoding="utf-8")
    papers: list[Path] = []
    seen: set[str] = set()
    for lineno, raw in enumerate(text.splitlines(), start=1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        require_relative_posix(line.replace("\\", "/"), f"manifest line {lineno}")
        rel = line.replace("\\", "/")
        if rel in seen:
            raise ValueError(f"duplicate manifest path: {rel}")
        seen.add(rel)
        candidate = (root / rel).resolve()
        try:
            candidate.relative_to(root)
        except ValueError as error:
            raise ValueError(f"manifest path escaped root: {rel}") from error
        if not candidate.is_file() or candidate.suffix.casefold() != ".md":
            raise ValueError(f"manifest entry must be an existing .md file: {rel}")
        papers.append(candidate)
    if not papers:
        raise ValueError(f"manifest admits no papers: {manifest_path}")
    return papers


def build_paper_target(
    paper: Path,
    *,
    root: Path | None = None,
    expected_sha256: str | None = None,
    corpus_sha256: str | None = None,
) -> PaperTarget:
    paper = paper.resolve()
    if not paper.is_file() or paper.suffix.casefold() != ".md":
        raise ValueError(f"paper target must be a Markdown file: {paper}")
    data = paper.read_bytes()
    digest = sha256_bytes(data)
    if expected_sha256 is not None and digest != expected_sha256:
        raise ValueError(
            f"source hash mismatch: expected {expected_sha256}, got {digest}"
        )
    if root is None:
        rel = paper.name
    else:
        rel = paper.relative_to(root.resolve()).as_posix()
    return PaperTarget(
        path=rel,
        source_sha256=digest,
        absolute_path=str(paper),
        expected_sha256=expected_sha256,
        corpus_sha256=corpus_sha256,
    )


def build_program_spec(
    source: str | Path,
    *,
    manifest: str | Path | Sequence[str] | None = None,
    excluded_directories: Iterable[str] = DEFAULT_EXCLUDED_DIRECTORIES,
) -> ResearchProgramSpec:
    """Build a frozen ResearchProgramSpec from a directory or manifest path."""
    path = Path(source).resolve()
    excluded = tuple(excluded_directories)
    manifest_supplied = False

    if path.is_file() and path.suffix.casefold() in {".txt", ".list", ".manifest"}:
        # Treat a bare manifest file as program root = parent.
        root = path.parent
        papers = load_manifest(path, root)
        manifest_supplied = True
        include_rules = "explicit_manifest"
    elif path.is_dir():
        root = path
        if manifest is None:
            papers = discover_markdown_papers(root, excluded_directories=excluded)
            include_rules = (
                "recursive_md_exclude_dirs_deny_readme_ledger_receipt;"
                "numbered_gtoc_papers_always_included"
            )
        elif isinstance(manifest, (str, Path)):
            manifest_path = Path(manifest)
            if not manifest_path.is_absolute():
                manifest_path = root / manifest_path
            papers = load_manifest(manifest_path.resolve(), root)
            manifest_supplied = True
            include_rules = "explicit_manifest"
        else:
            # Ordered sequence of relative paths.
            papers = []
            for rel in manifest:
                require_relative_posix(rel.replace("\\", "/"), "manifest path")
                candidate = (root / rel).resolve()
                papers.append(candidate)
            manifest_supplied = True
            include_rules = "explicit_manifest_sequence"
    else:
        raise ValueError(f"program source must be a directory or manifest file: {path}")

    if not papers:
        raise ValueError(f"No markdown research papers found at: {root}")

    corpus = freeze_corpus(root, excluded_directories=excluded)
    rels: list[str] = []
    digests: list[str] = []
    abs_paths: list[str] = []
    for paper in papers:
        paper = paper.resolve()
        rel = paper.relative_to(root).as_posix()
        data = paper.read_bytes()
        rels.append(rel)
        digests.append(sha256_bytes(data))
        abs_paths.append(str(paper))

    return ResearchProgramSpec(
        root=str(root),
        paper_paths=tuple(rels),
        paper_absolute_paths=tuple(abs_paths),
        paper_sha256s=tuple(digests),
        corpus_sha256=corpus.corpus_sha256,
        manifest_supplied=manifest_supplied,
        include_rules=include_rules,
        exclude_directories=excluded,
    )


def plan_paper(
    paper_path: str | Path,
    *,
    expected_sha256: str | None = None,
    config: dict | None = None,
) -> IterationPlan:
    paper = Path(paper_path).resolve()
    corpus = freeze_corpus(paper)
    target = build_paper_target(
        paper,
        root=paper.parent,
        expected_sha256=expected_sha256,
        corpus_sha256=corpus.corpus_sha256,
    )
    cfg = config_hash(config or {"mode": "paper", "protocol": "default"})
    job = IterationJob(
        job_id=stable_job_id({**target.job_material(), "config_sha256": cfg}),
        kind=IterationTargetKind.PAPER,
        state=IterationState.PLANNED,
        config_sha256=cfg,
        paper=target,
    )
    plan_material = {
        "kind": IterationTargetKind.PAPER.value,
        "jobs": [job.job_id],
        "corpus_sha256": corpus.corpus_sha256,
    }
    return IterationPlan(
        kind=IterationTargetKind.PAPER,
        jobs=(job,),
        corpus_sha256=corpus.corpus_sha256,
        plan_sha256=stable_job_id(plan_material),
    )


def plan_program(
    source: str | Path,
    *,
    manifest: str | Path | Sequence[str] | None = None,
    config: dict | None = None,
) -> tuple[IterationPlan, ResearchProgramSpec]:
    spec = build_program_spec(source, manifest=manifest)
    cfg = config_hash(
        config
        or {
            "mode": "program",
            "include_rules": spec.include_rules,
            "manifest_supplied": spec.manifest_supplied,
        }
    )
    jobs: list[IterationJob] = []
    for target in spec.paper_targets():
        jobs.append(
            IterationJob(
                job_id=stable_job_id(
                    {
                        **target.job_material(),
                        "program_root": spec.root,
                        "config_sha256": cfg,
                    }
                ),
                kind=IterationTargetKind.PAPER,
                state=IterationState.PLANNED,
                config_sha256=cfg,
                paper=target,
                program=spec,
            )
        )
    plan_material = {
        "kind": IterationTargetKind.PROGRAM.value,
        "jobs": [job.job_id for job in jobs],
        "corpus_sha256": spec.corpus_sha256,
        "config_sha256": cfg,
    }
    plan = IterationPlan(
        kind=IterationTargetKind.PROGRAM,
        jobs=tuple(jobs),
        corpus_sha256=spec.corpus_sha256,
        plan_sha256=stable_job_id(plan_material),
    )
    return plan, spec


__all__ = [
    "build_paper_target",
    "build_program_spec",
    "discover_markdown_papers",
    "load_manifest",
    "plan_paper",
    "plan_program",
]
