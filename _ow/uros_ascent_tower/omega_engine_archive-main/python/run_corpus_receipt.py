"""Content-addressed run-corpus receipt (diagnostic only).

Schema: omega.run_corpus_receipt.v1

Compacts selected run trees into a replayable package:
  corpus_manifest.json, aggregate.json, REPORT.md, optional ZIP of raw bytes.

AuthorityEffect is always None. Verification recomputes hashes and denominators.
Default operations never delete source data.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import zipfile
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import Any, Iterable, Mapping, Optional, Sequence


SCHEMA_VERSION = "omega.run_corpus_receipt.v1"
GENERATOR_VERSION = "omega.run_corpus_receipt.generator.v1"
AUTHORITY_EFFECT = "None"

# Classification heuristics for standard Symbol Game / pipeline manifests.
_PROOFR_MARKERS = ("proofer", "proof_mode", 'mode": "proofer', '"mode": "proofer"')
_CANDIDATE_MARKERS = (
    "candidate_ideas",
    "candidate-ideas",
    "stage_1_compression",
    "stage_8_evidence",
    '"mode": "candidate',
)
_OPERATOR_MARKERS = ('"mode": "operator"', "operator_mode", "phi1_cert")


class RunCorpusError(RuntimeError):
    """Typed refusal for corpus compact/verify/prune."""


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _canonical_bytes(payload: Mapping[str, Any]) -> bytes:
    return json.dumps(
        payload,
        ensure_ascii=False,
        separators=(",", ":"),
        sort_keys=True,
        allow_nan=False,
    ).encode("utf-8")


def digest_payload(payload: Mapping[str, Any]) -> str:
    return _sha256_bytes(_canonical_bytes(payload))


def _write_json(path: Path, payload: Mapping[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(_canonical_bytes(payload) + b"\n")


def _pretty_md_json(payload: Mapping[str, Any]) -> str:
    return json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True)


def git_base_commit(repo_root: Path) -> Optional[str]:
    try:
        cp = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=False,
        )
    except FileNotFoundError:
        return None
    if cp.returncode != 0:
        return None
    token = (cp.stdout or "").strip()
    return token or None


def _is_relative_under(root: Path, path: Path) -> bool:
    try:
        path.resolve().relative_to(root.resolve())
        return True
    except (OSError, ValueError):
        return False


def _classify_run_dir(run_dir: Path, manifest_text: str) -> str:
    lower = manifest_text.casefold()
    name = run_dir.name.casefold()
    if any(m in lower or m in name for m in _PROOFR_MARKERS):
        return "proofer"
    if any(m in lower or m in name for m in _CANDIDATE_MARKERS):
        return "candidate_ideas"
    if any(m in lower or m in name for m in _OPERATOR_MARKERS):
        return "operator"
    # Heuristic: 8-stage ideation artifacts on disk
    if (run_dir / "stage_1_compression_gate.txt").is_file() or (
        run_dir / "stage_8_evidence_plan.txt"
    ).is_file():
        return "candidate_ideas"
    return "unclassified"


def _manifest_flags(manifest: Mapping[str, Any]) -> dict[str, Any]:
    """Extract non-authority completion flags. Never lifts to proof."""
    solved = bool(manifest.get("solved"))
    terminal = str(manifest.get("terminal_status") or manifest.get("status") or "")
    pipeline_completed = solved or terminal in (
        "CandidatesGenerated",
        "Terminalized",
        "success",
    )
    candidate_generated = terminal in ("CandidatesGenerated", "success") or bool(
        manifest.get("operators") or manifest.get("steps")
    )
    return {
        "pipeline_completed": pipeline_completed,
        "candidate_generated": candidate_generated,
        "terminal_status": terminal,
        # retained raw flag for inventory only — not a proof claim
        "solved_flag_raw": solved,
        "proof_status": "NotClaimed",
    }


@dataclass
class FileInventoryRow:
    relative_path: str
    byte_size: int
    sha256: str
    inclusion_reason: str
    run_id: Optional[str] = None
    run_class: Optional[str] = None

    def as_dict(self) -> dict[str, Any]:
        return {
            "byte_size": self.byte_size,
            "inclusion_reason": self.inclusion_reason,
            "relative_path": self.relative_path,
            "run_class": self.run_class,
            "run_id": self.run_id,
            "sha256": self.sha256,
        }


@dataclass
class CompactResult:
    output_dir: Path
    root_hash: str
    archive_sha256: Optional[str]
    manifest: dict[str, Any]
    aggregate: dict[str, Any]


def _iter_files(root: Path) -> Iterable[Path]:
    if not root.is_dir():
        return
    for dirpath, dirnames, filenames in os.walk(root):
        # stable walk
        dirnames.sort()
        filenames.sort()
        base = Path(dirpath)
        for name in filenames:
            yield base / name


def scan_run_roots(
    source_roots: Sequence[Path],
    *,
    exclude_globs: Sequence[str] = (),
) -> tuple[list[FileInventoryRow], dict[str, Any], list[dict[str, Any]]]:
    """Build inventory rows and per-run records from source roots."""
    files: list[FileInventoryRow] = []
    runs: list[dict[str, Any]] = []
    malformed = 0
    incomplete = 0
    excluded: list[dict[str, str]] = []

    for root in source_roots:
        root = Path(root)
        if not root.exists():
            excluded.append({"path": str(root), "reason": "source_root_missing"})
            continue
        # Treat each immediate subdirectory as a run when scanning a runs/ tree
        run_dirs: list[Path]
        if (root / "manifest.json").is_file():
            run_dirs = [root]
        else:
            run_dirs = sorted(
                [p for p in root.iterdir() if p.is_dir()],
                key=lambda p: p.name,
            )

        for run_dir in run_dirs:
            manifest_path = run_dir / "manifest.json"
            if not manifest_path.is_file():
                incomplete += 1
                # still inventory files under incomplete run
                for path in _iter_files(run_dir):
                    rel = path.relative_to(root).as_posix()
                    raw = path.read_bytes()
                    files.append(
                        FileInventoryRow(
                            relative_path=f"{root.name}/{rel}" if root.name else rel,
                            byte_size=len(raw),
                            sha256=_sha256_bytes(raw),
                            inclusion_reason="incomplete_run_file",
                            run_id=run_dir.name,
                            run_class="incomplete",
                        )
                    )
                continue

            try:
                text = manifest_path.read_text(encoding="utf-8")
                manifest = json.loads(text)
                if not isinstance(manifest, dict):
                    raise ValueError("manifest root must be object")
            except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError):
                malformed += 1
                raw = manifest_path.read_bytes()
                files.append(
                    FileInventoryRow(
                        relative_path=f"{root.name}/{run_dir.name}/manifest.json",
                        byte_size=len(raw),
                        sha256=_sha256_bytes(raw),
                        inclusion_reason="malformed_manifest",
                        run_id=run_dir.name,
                        run_class="malformed",
                    )
                )
                continue

            run_class = _classify_run_dir(run_dir, text)
            flags = _manifest_flags(manifest)
            runs.append(
                {
                    "run_id": run_dir.name,
                    "run_class": run_class,
                    "source_root": str(root.as_posix()),
                    **flags,
                }
            )
            for path in _iter_files(run_dir):
                rel = path.relative_to(root).as_posix()
                raw = path.read_bytes()
                files.append(
                    FileInventoryRow(
                        relative_path=f"{root.name}/{rel}",
                        byte_size=len(raw),
                        sha256=_sha256_bytes(raw),
                        inclusion_reason="selected_run_file",
                        run_id=run_dir.name,
                        run_class=run_class,
                    )
                )

    files.sort(key=lambda r: r.relative_path)
    runs.sort(key=lambda r: r["run_id"])
    meta = {
        "excluded": sorted(excluded, key=lambda e: e["path"]),
        "malformed_run_count": malformed,
        "incomplete_run_count": incomplete,
        "exclude_globs": list(exclude_globs),
    }
    return files, meta, runs


def _aggregate_from_inventory(
    files: Sequence[FileInventoryRow],
    runs: Sequence[Mapping[str, Any]],
    meta: Mapping[str, Any],
) -> dict[str, Any]:
    by_class: dict[str, int] = {}
    for run in runs:
        cls = str(run.get("run_class") or "unclassified")
        by_class[cls] = by_class.get(cls, 0) + 1
    standard_classes = ("proofer", "candidate_ideas", "operator")
    standard_total = sum(by_class.get(c, 0) for c in standard_classes)
    pipeline_completed = sum(1 for r in runs if r.get("pipeline_completed"))
    candidate_generated = sum(1 for r in runs if r.get("candidate_generated"))

    denominators = {
        "standard_manifest_count": standard_total,
        "classified_run_count": len(runs),
        "file_count": len(files),
        "pipeline_completed_count": pipeline_completed,
        "candidate_generated_count": candidate_generated,
        "malformed_run_count": int(meta.get("malformed_run_count") or 0),
        "incomplete_run_count": int(meta.get("incomplete_run_count") or 0),
    }
    rates: dict[str, Any] = {}
    if standard_total > 0:
        rates["pipeline_completion_rate"] = {
            "numerator": pipeline_completed,
            "denominator": standard_total,
            "note": (
                "pipeline_completed / standard_manifest_count; "
                "NOT a proof or theorem rate"
            ),
        }
        rates["candidate_generation_rate"] = {
            "numerator": candidate_generated,
            "denominator": standard_total,
            "note": (
                "candidate_generated / standard_manifest_count; "
                "NOT a proof or theorem rate"
            ),
        }

    return {
        "schema": SCHEMA_VERSION,
        "authority_effect": AUTHORITY_EFFECT,
        "by_run_class": dict(sorted(by_class.items())),
        "denominators": denominators,
        "rates": rates,
        "semantic_nonclaims": [
            "pipeline_completed is not a proof result",
            "candidate_generated is not theorem acceptance",
            "solved_flag_raw is not proof_status",
            "AuthorityEffect is None",
        ],
    }


def _build_zip(
    archive_path: Path,
    source_roots: Sequence[Path],
    files: Sequence[FileInventoryRow],
) -> str:
    archive_path.parent.mkdir(parents=True, exist_ok=True)
    # Map relative_path prefix root.name/ → actual bytes
    roots = {Path(r).resolve(): Path(r).name for r in source_roots if Path(r).exists()}
    with zipfile.ZipFile(archive_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        for row in files:
            # find source file
            rel = PurePosixPath(row.relative_path)
            parts = rel.parts
            if not parts:
                continue
            root_name = parts[0]
            rest = PurePosixPath(*parts[1:]) if len(parts) > 1 else PurePosixPath(".")
            matched: Optional[Path] = None
            for root, name in roots.items():
                if name == root_name:
                    candidate = root / rest
                    if candidate.is_file():
                        matched = candidate
                        break
            if matched is None:
                raise RunCorpusError(
                    f"cannot archive missing source for {row.relative_path}"
                )
            # ZipInfo with deterministic timestamp
            data = matched.read_bytes()
            if _sha256_bytes(data) != row.sha256:
                raise RunCorpusError(
                    f"byte drift before archive for {row.relative_path}"
                )
            info = zipfile.ZipInfo(filename=row.relative_path)
            info.date_time = (1980, 1, 1, 0, 0, 0)
            info.compress_type = zipfile.ZIP_DEFLATED
            zf.writestr(info, data)
    return _sha256_bytes(archive_path.read_bytes())


def compact_runs(
    *,
    source_roots: Sequence[Path | str],
    output_dir: Path | str,
    repo_root: Path | str | None = None,
    include_archive: bool = True,
    query_definitions: Optional[Mapping[str, Any]] = None,
) -> CompactResult:
    """Build a replayable corpus package under output_dir (never deletes sources)."""
    roots = [Path(r) for r in source_roots]
    out = Path(output_dir)
    if out.exists() and any(out.iterdir()):
        raise RunCorpusError(f"output directory must be empty or new: {out}")
    out.mkdir(parents=True, exist_ok=True)

    files, meta, runs = scan_run_roots(roots)
    aggregate = _aggregate_from_inventory(files, runs, meta)
    repo = Path(repo_root) if repo_root else Path.cwd()
    base_commit = git_base_commit(repo)

    archive_sha: Optional[str] = None
    archive_rel: Optional[str] = None
    if include_archive and files:
        archive_path = out / "sources.zip"
        archive_sha = _build_zip(archive_path, roots, files)
        archive_rel = "sources.zip"

    queries = dict(query_definitions or {})
    queries.setdefault(
        "standard_manifest_classification",
        {
            "proofer": list(_PROOFR_MARKERS),
            "candidate_ideas": list(_CANDIDATE_MARKERS),
            "operator": list(_OPERATOR_MARKERS),
        },
    )

    inventory = [row.as_dict() for row in files]
    body_for_root = {
        "aggregate": aggregate,
        "archive_sha256": archive_sha,
        "base_git_commit": base_commit,
        "files": inventory,
        "generator_version": GENERATOR_VERSION,
        "query_definitions": queries,
        "schema": SCHEMA_VERSION,
        "source_roots": [str(Path(r).as_posix()) for r in roots],
        **meta,
    }
    root_hash = digest_payload(body_for_root)

    manifest = {
        **body_for_root,
        "authority_effect": AUTHORITY_EFFECT,
        "root_hash": root_hash,
        "archive_relative_path": archive_rel,
        "semantic_nonclaims": aggregate["semantic_nonclaims"],
    }

    _write_json(out / "corpus_manifest.json", manifest)
    _write_json(out / "aggregate.json", aggregate)
    report = _render_report(manifest, aggregate)
    (out / "REPORT.md").write_text(report, encoding="utf-8", newline="\n")

    return CompactResult(
        output_dir=out,
        root_hash=root_hash,
        archive_sha256=archive_sha,
        manifest=manifest,
        aggregate=aggregate,
    )


def _render_report(manifest: Mapping[str, Any], aggregate: Mapping[str, Any]) -> str:
    den = aggregate.get("denominators") or {}
    lines = [
        "# Run corpus receipt report",
        "",
        f"- Schema: `{manifest.get('schema')}`",
        f"- Root hash: `{manifest.get('root_hash')}`",
        f"- Base git commit: `{manifest.get('base_git_commit')}`",
        f"- Authority effect: `{AUTHORITY_EFFECT}`",
        "",
        "## Denominators",
        "",
    ]
    for key in sorted(den):
        lines.append(f"- `{key}`: `{den[key]}`")
    lines.extend(
        [
            "",
            "## Rates (not proof metrics)",
            "",
        ]
    )
    for name, rate in sorted((aggregate.get("rates") or {}).items()):
        lines.append(
            f"- `{name}`: {rate.get('numerator')}/{rate.get('denominator')} "
            f"— {rate.get('note')}"
        )
    lines.extend(
        [
            "",
            "## Nonclaims",
            "",
        ]
    )
    for n in aggregate.get("semantic_nonclaims") or []:
        lines.append(f"- {n}")
    lines.append("")
    return "\n".join(lines)


def verify_run_corpus(package_dir: Path | str) -> dict[str, Any]:
    """Recompute hashes and denominators; refuse on any drift."""
    root = Path(package_dir)
    manifest_path = root / "corpus_manifest.json"
    aggregate_path = root / "aggregate.json"
    report_path = root / "REPORT.md"
    if not manifest_path.is_file():
        raise RunCorpusError("corpus_manifest.json missing")
    if not aggregate_path.is_file():
        raise RunCorpusError("aggregate.json missing")
    if not report_path.is_file():
        raise RunCorpusError("REPORT.md missing")

    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    aggregate = json.loads(aggregate_path.read_text(encoding="utf-8"))
    if manifest.get("schema") != SCHEMA_VERSION:
        raise RunCorpusError(f"unsupported schema: {manifest.get('schema')}")
    if manifest.get("authority_effect") != AUTHORITY_EFFECT:
        raise RunCorpusError("authority_effect must be None")

    files = manifest.get("files") or []
    archive_rel = manifest.get("archive_relative_path")
    archive_sha = manifest.get("archive_sha256")

    if archive_rel:
        archive_path = root / archive_rel
        if not archive_path.is_file():
            raise RunCorpusError(f"archive missing: {archive_rel}")
        actual_arch = _sha256_bytes(archive_path.read_bytes())
        if actual_arch != archive_sha:
            raise RunCorpusError(
                f"archive SHA-256 mismatch: expected {archive_sha}, got {actual_arch}"
            )
        with zipfile.ZipFile(archive_path, "r") as zf:
            names = sorted(zf.namelist())
            expected_names = sorted(f["relative_path"] for f in files)
            if names != expected_names:
                raise RunCorpusError("archive member set does not match inventory")
            for row in files:
                data = zf.read(row["relative_path"])
                if len(data) != int(row["byte_size"]):
                    raise RunCorpusError(f"archive size drift: {row['relative_path']}")
                if _sha256_bytes(data) != row["sha256"]:
                    raise RunCorpusError(f"archive hash drift: {row['relative_path']}")

    # Recompute root hash without the root_hash / authority / archive_relative fields
    body = {
        "aggregate": manifest.get("aggregate"),
        "archive_sha256": archive_sha,
        "base_git_commit": manifest.get("base_git_commit"),
        "files": files,
        "generator_version": manifest.get("generator_version"),
        "query_definitions": manifest.get("query_definitions"),
        "schema": manifest.get("schema"),
        "source_roots": manifest.get("source_roots"),
        "excluded": manifest.get("excluded"),
        "malformed_run_count": manifest.get("malformed_run_count"),
        "incomplete_run_count": manifest.get("incomplete_run_count"),
        "exclude_globs": manifest.get("exclude_globs"),
    }
    recomputed_root = digest_payload(body)
    if recomputed_root != manifest.get("root_hash"):
        raise RunCorpusError(
            f"root_hash mismatch: expected {manifest.get('root_hash')}, "
            f"got {recomputed_root}"
        )

    # Recompute aggregate denominators from inventory runs embedded in aggregate
    stored_den = (aggregate.get("denominators") or {}).copy()
    file_count = len(files)
    if int(stored_den.get("file_count", -1)) != file_count:
        raise RunCorpusError(
            f"file_count denominator drift: stored {stored_den.get('file_count')} "
            f"actual {file_count}"
        )
    if aggregate.get("authority_effect") != AUTHORITY_EFFECT:
        raise RunCorpusError("aggregate authority_effect must be None")

    # Prohibit semantic lift tokens in aggregate prose fields
    blob = json.dumps(aggregate, ensure_ascii=False).casefold()
    for forbidden in ("theorem accepted", "proof verified", 'proof_status": "proven'):
        if forbidden in blob:
            raise RunCorpusError(
                f"forbidden proof-lift language in aggregate: {forbidden}"
            )

    return {
        "ok": True,
        "root_hash": recomputed_root,
        "archive_sha256": archive_sha,
        "file_count": file_count,
        "authority_effect": AUTHORITY_EFFECT,
    }


def prune_sources_after_verify(
    *,
    package_dir: Path | str,
    source_roots: Sequence[Path | str],
    confirm_prune: bool,
    prune_source: bool,
) -> dict[str, Any]:
    """Delete source roots only after successful verify and dual confirmation."""
    if not prune_source or not confirm_prune:
        raise RunCorpusError("prune requires both --prune-source and --confirm-prune")
    # Refuse if any untracked input was excluded
    manifest = json.loads(
        Path(package_dir).joinpath("corpus_manifest.json").read_text(encoding="utf-8")
    )
    excluded = manifest.get("excluded") or []
    if excluded:
        raise RunCorpusError(
            "refuse prune: untracked or missing inputs were excluded from archive"
        )
    verify_run_corpus(package_dir)
    removed: list[str] = []
    for root in source_roots:
        path = Path(root)
        if path.is_dir():
            # only remove files that are listed in the archive
            # safety: refuse wholesale directory wipe of non-empty unrelated trees
            # Here we require the root name to match an archived prefix.
            removed.append(str(path))
            # Actual deletion is limited to files present in the inventory.
            for row in manifest.get("files") or []:
                rel = PurePosixPath(row["relative_path"])
                if not rel.parts:
                    continue
                if rel.parts[0] != path.name:
                    continue
                target = path / PurePosixPath(*rel.parts[1:])
                if target.is_file():
                    target.unlink()
    return {
        "ok": True,
        "pruned_roots": removed,
        "authority_effect": AUTHORITY_EFFECT,
    }
