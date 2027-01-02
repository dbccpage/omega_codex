"""Filesystem adapters for validated export bundle reading and writing."""

from __future__ import annotations

from contextlib import contextmanager
import csv
import hashlib
import json
from pathlib import Path
from typing import Any, Iterator

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.models import V2_EXPORT_KINDS, ExportSummary
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.ports import ValidatedExportBundle
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result


def file_sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


@contextmanager
def verified_export_lines(path: Path, expected_digest: str) -> Iterator[Iterator[str]]:
    """Stream UTF-8 lines while hashing raw bytes; verify digest on context exit."""
    digest = hashlib.sha256()
    with path.open("rb") as stream:

        def lines() -> Iterator[str]:
            for raw in stream:
                digest.update(raw)
                yield raw.decode("utf-8")

        yield lines()
    if digest.hexdigest() != expected_digest:
        raise ValueError(f"SHA-256 mismatch for {path.name} during import")


class FileSystemExportBundleReader:
    """Validate and stream Research Memory export JSONL bundles from disk."""

    def validate_bundle(self, export_dir: Path) -> Result[ValidatedExportBundle, Refusal]:
        export_dir = Path(export_dir)
        summary_file = export_dir / "export_summary.json"
        if not summary_file.exists():
            return Err(Refusal(AtlasErrorCode.MISSING_EXPORT_FILE, f"Missing export_summary.json in {export_dir}"))

        try:
            raw_summary = json.loads(summary_file.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Invalid export_summary.json: {exc}"))

        sum_res = ExportSummary.from_dict(raw_summary)
        if sum_res.is_err:
            return Err(sum_res.unwrap_err())
        summary = sum_res.unwrap()

        cards_file = export_dir / "result_cards.jsonl"
        sec_file = export_dir / "vertex_ai_sections.jsonl"
        chk_file = export_dir / "vertex_ai_chunks.jsonl"
        man_file = export_dir / "vertex_ai_manifest.jsonl"

        for p in (cards_file, sec_file, chk_file, man_file):
            if not p.exists():
                return Err(Refusal(AtlasErrorCode.MISSING_EXPORT_FILE, f"Missing required export file: {p}"))

        sha_checks = [
            (cards_file, summary.result_cards_jsonl_sha256.value),
            (sec_file, summary.sections_jsonl_sha256.value),
            (chk_file, summary.chunks_jsonl_sha256.value),
            (man_file, summary.manifest_jsonl_sha256.value),
        ]
        for fpath, expected_sha in sha_checks:
            actual_sha = file_sha256(fpath)
            if actual_sha != expected_sha:
                return Err(
                    Refusal(
                        AtlasErrorCode.EXPORT_DIGEST_MISMATCH,
                        f"SHA-256 mismatch for {fpath.name}: expected {expected_sha}, actual={actual_sha}",
                    )
                )

        v2_paths = {
            name: export_dir / f"{name}.jsonl"
            for name in V2_EXPORT_KINDS
            if (export_dir / f"{name}.jsonl").is_file()
        }
        for kind, digest_obj in summary.v2_sha256.items():
            v2_file = export_dir / f"{kind}.jsonl"
            if not v2_file.is_file():
                return Err(
                    Refusal(
                        AtlasErrorCode.MISSING_EXPORT_FILE,
                        f"Missing declared DAG v2 export file: {v2_file}",
                    )
                )
            actual_sha = file_sha256(v2_file)
            if actual_sha != digest_obj.value:
                return Err(
                    Refusal(
                        AtlasErrorCode.EXPORT_DIGEST_MISMATCH,
                        f"SHA-256 mismatch for {v2_file.name}: expected {digest_obj.value}, actual={actual_sha}",
                    )
                )
        for kind in sorted(v2_paths):
            if kind not in summary.v2_sha256:
                return Err(
                    Refusal(
                        AtlasErrorCode.EXPORT_DIGEST_MISMATCH,
                        f"Unattested DAG v2 export file {kind}.jsonl missing from export_summary.json v2_sha256",
                    )
                )

        return Ok(
            ValidatedExportBundle(
                summary=summary,
                snapshot_revision=summary.snapshot_revision.value,
                cards_path=cards_file,
                sections_path=sec_file,
                chunks_path=chk_file,
                manifest_path=man_file,
                v2_paths=v2_paths,
            )
        )

    def stream_verified_lines(self, path: Path, expected_digest: str):
        return verified_export_lines(Path(path), expected_digest)


class _ExportStreamsHandle:
    def __init__(self, out_dir: Path) -> None:
        self._out_dir = out_dir
        self._sections_path = out_dir / "vertex_ai_sections.jsonl"
        self._chunks_path = out_dir / "vertex_ai_chunks.jsonl"
        self._cards_path = out_dir / "result_cards.jsonl"
        self._man_jsonl_path = out_dir / "vertex_ai_manifest.jsonl"
        self._man_tsv_path = out_dir / "vertex_ai_manifest.tsv"
        self._sec_f: Any = None
        self._chk_f: Any = None
        self._crd_f: Any = None
        self._mf_f: Any = None
        self._tf_f: Any = None
        self._tsv_writer: Any = None

    def __enter__(self) -> "_ExportStreamsHandle":
        self._out_dir.mkdir(parents=True, exist_ok=True)
        self._sec_f = self._sections_path.open("w", encoding="utf-8", newline="\n")
        self._chk_f = self._chunks_path.open("w", encoding="utf-8", newline="\n")
        self._crd_f = self._cards_path.open("w", encoding="utf-8", newline="\n")
        self._mf_f = self._man_jsonl_path.open("w", encoding="utf-8", newline="\n")
        self._tf_f = self._man_tsv_path.open("w", encoding="utf-8", newline="\n")
        self._tsv_writer = csv.writer(self._tf_f, delimiter="\t", lineterminator="\n")
        self._v2_files: dict[str, Any] = {}
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        for stream in (self._sec_f, self._chk_f, self._crd_f, self._mf_f, self._tf_f, *self._v2_files.values()):
            if stream is not None:
                stream.close()

    def write_section(self, line: str) -> None:
        self._sec_f.write(line)

    def write_chunk(self, line: str) -> None:
        self._chk_f.write(line)

    def write_card(self, line: str) -> None:
        self._crd_f.write(line)

    def write_manifest_jsonl(self, line: str) -> None:
        self._mf_f.write(line)

    def write_v2_record(self, kind: str, line: str) -> None:
        if kind not in self._v2_files:
            v2_path = self._out_dir / f"{kind}.jsonl"
            self._v2_files[kind] = v2_path.open("w", encoding="utf-8", newline="\n")
        self._v2_files[kind].write(line)

    def write_manifest_tsv_header(self, row: list[Any]) -> None:
        self._tsv_writer.writerow(row)

    def write_manifest_tsv_row(self, row: list[Any]) -> None:
        self._tsv_writer.writerow(row)

    def finalize_digests(self) -> dict[str, Any]:
        for stream in (self._sec_f, self._chk_f, self._crd_f, self._mf_f, self._tf_f, *self._v2_files.values()):
            if stream is not None:
                stream.flush()
        v2_digests = {
            kind: file_sha256(self._out_dir / f"{kind}.jsonl")
            for kind in sorted(self._v2_files)
        }
        return {
            "sections": file_sha256(self._sections_path),
            "chunks": file_sha256(self._chunks_path),
            "cards": file_sha256(self._cards_path),
            "manifest": file_sha256(self._man_jsonl_path),
            "v2_sha256": v2_digests,
        }

    def write_summary(self, summary: dict[str, Any]) -> None:
        (self._out_dir / "export_summary.json").write_text(
            json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )


class FileSystemExportBundleWriter:
    """Write exported JSONL/TSV/summary artifacts to a target directory."""

    def open_export_streams(self, out_dir: Path) -> _ExportStreamsHandle:
        return _ExportStreamsHandle(Path(out_dir))

    def write_snapshot_export(
        self,
        out_dir: Any,
        summary: dict[str, Any],
        sections_jsonl: Any,
        chunks_jsonl: Any,
        cards_jsonl: Any,
        manifest_jsonl: Any,
        manifest_tsv_rows: Any,
    ) -> Result[dict[str, Any], Refusal]:
        with self.open_export_streams(Path(out_dir)) as h:
            for line in sections_jsonl:
                h.write_section(line)
            for line in chunks_jsonl:
                h.write_chunk(line)
            for line in cards_jsonl:
                h.write_card(line)
            for line in manifest_jsonl:
                h.write_manifest_jsonl(line)
            for idx, row in enumerate(manifest_tsv_rows):
                if idx == 0:
                    h.write_manifest_tsv_header(row)
                else:
                    h.write_manifest_tsv_row(row)
            h.write_summary(summary)
        return Ok(summary)
