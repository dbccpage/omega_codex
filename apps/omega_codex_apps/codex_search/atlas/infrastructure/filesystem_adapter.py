"""Local filesystem, YAML parser, reproducible ZIP archive, and script runner adapters."""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any
import zipfile

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result


class LocalFileSystemAdapter:
    """Concrete FileSystemPort backed by pathlib.Path."""

    def exists(self, path: Path) -> bool:
        return Path(path).exists()

    def is_file(self, path: Path) -> bool:
        return Path(path).is_file()

    def read_bytes(self, path: Path) -> Result[bytes, Refusal]:
        try:
            return Ok(Path(path).read_bytes())
        except OSError as exc:
            return Err(Refusal(AtlasErrorCode.IO_ERROR, f"Failed to read {path}: {exc}"))

    def read_text(self, path: Path, encoding: str = "utf-8") -> Result[str, Refusal]:
        try:
            return Ok(Path(path).read_text(encoding=encoding))
        except (OSError, UnicodeError) as exc:
            return Err(Refusal(AtlasErrorCode.IO_ERROR, f"Failed to read {path}: {exc}"))

    def write_bytes(self, path: Path, data: bytes) -> Result[None, Refusal]:
        try:
            dest = Path(path)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            return Ok(None)
        except OSError as exc:
            return Err(Refusal(AtlasErrorCode.IO_ERROR, f"Failed to write {path}: {exc}"))

    def write_text(
        self, path: Path, text: str, encoding: str = "utf-8", newline: str | None = None
    ) -> Result[None, Refusal]:
        try:
            dest = Path(path)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(text, encoding=encoding, newline=newline)
            return Ok(None)
        except OSError as exc:
            return Err(Refusal(AtlasErrorCode.IO_ERROR, f"Failed to write {path}: {exc}"))

    def glob_files(self, directory: Path, pattern: str) -> list[Path]:
        return list(Path(directory).glob(pattern))

    def rglob_files(self, directory: Path, pattern: str) -> list[Path]:
        return list(Path(directory).rglob(pattern))


class PyYamlParserAdapter:
    """Concrete YamlParserPort using PyYAML."""

    def safe_load(self, data: bytes | str) -> Result[Any, Refusal]:
        import yaml

        try:
            return Ok(yaml.safe_load(data))
        except yaml.YAMLError as exc:
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"YAML parse failure: {exc}"))


class ZipArchiveWriterAdapter:
    """Reproducible verified ZIP archive writer using git cat-file --batch."""

    def write_verified_zip(
        self,
        output_path: Path,
        date_tuple: tuple[int, int, int, int, int, int],
        static_entries: list[tuple[str, bytes, int]],
        git_blob_entries: list[tuple[str, str, int]],
        repo_root: Path,
    ) -> Result[None, Refusal]:
        output_path = Path(output_path)
        output_path.parent.mkdir(parents=True, exist_ok=True)

        def write(archive: zipfile.ZipFile, name: str, data: bytes, mode: int = 0o100644) -> None:
            info = zipfile.ZipInfo(name, date_time=date_tuple)
            info.create_system = 3
            info.external_attr = mode << 16
            archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED)

        with tempfile.TemporaryDirectory(dir=output_path.parent) as temp:
            candidate = Path(temp) / "atlas.zip"
            with zipfile.ZipFile(candidate, "w") as archive:
                for name, data, mode in static_entries:
                    write(archive, name, data, mode)
                with subprocess.Popen(
                    ["git", "cat-file", "--batch"],
                    cwd=repo_root,
                    stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                ) as objects:
                    assert objects.stdin is not None and objects.stdout is not None
                    for path, oid, mode in git_blob_entries:
                        objects.stdin.write(oid.encode() + b"\n")
                        objects.stdin.flush()
                        header = objects.stdout.readline().split()
                        if len(header) != 3 or header[:2] != [oid.encode(), b"blob"]:
                            return Err(Refusal(AtlasErrorCode.GIT_ERROR, f"Could not read pinned file at {path}"))
                        data = objects.stdout.read(int(header[2]))
                        if len(data) != int(header[2]) or objects.stdout.read(1) != b"\n":
                            return Err(Refusal(AtlasErrorCode.GIT_ERROR, f"Incomplete Git blob for {path}"))
                        write(archive, path, data, mode)
                    objects.stdin.close()
                    if objects.wait():
                        return Err(Refusal(AtlasErrorCode.GIT_ERROR, "git cat-file failed"))
            with zipfile.ZipFile(candidate) as archive:
                bad = archive.testzip()
                if bad:
                    return Err(Refusal(AtlasErrorCode.IO_ERROR, f"ZIP verification failed at {bad}"))
            candidate.replace(output_path)
        return Ok(None)


class SubprocessScriptRunnerAdapter:
    """Runs sibling scripts under omega_engine_applications/omega_codex_apps/codex_search/atlas with -B."""

    def __init__(self, atlas_ops_dir: Path, repo_root: Path) -> None:
        self._ops_dir = Path(atlas_ops_dir)
        self._root = Path(repo_root)

    def run_python_script(
        self, script_name: str, args: list[str], extra_env: dict[str, str] | None = None
    ) -> Result[None, Refusal]:
        import os

        env = {**os.environ, **extra_env} if extra_env else None
        try:
            subprocess.run(
                [sys.executable, "-B", str(self._ops_dir / script_name), *args],
                cwd=self._root,
                env=env,
                check=True,
            )
            return Ok(None)
        except subprocess.CalledProcessError as exc:
            return Err(Refusal(AtlasErrorCode.EXTERNAL_TOOL_FAILED, f"{script_name} failed: {exc}"))
