"""Port protocols for filesystem, YAML parsing, and reproducible archive creation."""

from __future__ import annotations

from typing import Any, Protocol

from ..rop import Refusal, Result


class FileSystemPort(Protocol):
    """Protocol for local file read/write operations."""

    def exists(self, path: Any) -> bool:
        ...

    def is_file(self, path: Any) -> bool:
        ...

    def read_bytes(self, path: Any) -> Result[bytes, Refusal]:
        ...

    def read_text(self, path: Any, encoding: str = "utf-8") -> Result[str, Refusal]:
        ...

    def write_bytes(self, path: Any, data: bytes) -> Result[None, Refusal]:
        ...

    def write_text(
        self, path: Any, text: str, encoding: str = "utf-8", newline: str | None = None
    ) -> Result[None, Refusal]:
        ...

    def glob_files(self, directory: Any, pattern: str) -> list[Any]:
        ...

    def rglob_files(self, directory: Any, pattern: str) -> list[Any]:
        ...


class YamlParserPort(Protocol):
    """Protocol for safe YAML parsing."""

    def safe_load(self, data: bytes | str) -> Result[Any, Refusal]:
        ...


class ArchiveWriterPort(Protocol):
    """Protocol for creating and verifying deterministic offline ZIP bundles."""

    def write_verified_zip(
        self,
        output_path: Any,
        date_tuple: tuple[int, int, int, int, int, int],
        static_entries: list[tuple[str, bytes, int]],
        git_blob_entries: list[tuple[str, str, int]],
        repo_root: Any,
    ) -> Result[None, Refusal]:
        ...
