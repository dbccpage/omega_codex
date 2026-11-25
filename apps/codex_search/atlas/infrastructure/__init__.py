"""Infrastructure adapters for Omega Codex Atlas."""

from __future__ import annotations

from .browser_export_adapter import PlaywrightBrowserExportAdapter
from .embedding_providers import FastEmbedProvider, OpenAIEmbeddingProvider
from .export_bundle_fs import (
    FileSystemExportBundleReader,
    FileSystemExportBundleWriter,
    file_sha256,
    verified_export_lines,
)
from .filesystem_adapter import (
    LocalFileSystemAdapter,
    PyYamlParserAdapter,
    SubprocessScriptRunnerAdapter,
    ZipArchiveWriterAdapter,
)
from .git_adapter import SubprocessGitRepository
from .inkscape_adapter import InkscapePdfRendererAdapter
from .openai_adapter import UrllibOpenAIVectorStoreAdapter
from .postgres_memory_sync import PsycopgPostgresMemorySync
from .sqlite_memory_store import (
    SqliteResearchMemoryStore,
    init_db,
    resolve_snapshot_on_conn,
)

__all__ = [
    "FastEmbedProvider",
    "FileSystemExportBundleReader",
    "FileSystemExportBundleWriter",
    "InkscapePdfRendererAdapter",
    "LocalFileSystemAdapter",
    "OpenAIEmbeddingProvider",
    "PlaywrightBrowserExportAdapter",
    "PsycopgPostgresMemorySync",
    "PyYamlParserAdapter",
    "SqliteResearchMemoryStore",
    "SubprocessGitRepository",
    "SubprocessScriptRunnerAdapter",
    "UrllibOpenAIVectorStoreAdapter",
    "ZipArchiveWriterAdapter",
    "file_sha256",
    "init_db",
    "resolve_snapshot_on_conn",
    "verified_export_lines",
]
