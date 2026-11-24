"""Composition root wiring concrete infrastructure adapters into Atlas use cases."""

from __future__ import annotations

from pathlib import Path

from apps.codex_search.atlas.infrastructure import (
    FileSystemExportBundleReader,
    FileSystemExportBundleWriter,
    InkscapePdfRendererAdapter,
    LocalFileSystemAdapter,
    PlaywrightBrowserExportAdapter,
    PyYamlParserAdapter,
    SqliteResearchMemoryStore,
    SubprocessGitRepository,
    SubprocessScriptRunnerAdapter,
    UrllibOpenAIVectorStoreAdapter,
    ZipArchiveWriterAdapter,
)
from apps.codex_search.atlas.use_cases import (
    BuildDagFileIndexUseCase,
    BuildMemoryDbUseCase,
    BuildPacketUseCase,
    BuildReconstructionEditionUseCase,
    BuildReconstructionMapUseCase,
    BuildWallMapUseCase,
    CheckCardUseCase,
    EmbeddingDeltaUseCase,
    ExportReconstructionUseCase,
    ExportSnapshotUseCase,
    FetchSourceUseCase,
    GetDependenciesUseCase,
    GetResultUseCase,
    GetTermClusterUseCase,
    OpenAIInventoryUseCase,
    OpenAISearchUseCase,
    PackageWallAtlasUseCase,
    RefreshWallAtlasUseCase,
    SearchMemoryUseCase,
    VerifyDerivationSourcesUseCase,
    WorkQueueUseCase,
)


class AtlasContainer:
    """Dependency-injection container for the Atlas bounded context."""

    def __init__(self, repo_root: Path, db_path: Path | None = None) -> None:
        self.repo_root = Path(repo_root).resolve()
        self.ops_dir = Path(__file__).resolve().parents[1]
        self.atlas_dir = self.repo_root / "atlas"
        self.db_path = (
            Path(db_path).resolve()
            if db_path is not None
            else self.repo_root / "build" / "omega_memory_export" / "omega_memory.sqlite3"
        )
        self.fs = LocalFileSystemAdapter()
        self.git = SubprocessGitRepository(self.repo_root)
        self.store = SqliteResearchMemoryStore(self.db_path)
        self.bundle_reader = FileSystemExportBundleReader()
        self.bundle_writer = FileSystemExportBundleWriter()
        self.yaml_parser = PyYamlParserAdapter()
        self.archiver = ZipArchiveWriterAdapter()
        self.openai = UrllibOpenAIVectorStoreAdapter()
        self.browser = PlaywrightBrowserExportAdapter()
        self.pdf_renderer = InkscapePdfRendererAdapter()
        self.script_runner = SubprocessScriptRunnerAdapter(self.ops_dir, self.repo_root)

    def export_snapshot(self) -> ExportSnapshotUseCase:
        return ExportSnapshotUseCase(self.git, self.bundle_writer)

    def build_memory_db(self) -> BuildMemoryDbUseCase:
        return BuildMemoryDbUseCase(self.bundle_reader, self.store)

    def get_result(self) -> GetResultUseCase:
        return GetResultUseCase(self.store)

    def get_dependencies(self) -> GetDependenciesUseCase:
        return GetDependenciesUseCase(self.store)

    def get_term_cluster(self) -> GetTermClusterUseCase:
        return GetTermClusterUseCase(self.store)

    def work_queue(self) -> WorkQueueUseCase:
        return WorkQueueUseCase(self.store)

    def embedding_delta(self) -> EmbeddingDeltaUseCase:
        return EmbeddingDeltaUseCase(self.store)

    def check_card(self) -> CheckCardUseCase:
        return CheckCardUseCase(self.store, self.git)

    def search_memory(self) -> SearchMemoryUseCase:
        return SearchMemoryUseCase(self.store)

    def fetch_source(self) -> FetchSourceUseCase:
        return FetchSourceUseCase(self.git)

    def build_packet(self) -> BuildPacketUseCase:
        return BuildPacketUseCase(self.store)

    def openai_inventory(self) -> OpenAIInventoryUseCase:
        return OpenAIInventoryUseCase(self.openai)

    def openai_search(self) -> OpenAISearchUseCase:
        return OpenAISearchUseCase(self.openai)

    def build_reconstruction_edition(self) -> BuildReconstructionEditionUseCase:
        return BuildReconstructionEditionUseCase(self.fs, self.git)

    def build_reconstruction_map(self) -> BuildReconstructionMapUseCase:
        return BuildReconstructionMapUseCase(self.fs, self.git, self.yaml_parser)

    def build_dag_file_index(self) -> BuildDagFileIndexUseCase:
        return BuildDagFileIndexUseCase(self.fs, self.git)

    def export_reconstruction(self) -> ExportReconstructionUseCase:
        return ExportReconstructionUseCase(self.browser)

    def build_wall_map(self) -> BuildWallMapUseCase:
        return BuildWallMapUseCase(self.fs, self.pdf_renderer)

    def package_wall_atlas(self) -> PackageWallAtlasUseCase:
        return PackageWallAtlasUseCase(self.fs, self.git, self.archiver)

    def refresh_wall_atlas(self) -> RefreshWallAtlasUseCase:
        return RefreshWallAtlasUseCase(self.fs, self.git, self.script_runner)

    def verify_derivation_sources(self) -> VerifyDerivationSourcesUseCase:
        return VerifyDerivationSourcesUseCase(self.fs, self.git)
