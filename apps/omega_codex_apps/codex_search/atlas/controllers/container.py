"""Composition root wiring concrete infrastructure adapters into Atlas use cases."""

from __future__ import annotations

from pathlib import Path

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services.dag_v2_reader import ATLAS_HOME
from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure import (
    FastEmbedProvider,
    FileSystemExportBundleReader,
    FileSystemExportBundleWriter,
    InkscapePdfRendererAdapter,
    LocalFileSystemAdapter,
    OpenAIEmbeddingProvider,
    PlaywrightBrowserExportAdapter,
    PsycopgPostgresMemorySync,
    PyYamlParserAdapter,
    ShardedDagV2GraphAdapter,
    SqliteResearchMemoryStore,
    SubprocessGitRepository,
    SubprocessScriptRunnerAdapter,
    UrllibOpenAIVectorStoreAdapter,
    VectorStoreSyncAdapter,
    ZipArchiveWriterAdapter,
)
from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases import (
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
    GetEdgeUseCase,
    GetResultUseCase,
    GetTermClusterUseCase,
    OpenAIInventoryUseCase,
    OpenAISearchUseCase,
    PackageWallAtlasUseCase,
    RefreshWallAtlasUseCase,
    SearchMemoryUseCase,
    SyncPostgresUseCase,
    SyncVectorStoreUseCase,
    VerifyDerivationSourcesUseCase,
    VerifyLocatorsUseCase,
    WorkQueueUseCase,
)


class AtlasContainer:
    """Dependency-injection container for the Atlas bounded context."""

    def __init__(
        self,
        repo_root: Path,
        db_path: Path | None = None,
        *,
        backend: str | None = None,
        postgres_uri: str | None = None,
    ) -> None:
        self.repo_root = Path(repo_root).resolve()
        self.ops_dir = Path(__file__).resolve().parents[1]
        self.atlas_dir = self.repo_root / ATLAS_HOME
        self.db_path = (
            Path(db_path).resolve()
            if db_path is not None
            else self.repo_root / "apps" / "codex_search" / "omega_memory.sqlite3"
        )
        self.fs = LocalFileSystemAdapter()
        self.git = SubprocessGitRepository(self.repo_root)
        selected = backend or ("sqlite" if db_path is not None else "postgres")
        if selected == "postgres":
            from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.local_postgres import (
                local_postgres_dsn,
            )
            from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.postgres_memory_store import (
                PostgresResearchMemoryStore,
            )

            self.postgres_dsn = local_postgres_dsn(self.repo_root, postgres_uri)
            self.store = PostgresResearchMemoryStore(self.postgres_dsn)
        elif selected == "sqlite":
            self.store = SqliteResearchMemoryStore(self.db_path)
        else:
            raise ValueError("backend must be postgres or sqlite")
        self.backend = selected
        self.bundle_reader = FileSystemExportBundleReader()
        self.bundle_writer = FileSystemExportBundleWriter()
        self.yaml_parser = PyYamlParserAdapter()
        self.archiver = ZipArchiveWriterAdapter()
        self.openai = UrllibOpenAIVectorStoreAdapter()
        self.graph_store = ShardedDagV2GraphAdapter(self.repo_root / "dag" / "v2")
        self.vector_sync = VectorStoreSyncAdapter(
            self.repo_root / "apps" / "codex_search" / "stores_config.json",
            self.openai,
        )
        self.browser = PlaywrightBrowserExportAdapter()
        self.pdf_renderer = InkscapePdfRendererAdapter()
        self.script_runner = SubprocessScriptRunnerAdapter(self.ops_dir, self.repo_root)

    def sync_dag(
        self, revision: str = "HEAD", batch_size: int = 128, dry_run: bool = False
    ) -> dict:
        if self.backend != "postgres":
            raise ValueError("Direct DAG refresh requires the PostgreSQL backend")
        from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.postgres_git_dag_sync import (
            PostgresGitDagSync,
        )

        return PostgresGitDagSync(self.postgres_dsn).sync(
            self.repo_root,
            revision,
            batch_size,
            dry_run,
        )

    def export_snapshot(self) -> ExportSnapshotUseCase:
        return ExportSnapshotUseCase(self.git, self.bundle_writer)

    def build_memory_db(self) -> BuildMemoryDbUseCase:
        if self.backend != "sqlite":
            raise ValueError("Bundle ingestion requires explicit offline SQLite; use sync_dag for PostgreSQL")
        return BuildMemoryDbUseCase(
            self.bundle_reader, self.store, graph_store=self.graph_store
        )

    def get_result(self) -> GetResultUseCase:
        return GetResultUseCase(self.store)

    def get_dependencies(self) -> GetDependenciesUseCase:
        return GetDependenciesUseCase(self.store)

    def get_edge(self) -> GetEdgeUseCase:
        return GetEdgeUseCase(self.store)

    def verify_locators(self) -> VerifyLocatorsUseCase:
        return VerifyLocatorsUseCase(self.store)

    def sync_vector_store(self) -> SyncVectorStoreUseCase:
        return SyncVectorStoreUseCase(self.store, self.vector_sync)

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

    def sync_postgres(
        self,
        postgres_uri: str,
        *,
        embedding_provider: str = "fastembed",
        embedding_model: str | None = None,
        openai_api_key: str = "",
    ) -> SyncPostgresUseCase:
        pg_sync = PsycopgPostgresMemorySync(postgres_uri)
        embedder: FastEmbedProvider | OpenAIEmbeddingProvider | None = None
        if embedding_provider == "fastembed":
            embedder = FastEmbedProvider(
                model_name=embedding_model or "BAAI/bge-small-en-v1.5"
            )
        elif embedding_provider == "openai":
            embedder = OpenAIEmbeddingProvider(
                api_key=openai_api_key,
                model_name=embedding_model or "text-embedding-3-small",
            )
        return SyncPostgresUseCase(self.bundle_reader, pg_sync, embedder)
