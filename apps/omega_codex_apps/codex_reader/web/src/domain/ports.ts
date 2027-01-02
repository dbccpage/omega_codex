import type {
  AtlasSectionItem,
  AuthSession,
  ChangelogItem,
  ChatProviderInfo,
  ChatStreamChunk,
  ClaimCardDetail,
  ObligationCheckResult,
  OpenObligationItem,
  PlaceGroup,
  ProvenanceItem,
  ReadingStepItem,
  RungInfo,
  RungMicroStepItem,
  SearchHit,
  SnapshotManifest,
  SourceBlobView,
  TfqmBundle,
  ThemeMode,
  TrackedFileItem,
  WallAssetItem,
} from "./models";
import type {
  ContextPacketV2,
  EdgeDetailV2,
  GapsReportV2,
  GraphOverviewV2,
  HybridSearchResultV2,
  IngestSourceResultV2,
  LeaseClaimResultV2,
  NodeDetailV2,
  PaperCompileResultV2,
  PrerequisiteChainV2,
  ProposalRecordV2,
} from "./v2Models";
import type { AppError, Result } from "./result";

export interface AuthPort {
  getSession(): Promise<Result<AuthSession | null, AppError>>;
  signInWithPassword(email: string, password: string): Promise<Result<AuthSession, AppError>>;
  signOut(): Promise<Result<void, AppError>>;
  readonly mode: "supabase" | "local_preview";
}

export interface PreferencesPort {
  getTheme(): ThemeMode;
  setTheme(theme: ThemeMode): void;
}

export interface CatalogQueryPort {
  getManifest(): Promise<Result<SnapshotManifest, AppError>>;
  listOpenObligations(filter?: {
    placeGroup?: PlaceGroup | "ALL";
    place?: string;
    statusCategory?: string;
    query?: string;
  }): Promise<Result<readonly OpenObligationItem[], AppError>>;
  getClaimCard(claimId: string): Promise<Result<ClaimCardDetail, AppError>>;
  runObligationCheck(
    claimId: string,
    includeMotivationEdges: boolean
  ): Promise<Result<ObligationCheckResult, AppError>>;
  searchClaims(query: string, limit?: number): Promise<Result<readonly SearchHit[], AppError>>;
  listFiles(filter?: {
    owner?: string;
    pathPrefix?: string;
    kind?: string;
    query?: string;
  }): Promise<Result<readonly TrackedFileItem[], AppError>>;
  listRungs(): Promise<Result<readonly RungInfo[], AppError>>;
  listReadingSteps(rung: string): Promise<Result<readonly ReadingStepItem[], AppError>>;
  listRungMicroSteps(rung: string): Promise<Result<readonly RungMicroStepItem[], AppError>>;
  listAllReadingSteps(): Promise<Result<readonly ReadingStepItem[], AppError>>;
  listAtlasSections(query?: string): Promise<Result<readonly AtlasSectionItem[], AppError>>;
  listChangelog(): Promise<Result<readonly ChangelogItem[], AppError>>;
  listProvenance(query?: string): Promise<Result<readonly ProvenanceItem[], AppError>>;
  getTfqmBundle(): Promise<Result<TfqmBundle, AppError>>;
  listWallAssets(): Promise<Result<readonly WallAssetItem[], AppError>>;
  getStatusBreakdown(): Promise<
    Result<
      {
        readonly byBucketStatus: readonly {
          readonly bucket: string;
          readonly statusDetail: string;
          readonly count: number;
        }[];
        readonly byPlaceGroup: readonly {
          readonly placeGroup: string;
          readonly count: number;
        }[];
        readonly byRungBucket: readonly {
          readonly rung: string;
          readonly derived: number;
          readonly owed: number;
          readonly imagined: number;
        }[];
      },
      AppError
    >
  >;
}

export interface SourceBlobPort {
  readSource(path: string): Promise<Result<SourceBlobView, AppError>>;
}

export interface ChatPort {
  listProviders(): Promise<Result<readonly ChatProviderInfo[], AppError>>;
  streamQuery(params: {
    query: string;
    history: readonly { readonly role: "user" | "assistant"; readonly content: string }[];
    provider: string;
    activeClaimId?: string;
    endpoint?: "/api/v2/chat" | "/api/chat";
    onChunk: (chunk: ChatStreamChunk) => void;
    signal?: AbortSignal;
  }): Promise<Result<void, AppError>>;
}

export interface DagV2Port {
  getOverview(
    params?: { readonly limit?: number; readonly subject?: string; readonly bucket?: string },
    signal?: AbortSignal
  ): Promise<Result<GraphOverviewV2, AppError>>;
  getNode(nodeId: string, signal?: AbortSignal): Promise<Result<NodeDetailV2, AppError>>;
  getEdge(edgeId: string, signal?: AbortSignal): Promise<Result<EdgeDetailV2, AppError>>;
  getPrerequisiteChain(
    nodeId: string,
    includeNonDeductive?: boolean,
    signal?: AbortSignal
  ): Promise<Result<PrerequisiteChainV2, AppError>>;
  searchHybrid(
    req: {
      readonly query: string;
      readonly snapshot_revision?: number | null;
      readonly subject_filter?: string | null;
      readonly bucket_filter?: string | null;
      readonly limit?: number;
    },
    signal?: AbortSignal
  ): Promise<Result<HybridSearchResultV2, AppError>>;
  buildPacket(
    req: {
      readonly question: string;
      readonly token_budget?: number;
      readonly snapshot_revision?: number | null;
      readonly subject_filter?: string | null;
    },
    signal?: AbortSignal
  ): Promise<Result<ContextPacketV2, AppError>>;
  getGaps(
    params?: { readonly limit?: number; readonly kind?: string; readonly subject?: string },
    signal?: AbortSignal
  ): Promise<Result<GapsReportV2, AppError>>;
  claimLease(req: {
    readonly target_id: string;
    readonly queue?: string;
    readonly agent_id: string;
    readonly snapshot_revision?: number | string;
    readonly ttl_seconds?: number;
  }): Promise<Result<LeaseClaimResultV2, AppError>>;
  proposeNode(req: Record<string, unknown>): Promise<Result<ProposalRecordV2, AppError>>;
  proposeEdge(req: Record<string, unknown>): Promise<Result<ProposalRecordV2, AppError>>;
  verifyProposal(proposalId: string): Promise<Result<ProposalRecordV2, AppError>>;
  compilePaper(req: {
    readonly dag_ids: readonly string[];
    readonly allow_conditional?: boolean;
    readonly out_dir?: string;
  }): Promise<Result<PaperCompileResultV2, AppError>>;
  ingestSource(req: {
    readonly scheme: string;
    readonly identifier: string;
    readonly uri: string;
    readonly media_type: string;
    readonly filename?: string;
    readonly content: string;
    readonly content_sha256: string;
    readonly attach_to: string;
  }): Promise<Result<IngestSourceResultV2, AppError>>;
}
