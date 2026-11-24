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
    onChunk: (chunk: ChatStreamChunk) => void;
    signal?: AbortSignal;
  }): Promise<Result<void, AppError>>;
}
