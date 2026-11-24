export type ThemeMode = "light" | "medium" | "dark";

export type StatusCategory =
  | "DERIVED_VERIFIED"
  | "DERIVED_CONDITIONAL"
  | "OPEN_OBLIGATION"
  | "PRICED_OBLIGATION"
  | "SUPPLIED_HOST_TERMS"
  | "ARCHIVED_UNREPLAYED"
  | "UNRECONSTRUCTED_EMPIRICAL"
  | "DISCHARGED_OBLIGATION"
  | "PLANNED_STAGE"
  | "UNKNOWN";

export type PlaceGroup = "SPINE_RUNG" | "BAND" | "INTAKE" | "UNPLACED";

export interface SnapshotManifest {
  readonly gitRevision: string;
  readonly claimMapRevision: string | null;
  readonly preferredPathRule: string;
  readonly nodeCount: number;
  readonly edgeCount: number;
  readonly evidenceCount: number;
  readonly fileCount: number;
  readonly openObligationCount: number;
  readonly readingStepCount: number;
  readonly rungMicroStepCount: number;
  readonly claimMapLinkCount: number;
  readonly atlasSectionCount: number;
  readonly changelogCount: number;
  readonly provenanceCount: number;
  readonly tfqmCount: number;
  readonly wallAssetCount: number;
  readonly blobUploadedCount: number;
  readonly blobOmittedCount: number;
  readonly generatedAt: string;
}

export interface ClaimSummary {
  readonly id: string;
  readonly code: string;
  readonly title: string;
  readonly statement: string;
  readonly bucket: string;
  readonly statusDetail: string;
  readonly statusCategory: StatusCategory;
  readonly isOpenObligation: boolean;
  readonly layer: string;
  readonly place: string;
  readonly holdsOn: readonly string[];
  readonly definesTerms: readonly string[];
  readonly statementSha256: string;
}

export interface EdgeRecord {
  readonly ordinal: number;
  readonly fromId: string;
  readonly toId: string;
  readonly kind: string;
  readonly isDeductive: boolean;
  readonly note: string;
}

export interface EvidenceRecord {
  readonly ordinal: number;
  readonly claimId: string;
  readonly role: string;
  readonly rawRef: string;
  readonly resolvedPath: string | null;
  readonly fragment: string | null;
  readonly symbol: string | null;
  readonly annotation: string | null;
  readonly pathExists: boolean;
}

export interface ClaimMapLink {
  readonly dagId: string;
  readonly ledgerClaimId: string;
  readonly linkStrength: "primary" | "claim_specific" | "context";
  readonly ledgerStatus: string;
  readonly ledgerLines: string;
  readonly hasAtlasProse: boolean;
  readonly atlasProseLines: readonly number[];
}

export interface AtlasPassage {
  readonly sourceLine: number;
  readonly heading: string;
  readonly body: string;
}

export interface ClaimCardDetail {
  readonly claim: ClaimSummary;
  readonly evidence: readonly EvidenceRecord[];
  readonly incomingEdges: readonly EdgeRecord[];
  readonly outgoingEdges: readonly EdgeRecord[];
  readonly termSuppliers: Readonly<Record<string, string>>;
  readonly claimMapLinks: readonly ClaimMapLink[];
  readonly atlasPassages: readonly AtlasPassage[];
  readonly onReadingPath: boolean;
  readonly readingRung: string | null;
}

export interface ObligationCheckRow {
  readonly targetId: string;
  readonly title: string;
  readonly bucket: string;
  readonly statusDetail: string;
  readonly statusCategory: StatusCategory;
  readonly isOpenObligation: boolean;
  readonly hopDepth: number;
  readonly edgeKind: string;
}

export interface ObligationCheckResult {
  readonly claimId: string;
  readonly checkKind: "reading_path_closure" | "incoming_depth_2";
  readonly includeMotivationEdges: boolean;
  readonly rows: readonly ObligationCheckRow[];
  readonly pricedIntermediateSteps: readonly { readonly step: string; readonly price: string }[];
}

export interface OpenObligationItem {
  readonly dagId: string;
  readonly place: string;
  readonly placeGroup: PlaceGroup;
  readonly dagStatus: string;
  readonly statusCategory: StatusCategory;
  readonly title: string;
  readonly statement: string;
  readonly sourceDocuments: readonly string[];
  readonly localFollowup: string;
}

export interface SearchHit {
  readonly id: string;
  readonly code: string;
  readonly title: string;
  readonly bucket: string;
  readonly statusDetail: string;
  readonly statusCategory: StatusCategory;
  readonly place: string;
  readonly matchKind: "exact_id" | "full_text";
  readonly score: number;
}

export interface TrackedFileItem {
  readonly path: string;
  readonly gitMode: string;
  readonly gitBlob: string;
  readonly bytes: number;
  readonly topic: string;
  readonly kind: string;
  readonly preferredPath: string;
  readonly sameBlobPaths: number;
  readonly ownerIds: readonly string[];
  readonly previousPaths: readonly string[];
}

export interface SourceBlobView {
  readonly path: string;
  readonly gitBlob: string | null;
  readonly byteSize: number;
  readonly contentType: string;
  readonly bodyOmitted: boolean;
  readonly isCited: boolean;
  readonly content: string | null;
  readonly headExcerpt: string | null;
  readonly headExcerptLines: number;
  readonly snapshotRevision: string;
}

export interface RungInfo {
  readonly rungKey: string;
  readonly rungOrder: number;
  readonly name: string;
  readonly about: string;
  readonly exitTest: string;
  readonly status: string;
  readonly forcedSummary: string;
  readonly admittedSummary: string;
  readonly missingSummary: string;
}

export interface ReadingStepItem {
  readonly rung: string;
  readonly stepInRung: number;
  readonly dagId: string;
  readonly caption: string;
  readonly priceOrResultOnTerms: string;
  readonly rungSection: string;
  readonly openObligationsInClosure: readonly string[];
  readonly inputClosureDagIds: readonly string[];
  readonly pricedIntermediateSteps: readonly { readonly step: string; readonly price: string }[];
  readonly ledgerGap: string;
  readonly remainingObligation: string;
}

export interface RungMicroStepItem {
  readonly rung: string;
  readonly rowOrdinal: number;
  readonly section: string;
  readonly dagId: string;
  readonly stepInRecord: number;
  readonly stepLabel: string;
  readonly price: string;
  readonly directTerms: string;
  readonly dagStatus: string;
}

export interface AtlasSectionItem {
  readonly ordinal: number;
  readonly level: number;
  readonly anchor: string;
  readonly heading: string;
  readonly lineStart: number;
  readonly lineEnd: number;
  readonly body: string;
  readonly bodyTruncated: boolean;
  readonly referencedIds: readonly string[];
}

export interface ChangelogItem {
  readonly ordinal: number;
  readonly heading: string;
  readonly lineStart: number;
  readonly body: string;
  readonly referencedIds: readonly string[];
}

export interface ProvenanceItem {
  readonly ordinal: number;
  readonly currentPath: string;
  readonly sourcePath: string;
  readonly sha256: string;
  readonly sizeBytes: number;
  readonly editedAfterCopy: boolean;
  readonly category: string;
}

export interface TfqmRecordItem {
  readonly ordinal: number;
  readonly sourceRevision: string;
  readonly recordType: string;
  readonly recordId: string;
  readonly stage: string;
  readonly status: string;
  readonly jointInputs: readonly string[];
  readonly outputId: string;
  readonly summary: string;
}

export interface TfqmBundle {
  readonly migrationMarkdown: string;
  readonly atlasReadmeMarkdown: string;
  readonly records: readonly TfqmRecordItem[];
}

export interface WallAssetItem {
  readonly assetKey: string;
  readonly title: string;
  readonly rung: string | null;
  readonly mediaType: string;
  readonly byteSize: number;
  readonly url: string;
}

export interface AuthSession {
  readonly userId: string;
  readonly email: string;
  readonly mode: "supabase" | "local_preview";
}

export interface ChatProviderInfo {
  readonly id: string;
  readonly label: string;
  readonly available: boolean;
  readonly defaultModel: string;
  readonly kind: "external_llm" | "deterministic_local";
}

export interface ChatCitation {
  readonly id: string;
  readonly title: string;
  readonly bucket: string;
  readonly statusDetail: string;
  readonly place: string;
}

export type ChatStreamChunk =
  | {
      readonly type: "META";
      readonly snapshotRevision: string;
      readonly provider: string;
      readonly providerLabel: string;
      readonly model: string;
      readonly providerKind: string;
    }
  | { readonly type: "THOUGHT"; readonly text: string }
  | { readonly type: "CITATION"; readonly citation: ChatCitation }
  | { readonly type: "FINAL_RESPONSE"; readonly text: string }
  | { readonly type: "SUGGESTION"; readonly text: string }
  | { readonly type: "ERROR"; readonly message: string }
  | { readonly type: "DONE" };
