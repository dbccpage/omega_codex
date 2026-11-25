export type DagBucketV2 = "DERIVED" | "OWED" | "IMAGINED";

export type NodeGateStatusV2 =
  | "APPROVED"
  | "LEGACY_UNATTESTED"
  | "OWED"
  | "BLOCKED"
  | "QUARANTINED_UNVERIFIED"
  | "NEEDS_RE_REVIEW";

export type EdgeGateStatusV2 =
  | "APPROVED"
  | "LEGACY_UNATTESTED"
  | "BLOCKED"
  | "QUARANTINED_UNVERIFIED";

export type EdgeKindV2 =
  | "derives"
  | "supplies_terms"
  | "extends_to"
  | "discharges"
  | "motivates_bridge";

export type LocatorHealthStatus =
  | "PRESENT"
  | "MISSING"
  | "HASH_MISMATCH"
  | "TRUNCATED"
  | "UNVERIFIED_EXTERNAL";

export interface SubjectRef {
  readonly system: string;
  readonly code: string;
  readonly label?: string;
}

export interface SubjectSystemInfo {
  readonly system: string;
  readonly domain: string;
  readonly label: string;
  readonly url?: string;
  readonly code_pattern?: string;
  readonly cross_domain_default_edge?: string;
}

export type ArtifactLocator =
  | {
      readonly kind: "local_disk";
      readonly role: string;
      readonly path: string;
      readonly line_start?: number;
      readonly line_end?: number;
      readonly content_sha256?: string;
      readonly symbol?: string;
      readonly health_status?: LocatorHealthStatus;
    }
  | {
      readonly kind: "git_blob";
      readonly role: string;
      readonly repo: string;
      readonly commit_sha: string;
      readonly path: string;
      readonly git_blob_sha?: string;
      readonly line_start?: number;
      readonly line_end?: number;
      readonly symbol?: string;
      readonly health_status?: LocatorHealthStatus;
    }
  | {
      readonly kind: "lean_decl";
      readonly role: string;
      readonly module: string;
      readonly file: string;
      readonly theorems: readonly string[];
      readonly receipt_path?: string;
      readonly allowed_axioms?: readonly string[];
      readonly source_sha256?: string;
      readonly health_status?: LocatorHealthStatus;
    }
  | {
      readonly kind: "rust_check";
      readonly role: string;
      readonly crate: string;
      readonly target: string;
      readonly test_name?: string;
      readonly file?: string;
      readonly receipt_path?: string;
      readonly bound_sha256?: string;
      readonly health_status?: LocatorHealthStatus;
    }
  | {
      readonly kind: "vector_store";
      readonly role: string;
      readonly provider: string;
      readonly store_id: string;
      readonly file_id: string;
      readonly chunk_id?: string;
      readonly embedding_text_sha256?: string;
      readonly health_status?: LocatorHealthStatus;
    }
  | {
      readonly kind: "postgres_pgvector";
      readonly role: string;
      readonly dsn_alias: string;
      readonly schema: string;
      readonly table: string;
      readonly primary_key: string;
      readonly snapshot_revision?: string;
      readonly health_status?: LocatorHealthStatus;
    }
  | {
      readonly kind: "graph_db";
      readonly role: string;
      readonly engine: string;
      readonly node_uri: string;
      readonly query?: string;
      readonly health_status?: LocatorHealthStatus;
    }
  | {
      readonly kind: "object_storage";
      readonly role: string;
      readonly provider: string;
      readonly bucket: string;
      readonly storage_key: string;
      readonly content_sha256: string;
      readonly byte_size?: number;
      readonly health_status?: LocatorHealthStatus;
    }
  | {
      readonly kind: "external_uri";
      readonly role: string;
      readonly scheme: "zenodo" | "arxiv" | "doi" | "url" | string;
      readonly uri: string;
      readonly identifier: string;
      readonly cached_cas_sha256?: string;
      readonly triage_disposition?: string;
      readonly health_status?: LocatorHealthStatus;
    };

export interface EdgeTermsDoc {
  readonly doc_id: string;
  readonly title: string;
  readonly rule_ids: readonly string[];
  readonly terms_applied: readonly string[];
  readonly rationale: string;
  readonly countermodels_and_excluded_scope: readonly string[];
  readonly witness_locators: readonly ArtifactLocator[];
  readonly approval_status: "APPROVED" | "PENDING" | "REJECTED" | "LEGACY_UNATTESTED";
  readonly doc_sha256: string;
  readonly reviewer_ref?: string;
}

export interface EdgeTransitionV2 {
  readonly edge_id: string;
  readonly from_id: string;
  readonly to_id: string;
  readonly kind: EdgeKindV2;
  readonly is_deductive: boolean;
  readonly terms_applied: readonly string[];
  readonly edge_terms_docs: readonly EdgeTermsDoc[];
  readonly resolved_terms_docs?: readonly EdgeTermsDoc[];
  readonly gate_status: EdgeGateStatusV2;
  readonly gate_receipt_sha256?: string | null;
  readonly note: string;
}

export interface GateCheck {
  readonly name: string;
  readonly status: "PASS" | "FAIL" | "WARN" | "SKIP";
  readonly detail?: string;
}

export interface GateReceipt {
  readonly schema_version: string;
  readonly target_id: string;
  readonly target_kind: "node" | "edge" | "subgraph" | "proposal";
  readonly status: "PASS" | "BLOCKED" | "QUARANTINED";
  readonly checks: readonly GateCheck[];
  readonly receipt_sha256: string;
  readonly evaluated_at_utc: string;
}

export interface DagNodeV2 {
  readonly schema_version: string;
  readonly id: string;
  readonly code: string;
  readonly title: string;
  readonly statement: string;
  readonly statement_sha256: string;
  readonly bucket: DagBucketV2;
  readonly status_detail: string;
  readonly layer: string;
  readonly holds_on: readonly string[];
  readonly defines_terms: readonly string[];
  readonly subjects: readonly SubjectRef[];
  readonly outgoing_edge_ids: readonly string[];
  readonly incoming_edge_ids: readonly string[];
  readonly artifacts: readonly ArtifactLocator[];
  readonly revision: number;
  readonly gate_status: NodeGateStatusV2;
}

export interface GraphOverviewV2 {
  readonly schema_version: string;
  readonly snapshot_seq: number;
  readonly total_nodes: number;
  readonly total_edges: number;
  readonly buckets: Readonly<Record<string, number>>;
  readonly gate_statuses: Readonly<Record<string, number>>;
  readonly subject_systems: readonly SubjectSystemInfo[];
  readonly nodes: readonly DagNodeV2[];
  readonly edges: readonly EdgeTransitionV2[];
}

export interface NodeDetailV2 {
  readonly snapshot_seq: number;
  readonly node: DagNodeV2;
  readonly outgoing_edges: readonly EdgeTransitionV2[];
  readonly incoming_edges: readonly EdgeTransitionV2[];
  readonly gate_receipt: GateReceipt | null;
}

export interface EdgeGapDiagnostic {
  readonly gap_kind: string;
  readonly target_id: string;
  readonly detail: string;
}

export interface EdgeDetailV2 {
  readonly snapshot_seq: number;
  readonly edge: EdgeTransitionV2;
  readonly edge_terms_docs: readonly EdgeTermsDoc[];
  readonly from_node: DagNodeV2 | null;
  readonly to_node: DagNodeV2 | null;
  readonly gate_receipt: GateReceipt | null;
  readonly gate_status: EdgeGateStatusV2;
  readonly gap_diagnostics: readonly EdgeGapDiagnostic[];
}

export interface PrerequisiteChainV2 {
  readonly snapshot_seq: number;
  readonly node_id: string;
  readonly include_non_deductive: boolean;
  readonly prerequisiteChain: readonly string[];
  readonly requires: readonly string[];
  readonly enables: readonly string[];
  readonly edges: readonly EdgeTransitionV2[];
  readonly motivates_bridges: readonly EdgeTransitionV2[];
}

export interface HybridSearchHitV2 {
  readonly id: string;
  readonly claim_id: string;
  readonly snapshot_version: string;
  readonly code: string;
  readonly title: string;
  readonly bucket: string;
  readonly status_detail: string;
  readonly gate_status: string;
  readonly holds_on: readonly string[];
  readonly subjects: readonly string[];
  readonly subject_refs: readonly SubjectRef[];
  readonly score: number;
}

export interface HybridSearchResultV2 {
  readonly snapshot_seq: number;
  readonly snapshot_version: string;
  readonly query: string;
  readonly subject_filter: string | null;
  readonly bucket_filter: string | null;
  readonly hits: readonly HybridSearchHitV2[];
}

export interface ContextPacketTermDef {
  readonly supplier_id: string;
  readonly status_detail: string;
  readonly statement: string;
}

export interface ContextPacketV2 {
  readonly snapshot_seq: number;
  readonly snapshot_revision: string;
  readonly question: string;
  readonly token_budget: number;
  readonly estimated_tokens_used: number;
  readonly token_estimate_method: string;
  readonly budget_status: string;
  readonly included_nodes: readonly {
    readonly id: string;
    readonly title: string;
    readonly bucket: string;
    readonly status_detail: string;
    readonly gate_status: string;
    readonly holds_on: readonly string[];
    readonly statement: string;
  }[];
  readonly included_edges: readonly {
    readonly edge_id: string;
    readonly from_id: string;
    readonly to_id: string;
    readonly kind: string;
    readonly gate_status: string;
  }[];
  readonly included_terms_docs: readonly EdgeTermsDoc[];
  readonly omitted_count: number;
  readonly omitted_by_budget: readonly { readonly id: string; readonly estimated_tokens: number }[];
  readonly included_term_definitions: Readonly<Record<string, readonly ContextPacketTermDef[]>>;
}

export type GapKindV2 =
  | "owed"
  | "legacy_unattested"
  | "unapproved_edges"
  | "broken_locators"
  | "stale_reviews";

export interface GapItemV2 {
  readonly gap_kind: string;
  readonly target_id: string;
  readonly detail: string;
}

export interface GapsReportV2 {
  readonly snapshot_seq: number;
  readonly snapshot_version: string;
  readonly owed_nodes: readonly { readonly id: string; readonly title: string; readonly status_detail: string }[];
  readonly legacy_unattested_nodes: readonly { readonly id: string; readonly title: string; readonly bucket: string }[];
  readonly unapproved_edges: readonly {
    readonly edge_id: string;
    readonly from_id: string;
    readonly to_id: string;
    readonly gate_status: string;
  }[];
  readonly broken_locators: readonly {
    readonly node_id?: string;
    readonly edge_id?: string;
    readonly doc_id?: string;
    readonly kind: string;
    readonly path?: string;
    readonly health_status: string;
    readonly reason?: string;
  }[];
  readonly stale_statement_reviews: readonly {
    readonly id: string;
    readonly reviewed_statement_sha256?: string;
    readonly statement_sha256?: string;
    readonly computed_statement_sha256?: string;
  }[];
  readonly counts: Readonly<Record<string, number>>;
  readonly gaps: readonly GapItemV2[];
}

export interface LeaseClaimResultV2 {
  readonly acquired: boolean;
  readonly claim_id: string;
  readonly target_id: string;
  readonly snapshot_seq: number;
  readonly snapshot_revision: string;
  readonly holder_id: string;
  readonly agent_id: string;
  readonly lease_token: string;
  readonly lease_id: string;
  readonly queue_kind: string;
  readonly queue: string;
  readonly expires_at_utc: string;
}

export interface ProposalRecordV2 {
  readonly proposal_id: string;
  readonly snapshot_revision: string;
  readonly target_kind: "node" | "edge" | string;
  readonly actor_ref: string;
  readonly gate_status: string;
  readonly bucket?: string;
  readonly edge_id?: string;
  readonly payload: Readonly<Record<string, unknown>>;
  readonly gate_receipt_sha256: string | null;
  readonly gate_receipt: GateReceipt | null;
  readonly authority_effect: string;
}

export interface PaperCompileResultV2 {
  readonly paper_id: string;
  readonly sections: readonly { readonly title: string; readonly markdown?: string; readonly content?: string }[];
  readonly claim_cards: readonly {
    readonly claim_id: string;
    readonly claim_strength: string;
    readonly has_owed_dependency: boolean;
    readonly holds_on: readonly string[];
    readonly countermodel: string;
  }[];
  readonly claim_ledger?: unknown;
  readonly references_md?: string;
  readonly bibtex?: string;
  readonly monograph_md?: string;
  readonly lean_census?: { readonly sorry_count: number; readonly theorems_checked: number };
  readonly gate_52_receipt?: GateReceipt | null;
}

export interface IngestSourceResultV2 {
  readonly proposal_id: string;
  readonly source_sha256: string;
  readonly authority_effect: string;
  readonly triage_status: string;
  readonly deduplicated?: boolean;
  readonly triage_reused?: boolean;
  readonly embedding_text_sha256?: string;
  readonly new_nodes: readonly DagNodeV2[];
  readonly new_edges: readonly EdgeTransitionV2[];
}
