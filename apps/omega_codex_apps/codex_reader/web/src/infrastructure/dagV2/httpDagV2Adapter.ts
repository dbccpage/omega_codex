import type { DagV2Port } from "../../domain/ports";
import { err, ok, type AppError, type Result } from "../../domain/result";
import type {
  ContextPacketV2,
  EdgeDetailV2,
  EdgeGateStatusV2,
  EdgeTransitionV2,
  GapsReportV2,
  GraphOverviewV2,
  HybridSearchResultV2,
  IngestSourceResultV2,
  LeaseClaimResultV2,
  NodeDetailV2,
  PaperCompileResultV2,
  PrerequisiteChainV2,
  ProposalRecordV2,
} from "../../domain/v2Models";

function mapHttpError(status: number, bodyText: string, parsed: Record<string, unknown> | null): AppError {
  const apiCode = typeof parsed?.error === "string" ? parsed.error : "";
  const message =
    typeof parsed?.message === "string" && parsed.message.trim()
      ? parsed.message
      : bodyText.trim() || `Request failed with HTTP ${status}`;
  const details =
    parsed?.details && typeof parsed.details === "object"
      ? (parsed.details as Record<string, unknown>)
      : undefined;

  if (status === 404 || apiCode === "NOT_FOUND") {
    return { code: "NOT_FOUND", message, details };
  }
  if (status === 409 || apiCode === "OPTIMISTIC_CONCURRENCY_MISMATCH" || apiCode === "LEASE_CONFLICT") {
    return { code: "CONFLICT", message, details };
  }
  if (status === 422 || apiCode === "GATE_BLOCKED") {
    return { code: "GATE_BLOCKED", message, details };
  }
  if (status === 429 || apiCode === "RATE_LIMITED") {
    return { code: "RATE_LIMITED", message, details };
  }
  if (status === 400 || apiCode === "VALIDATION_ERROR" || apiCode === "INVALID_JSON") {
    return { code: "INVALID_INPUT", message, details };
  }
  return { code: "BACKEND_ERROR", message, details };
}

function normalizeEdgeDetail(raw: Record<string, unknown>): EdgeDetailV2 {
  const edge = (raw.edge ?? raw) as EdgeTransitionV2;
  const edgeTermsDocs = Array.isArray(raw.edge_terms_docs)
    ? (raw.edge_terms_docs as EdgeDetailV2["edge_terms_docs"])
    : edge.edge_terms_docs ?? [];
  const gateStatus = (
    typeof raw.gate_status === "string"
      ? raw.gate_status
      : edge.gate_status ?? "BLOCKED"
  ) as EdgeGateStatusV2;
  const rawGapDiag = Array.isArray(raw.gap_diagnostics)
    ? (raw.gap_diagnostics as EdgeDetailV2["gap_diagnostics"])
    : Array.isArray(raw.gaps)
      ? (raw.gaps as EdgeDetailV2["gap_diagnostics"])
      : [];
  const gapDiagnostics =
    rawGapDiag.length > 0
      ? rawGapDiag
      : edge.is_deductive && edgeTermsDocs.length === 0
        ? [
            {
              gap_kind: "EMPTY_EDGE_TERMS_DOCS",
              target_id: edge.edge_id,
              detail: "Deductive edge has zero edge_terms_docs entries.",
            },
          ]
        : edgeTermsDocs.some((d) => d.approval_status !== "APPROVED")
          ? [
              {
                gap_kind: "UNAPPROVED_EDGE_DOC",
                target_id: edge.edge_id,
                detail: "One or more edge_terms_docs entries are not APPROVED.",
              },
            ]
          : [];

  return {
    snapshot_seq: Number(raw.snapshot_seq ?? 0),
    edge,
    edge_terms_docs: edgeTermsDocs,
    from_node: (raw.from_node as EdgeDetailV2["from_node"]) ?? null,
    to_node: (raw.to_node as EdgeDetailV2["to_node"]) ?? null,
    gate_receipt: (raw.gate_receipt as EdgeDetailV2["gate_receipt"]) ?? null,
    gate_status: gateStatus,
    gap_diagnostics: gapDiagnostics,
  };
}

export class HttpDagV2Adapter implements DagV2Port {
  private readonly baseUrl: string;

  constructor(baseUrl = "") {
    this.baseUrl = baseUrl.replace(/\/$/, "");
  }

  private async requestJson<T>(
    path: string,
    init?: RequestInit & { readonly signal?: AbortSignal }
  ): Promise<Result<T, AppError>> {
    try {
      const res = await fetch(`${this.baseUrl}${path}`, {
        ...init,
        headers: {
          "Content-Type": "application/json",
          ...(init?.headers ?? {}),
        },
      });
      const text = await res.text();
      let parsed: Record<string, unknown> | null = null;
      if (text.trim()) {
        try {
          parsed = JSON.parse(text) as Record<string, unknown>;
        } catch {
          parsed = null;
        }
      }
      if (!res.ok) {
        return err(mapHttpError(res.status, text, parsed));
      }
      return ok((parsed ?? {}) as T);
    } catch (e) {
      if (e instanceof DOMException && e.name === "AbortError") {
        return err({ code: "ABORTED", message: "Request aborted" });
      }
      if (e instanceof Error && e.name === "AbortError") {
        return err({ code: "ABORTED", message: "Request aborted" });
      }
      return err({
        code: "NETWORK_ERROR",
        message: e instanceof Error ? e.message : "Network request failed",
      });
    }
  }

  getOverview(
    params?: { readonly limit?: number; readonly subject?: string; readonly bucket?: string },
    signal?: AbortSignal
  ): Promise<Result<GraphOverviewV2, AppError>> {
    const qs = new URLSearchParams();
    qs.set("limit", String(params?.limit ?? 1000));
    if (params?.subject && params.subject !== "ALL") qs.set("subject", params.subject);
    if (params?.bucket && params.bucket !== "ALL") qs.set("bucket", params.bucket);
    return this.requestJson<GraphOverviewV2>(`/api/v2/graph/overview?${qs.toString()}`, {
      method: "GET",
      signal,
    });
  }

  getNode(nodeId: string, signal?: AbortSignal): Promise<Result<NodeDetailV2, AppError>> {
    return this.requestJson<NodeDetailV2>(`/api/v2/nodes/${encodeURIComponent(nodeId)}`, {
      method: "GET",
      signal,
    });
  }

  async getEdge(edgeId: string, signal?: AbortSignal): Promise<Result<EdgeDetailV2, AppError>> {
    const res = await this.requestJson<Record<string, unknown>>(
      `/api/v2/edges/${encodeURIComponent(edgeId)}`,
      { method: "GET", signal }
    );
    if (!res.ok) return res;
    return ok(normalizeEdgeDetail(res.value));
  }

  getPrerequisiteChain(
    nodeId: string,
    includeNonDeductive = false,
    signal?: AbortSignal
  ): Promise<Result<PrerequisiteChainV2, AppError>> {
    const qs = includeNonDeductive ? "?include_non_deductive=true" : "";
    return this.requestJson<PrerequisiteChainV2>(
      `/api/v2/nodes/${encodeURIComponent(nodeId)}/chain${qs}`,
      { method: "GET", signal }
    );
  }

  searchHybrid(
    req: {
      readonly query: string;
      readonly snapshot_revision?: number | null;
      readonly subject_filter?: string | null;
      readonly bucket_filter?: string | null;
      readonly limit?: number;
    },
    signal?: AbortSignal
  ): Promise<Result<HybridSearchResultV2, AppError>> {
    return this.requestJson<HybridSearchResultV2>("/api/v2/search/hybrid", {
      method: "POST",
      body: JSON.stringify(req),
      signal,
    });
  }

  buildPacket(
    req: {
      readonly question: string;
      readonly token_budget?: number;
      readonly snapshot_revision?: number | null;
      readonly subject_filter?: string | null;
    },
    signal?: AbortSignal
  ): Promise<Result<ContextPacketV2, AppError>> {
    return this.requestJson<ContextPacketV2>("/api/v2/packets/build", {
      method: "POST",
      body: JSON.stringify(req),
      signal,
    });
  }

  getGaps(
    params?: { readonly limit?: number; readonly kind?: string; readonly subject?: string },
    signal?: AbortSignal
  ): Promise<Result<GapsReportV2, AppError>> {
    const qs = new URLSearchParams();
    qs.set("limit", String(params?.limit ?? 200));
    if (params?.kind && params.kind !== "all") qs.set("kind", params.kind);
    if (params?.subject && params.subject !== "ALL") qs.set("subject", params.subject);
    return this.requestJson<GapsReportV2>(`/api/v2/gaps?${qs.toString()}`, {
      method: "GET",
      signal,
    });
  }

  claimLease(req: {
    readonly target_id: string;
    readonly queue?: string;
    readonly agent_id: string;
    readonly snapshot_revision?: number | string;
    readonly ttl_seconds?: number;
  }): Promise<Result<LeaseClaimResultV2, AppError>> {
    return this.requestJson<LeaseClaimResultV2>("/api/v2/leases/claim", {
      method: "POST",
      body: JSON.stringify(req),
    });
  }

  proposeNode(req: Record<string, unknown>): Promise<Result<ProposalRecordV2, AppError>> {
    return this.requestJson<ProposalRecordV2>("/api/v2/proposals/node", {
      method: "POST",
      body: JSON.stringify(req),
    });
  }

  proposeEdge(req: Record<string, unknown>): Promise<Result<ProposalRecordV2, AppError>> {
    return this.requestJson<ProposalRecordV2>("/api/v2/proposals/edge", {
      method: "POST",
      body: JSON.stringify(req),
    });
  }

  verifyProposal(proposalId: string): Promise<Result<ProposalRecordV2, AppError>> {
    return this.requestJson<ProposalRecordV2>(
      `/api/v2/proposals/${encodeURIComponent(proposalId)}/verify`,
      {
        method: "POST",
        body: JSON.stringify({}),
      }
    );
  }

  async compilePaper(req: {
    readonly dag_ids: readonly string[];
    readonly allow_conditional?: boolean;
    readonly out_dir?: string;
  }): Promise<Result<PaperCompileResultV2, AppError>> {
    const res = await this.requestJson<PaperCompileResultV2>("/api/v2/papers/compile", {
      method: "POST",
      body: JSON.stringify(req),
    });
    if (!res.ok && res.error.code === "NOT_FOUND") {
      return err({
        code: "NOT_FOUND",
        message:
          "Paper compiler route (/api/v2/papers/compile) is not mounted on the running backend server yet.",
        details: res.error.details,
      });
    }
    return res;
  }

  async ingestSource(req: {
    readonly scheme: string;
    readonly identifier: string;
    readonly uri: string;
    readonly media_type: string;
    readonly filename?: string;
    readonly content: string;
    readonly content_sha256: string;
    readonly attach_to: string;
  }): Promise<Result<IngestSourceResultV2, AppError>> {
    const res = await this.requestJson<IngestSourceResultV2>("/api/v2/ingest/source", {
      method: "POST",
      body: JSON.stringify(req),
    });
    if (!res.ok && res.error.code === "NOT_FOUND") {
      return err({
        code: "NOT_FOUND",
        message:
          "External ingestion route (/api/v2/ingest/source) is not mounted on the running backend server yet.",
        details: res.error.details,
      });
    }
    return res;
  }
}
