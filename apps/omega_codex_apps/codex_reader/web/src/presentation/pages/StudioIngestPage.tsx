import { useState } from "react";
import { useLocation } from "react-router-dom";
import { FilePlus2, Lock, Upload } from "lucide-react";
import type { IngestSourceResultV2 } from "../../domain/v2Models";
import { isReadOnlyQueryParam, sha256HexPure } from "../../domain/v2Policies";
import { useReader } from "../context/ReaderContext";

async function sha256Hex(text: string): Promise<string> {
  if (typeof crypto !== "undefined" && crypto.subtle) {
    const bytes = new TextEncoder().encode(text);
    const digest = await crypto.subtle.digest("SHA-256", bytes);
    return Array.from(new Uint8Array(digest))
      .map((b) => b.toString(16).padStart(2, "0"))
      .join("");
  }
  return sha256HexPure(text);
}

export function StudioIngestPage() {
  const { useCases } = useReader();
  const location = useLocation();
  const isReadOnly = isReadOnlyQueryParam(location.search);
  const [scheme, setScheme] = useState("arxiv");
  const [identifier, setIdentifier] = useState("2501.00001");
  const [uri, setUri] = useState("https://arxiv.org/abs/2501.00001");
  const [mediaType, setMediaType] = useState("text/markdown");
  const [attachTo, setAttachTo] = useState("DER-52");
  const [content, setContent] = useState("# Candidate External Derivation\nCandidate lemma staged as OWED.");
  const [loading, setLoading] = useState(false);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);
  const [result, setResult] = useState<IngestSourceResultV2 | null>(null);

  async function handleIngest(e: React.FormEvent) {
    e.preventDefault();
    if (isReadOnly) return;
    setLoading(true);
    setErrorMsg(null);
    const digest = await sha256Hex(content);
    const res = await useCases.dagV2.ingestSource({
      scheme,
      identifier: identifier.trim(),
      uri: uri.trim(),
      media_type: mediaType,
      content,
      content_sha256: digest,
      attach_to: attachTo.trim(),
    });
    setLoading(false);
    if (!res.ok) {
      setErrorMsg(res.error.message);
      return;
    }
    setResult(res.value);
  }

  return (
    <div className="space-y-6">
      <div>
        <div className="flex flex-wrap items-center gap-2">
          <h1 className="font-display text-3xl font-semibold">External Source Ingestion Studio</h1>
          {isReadOnly && (
            <span
              data-testid="readonly-badge"
              className="inline-flex items-center gap-1 rounded-md px-2.5 py-0.5 font-mono-code text-xs font-semibold"
              style={{ backgroundColor: "var(--status-owed-bg)", color: "var(--status-owed)" }}
            >
              <Lock className="h-3.5 w-3.5" />
              Read-Only Mode
            </span>
          )}
        </div>
        <p className="mt-1 text-sm" style={{ color: "var(--muted)" }}>
          Ingest Zenodo DOIs, arXiv papers, Markdown, Lean 4, or Rust modules into CAS storage and decompose candidate nodes/edges strictly as{" "}
          <code className="font-mono-code">QUARANTINED_UNVERIFIED</code> / <code className="font-mono-code">OWED</code>.
        </p>
      </div>

      <form onSubmit={handleIngest} className="codex-card space-y-4 p-5 text-xs">
        <div className="grid grid-cols-1 gap-3 sm:grid-cols-3">
          <div>
            <label htmlFor="ingest-scheme" className="mb-1 block font-semibold">
              Source Scheme
            </label>
            <select
              id="ingest-scheme"
              value={scheme}
              onChange={(e) => setScheme(e.target.value)}
              className="codex-input w-full"
            >
              <option value="arxiv">arXiv</option>
              <option value="zenodo">Zenodo DOI</option>
              <option value="doi">DOI</option>
              <option value="url">External URL / Local Module</option>
            </select>
          </div>
          <div>
            <label htmlFor="ingest-id" className="mb-1 block font-semibold">
              Identifier
            </label>
            <input
              id="ingest-id"
              type="text"
              required
              value={identifier}
              onChange={(e) => setIdentifier(e.target.value)}
              className="codex-input w-full font-mono-code"
            />
          </div>
          <div>
            <label htmlFor="ingest-attach" className="mb-1 block font-semibold">
              Attach to DAG ID
            </label>
            <input
              id="ingest-attach"
              type="text"
              required
              value={attachTo}
              onChange={(e) => setAttachTo(e.target.value)}
              className="codex-input w-full font-mono-code"
            />
          </div>
        </div>

        <div className="grid grid-cols-1 gap-3 sm:grid-cols-2">
          <div>
            <label htmlFor="ingest-uri" className="mb-1 block font-semibold">
              Canonical URI
            </label>
            <input
              id="ingest-uri"
              type="text"
              required
              value={uri}
              onChange={(e) => setUri(e.target.value)}
              className="codex-input w-full font-mono-code"
            />
          </div>
          <div>
            <label htmlFor="ingest-media" className="mb-1 block font-semibold">
              Media Type
            </label>
            <select
              id="ingest-media"
              value={mediaType}
              onChange={(e) => setMediaType(e.target.value)}
              className="codex-input w-full"
            >
              <option value="text/markdown">text/markdown</option>
              <option value="application/x-tex">application/x-tex</option>
              <option value="text/x-lean">text/x-lean</option>
              <option value="text/rust">text/rust</option>
            </select>
          </div>
        </div>

        <div>
          <label htmlFor="ingest-content" className="mb-1 block font-semibold">
            Source Content / Abstract / Module Excerpt
          </label>
          <textarea
            id="ingest-content"
            rows={5}
            required
            value={content}
            onChange={(e) => setContent(e.target.value)}
            className="codex-input w-full font-mono-code"
          />
        </div>

        <button
          type="submit"
          disabled={loading || isReadOnly}
          className="codex-btn-primary inline-flex items-center gap-1.5 text-xs"
        >
          <Upload className="h-3.5 w-3.5" />
          {loading ? "Ingesting Source..." : "Ingest & Stage Quarantined Proposal"}
        </button>
      </form>

      {errorMsg && (
        <div
          className="rounded-lg border p-4 text-xs"
          style={{
            borderColor: "var(--status-owed)",
            backgroundColor: "var(--status-owed-bg)",
            color: "var(--status-owed)",
          }}
        >
          {errorMsg}
        </div>
      )}

      {result && (
        <div className="codex-card space-y-3 p-5 text-xs">
          <div className="flex flex-wrap items-center justify-between gap-2 font-mono-code font-semibold">
            <span className="flex items-center gap-1.5">
              <FilePlus2 className="h-4 w-4" style={{ color: "var(--accent)" }} />
              Proposal {result.proposal_id}
            </span>
            <span
              className="rounded px-2 py-0.5"
              style={{ backgroundColor: "var(--status-owed-bg)", color: "var(--status-owed)" }}
            >
              {result.triage_status} · AuthorityEffect: {result.authority_effect}
            </span>
          </div>
          <div className="font-mono-code text-[11px]" style={{ color: "var(--muted)" }}>
            source_sha256: {result.source_sha256}
          </div>
          <div>
            Candidate Nodes: {result.new_nodes.map((n) => `${n.id} (${n.bucket})`).join(", ") || "none"}
          </div>
          <div>
            Candidate Edges: {result.new_edges.map((e) => e.edge_id).join(", ") || "none"}
          </div>
        </div>
      )}
    </div>
  );
}
