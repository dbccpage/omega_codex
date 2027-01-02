import { afterEach, describe, expect, it, vi } from "vitest";
import { HttpSseChatAdapter } from "../chat/httpSseChatAdapter";
import { HttpDagV2Adapter } from "../dagV2/httpDagV2Adapter";

describe("HttpDagV2Adapter", () => {
  afterEach(() => {
    vi.restoreAllMocks();
  });

  it("maps 404, 409, and 422 responses to typed AppError codes", async () => {
    const adapter = new HttpDagV2Adapter("http://127.0.0.1:8787");

    vi.spyOn(globalThis, "fetch").mockResolvedValueOnce(
      new Response(JSON.stringify({ error: "NOT_FOUND", message: "Unknown node" }), { status: 404 })
    );
    const r404 = await adapter.getNode("NONEXISTENT-99999");
    expect(r404.ok).toBe(false);
    if (!r404.ok) expect(r404.error.code).toBe("NOT_FOUND");

    vi.spyOn(globalThis, "fetch").mockResolvedValueOnce(
      new Response(JSON.stringify({ error: "LEASE_CONFLICT", message: "Held by another worker" }), {
        status: 409,
      })
    );
    const r409 = await adapter.claimLease({ target_id: "IMG-01", agent_id: "a1" });
    expect(r409.ok).toBe(false);
    if (!r409.ok) expect(r409.error.code).toBe("CONFLICT");

    vi.spyOn(globalThis, "fetch").mockResolvedValueOnce(
      new Response(
        JSON.stringify({
          error: "GATE_BLOCKED",
          message: "Missing edge_terms_docs",
          details: {
            gate_receipt: {
              status: "BLOCKED",
              receipt_sha256: "cafebabe0001",
              checks: [{ name: "EDGE_DOCS_COMPLETE", status: "FAIL", detail: "Pending doc" }],
            },
          },
        }),
        { status: 422 }
      )
    );
    const r422 = await adapter.verifyProposal("prop-1");
    expect(r422.ok).toBe(false);
    if (!r422.ok) {
      expect(r422.error.code).toBe("GATE_BLOCKED");
      expect(r422.error.details?.gate_receipt).toBeDefined();
    }
  });

  it("normalizes EdgeDetailV2 nested gate_status and synthesizes empty-doc gap diagnostics", async () => {
    const adapter = new HttpDagV2Adapter();
    vi.spyOn(globalThis, "fetch").mockResolvedValueOnce(
      new Response(
        JSON.stringify({
          snapshot_seq: 1,
          edge: {
            edge_id: "EDGE::DER-102::derives::IMG-01",
            from_id: "DER-102",
            to_id: "IMG-01",
            kind: "derives",
            is_deductive: true,
            terms_applied: [],
            edge_terms_docs: [],
            gate_status: "BLOCKED",
            note: "candidate",
          },
          edge_terms_docs: [],
          from_node: null,
          to_node: null,
          gate_receipt: null,
        }),
        { status: 200 }
      )
    );

    const res = await adapter.getEdge("EDGE::DER-102::derives::IMG-01");
    expect(res.ok).toBe(true);
    if (res.ok) {
      expect(res.value.gate_status).toBe("BLOCKED");
      expect(res.value.gap_diagnostics[0]?.gap_kind).toBe("EMPTY_EDGE_TERMS_DOCS");
    }
  });

  it("maps AbortError cleanly to ABORTED without throwing", async () => {
    const adapter = new HttpDagV2Adapter();
    vi.spyOn(globalThis, "fetch").mockRejectedValueOnce(new DOMException("Aborted", "AbortError"));
    const res = await adapter.getNode("OWE-01");
    expect(res.ok).toBe(false);
    if (!res.ok) expect(res.error.code).toBe("ABORTED");
  });

  it("handles unmounted M3 studio routes (404) with clear actionable message", async () => {
    const adapter = new HttpDagV2Adapter();
    vi.spyOn(globalThis, "fetch").mockResolvedValueOnce(new Response("Not Found", { status: 404 }));
    const res = await adapter.compilePaper({ dag_ids: ["DER-52"] });
    expect(res.ok).toBe(false);
    if (!res.ok) {
      expect(res.error.code).toBe("NOT_FOUND");
      expect(res.error.message).toContain("/api/v2/papers/compile");
    }
  });
});

describe("HttpSseChatAdapter v2/v1 fallback", () => {
  afterEach(() => {
    vi.restoreAllMocks();
  });

  it("targets /api/v2/chat first and falls back to /api/chat on 404", async () => {
    const fetchSpy = vi
      .spyOn(globalThis, "fetch")
      .mockResolvedValueOnce(new Response("Not Found", { status: 404 }))
      .mockResolvedValueOnce(
        new Response('data: {"type":"DONE"}\n\n', {
          status: 200,
          headers: { "Content-Type": "text/event-stream" },
        })
      );

    const chat = new HttpSseChatAdapter();
    const chunks: string[] = [];
    const res = await chat.streamQuery({
      query: "Summarize DER-52",
      history: [],
      provider: "local_index",
      activeClaimId: "DER-52",
      onChunk: (c) => chunks.push(c.type),
    });

    expect(res.ok).toBe(true);
    expect(fetchSpy).toHaveBeenCalledTimes(2);
    expect(String(fetchSpy.mock.calls[0]?.[0])).toBe("/api/v2/chat");
    expect(String(fetchSpy.mock.calls[1]?.[0])).toBe("/api/chat");
    expect(chunks).toEqual(["DONE"]);
  });
});
