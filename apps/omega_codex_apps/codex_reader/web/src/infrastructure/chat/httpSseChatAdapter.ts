import type { ChatCitation, ChatProviderInfo, ChatStreamChunk } from "../../domain/models";
import type { ChatPort } from "../../domain/ports";
import { err, ok, type AppError, type Result } from "../../domain/result";

export class HttpSseChatAdapter implements ChatPort {
  private readonly baseUrl: string;

  constructor(baseUrl = "") {
    this.baseUrl = baseUrl.replace(/\/$/, "");
  }

  async listProviders(): Promise<Result<readonly ChatProviderInfo[], AppError>> {
    try {
      const res = await fetch(`${this.baseUrl}/api/providers`);
      if (!res.ok) {
        return err({
          code: "BACKEND_ERROR",
          message: `Chat provider endpoint returned HTTP ${res.status}`,
        });
      }
      const data = (await res.json()) as {
        providers?: Array<{
          id: string;
          label: string;
          available: boolean;
          default_model: string;
          kind: "external_llm" | "deterministic_local";
        }>;
      };
      const providers: ChatProviderInfo[] = (data.providers ?? []).map((p) => ({
        id: p.id,
        label: p.label,
        available: Boolean(p.available),
        defaultModel: p.default_model,
        kind: p.kind,
      }));
      return ok(providers);
    } catch (e) {
      return err({
        code: "NETWORK_ERROR",
        message: e instanceof Error ? e.message : "Unable to reach chat API",
      });
    }
  }

  async streamQuery(params: {
    query: string;
    history: readonly { readonly role: "user" | "assistant"; readonly content: string }[];
    provider: string;
    activeClaimId?: string;
    endpoint?: "/api/v2/chat" | "/api/chat";
    onChunk: (chunk: ChatStreamChunk) => void;
    signal?: AbortSignal;
  }): Promise<Result<void, AppError>> {
    try {
      const targetEndpoint = params.endpoint ?? "/api/v2/chat";
      const payload = JSON.stringify({
        query: params.query,
        history: params.history,
        provider: params.provider,
        active_claim_id: params.activeClaimId ?? null,
      });
      let res = await fetch(`${this.baseUrl}${targetEndpoint}`, {
        method: "POST",
        headers: { "Content-Type": "application/json", Accept: "text/event-stream" },
        body: payload,
        signal: params.signal,
      });

      if (res.status === 404 && targetEndpoint === "/api/v2/chat") {
        res = await fetch(`${this.baseUrl}/api/chat`, {
          method: "POST",
          headers: { "Content-Type": "application/json", Accept: "text/event-stream" },
          body: payload,
          signal: params.signal,
        });
      }

      if (!res.ok || !res.body) {
        return err({
          code: "BACKEND_ERROR",
          message: `Chat stream failed with HTTP ${res.status}`,
        });
      }

      const reader = res.body.getReader();
      const decoder = new TextDecoder("utf-8");
      let buffer = "";

      while (true) {
        const { value, done } = await reader.read();
        if (done) break;
        buffer += decoder.decode(value, { stream: true });

        const frames = buffer.split("\n\n");
        buffer = frames.pop() ?? "";

        for (const frame of frames) {
          for (const line of frame.split("\n")) {
            const trimmed = line.trim();
            if (!trimmed.startsWith("data:")) continue;
            const rawJson = trimmed.slice(5).trim();
            if (!rawJson) continue;
            try {
              const parsed = JSON.parse(rawJson) as Record<string, unknown>;
              const chunk = this.mapEvent(parsed);
              if (chunk) params.onChunk(chunk);
            } catch {
              // Ignore malformed SSE frame
            }
          }
        }
      }
      return ok(undefined);
    } catch (e) {
      return err({
        code: "NETWORK_ERROR",
        message: e instanceof Error ? e.message : "Chat stream interrupted",
      });
    }
  }

  private mapEvent(raw: Record<string, unknown>): ChatStreamChunk | null {
    const kind = String(raw.type ?? "");
    switch (kind) {
      case "META":
        return {
          type: "META",
          snapshotRevision: String(raw.snapshot_revision ?? ""),
          provider: String(raw.provider ?? ""),
          providerLabel: String(raw.provider_label ?? ""),
          model: String(raw.model ?? ""),
          providerKind: String(raw.provider_kind ?? ""),
        };
      case "THOUGHT":
        return { type: "THOUGHT", text: String(raw.text ?? "") };
      case "CITATION": {
        const citation: ChatCitation = {
          id: String(raw.id ?? ""),
          title: String(raw.title ?? ""),
          bucket: String(raw.bucket ?? ""),
          statusDetail: String(raw.status_detail ?? ""),
          place: String(raw.place ?? ""),
        };
        return { type: "CITATION", citation };
      }
      case "FINAL_RESPONSE":
        return { type: "FINAL_RESPONSE", text: String(raw.text ?? "") };
      case "SUGGESTION":
        return { type: "SUGGESTION", text: String(raw.text ?? "") };
      case "ERROR":
        return { type: "ERROR", message: String(raw.message ?? "Unknown chat error") };
      case "DONE":
        return { type: "DONE" };
      default:
        return null;
    }
  }
}
