"use client";

import { useEffect, useState } from "react";

type Status = { present: boolean; last4?: string; saved_at?: string; status?: string; refusal?: { code: string; message: string } };

export default function KeySettings() {
  const [status, setStatus] = useState<Status | null>(null);
  const [key, setKey] = useState("");
  const [busy, setBusy] = useState(false);
  const [error, setError] = useState<string | null>(null);

  async function call(method: "GET" | "POST" | "DELETE", body?: unknown) {
    setBusy(true);
    setError(null);
    try {
      const res = await fetch("/api/key", {
        method,
        headers: body ? { "Content-Type": "application/json" } : undefined,
        body: body ? JSON.stringify(body) : undefined,
      });
      const data = (await res.json()) as Status;
      if (data.status === "REFUSED") setError(`${data.refusal?.message} (${data.refusal?.code})`);
      else setStatus(data);
    } catch {
      setError("Could not reach the server.");
    } finally {
      setBusy(false);
    }
  }

  useEffect(() => {
    let live = true;
    fetch("/api/key")
      .then((res) => res.json() as Promise<Status>)
      .then((data) => {
        if (!live) return;
        if (data.status === "REFUSED") setError(`${data.refusal?.message} (${data.refusal?.code})`);
        else setStatus(data);
      })
      .catch(() => live && setError("Could not reach the server."));
    return () => {
      live = false;
    };
  }, []);

  return (
    <div className="space-y-6">
      <section className="rounded-lg border border-line bg-white p-5 text-sm">
        <h2 className="text-lg font-semibold">OpenRouter key</h2>
        <p className="mt-2 text-muted">
          The prompt analyzer and the paper review call models with your own OpenRouter key, so you control the spend.
          The beta uses free models only (ids ending in <code>:free</code>), so a free OpenRouter account is enough.
        </p>
        <p className="mt-3">
          {status === null ? "Checking…" : status.present ? (
            <>A key ending in <span className="font-mono">…{status.last4}</span> is saved{status.saved_at ? ` (${new Date(status.saved_at).toLocaleString()})` : ""}.</>
          ) : (
            "No key saved. Runs use the engine’s shared key when configured; otherwise they run host checks only."
          )}
        </p>
        <div className="mt-4 flex flex-wrap gap-3">
          <input
            type="password"
            autoComplete="off"
            spellCheck={false}
            value={key}
            onChange={(e) => setKey(e.target.value)}
            placeholder="sk-or-v1-…"
            aria-label="OpenRouter key"
            className="min-w-64 flex-1 rounded-md border border-line p-2 font-mono focus:outline-none focus:ring-2 focus:ring-accent"
          />
          <button
            type="button"
            disabled={busy || key.trim() === ""}
            onClick={async () => {
              await call("POST", { key });
              setKey("");
            }}
            className="rounded-md bg-accent px-5 py-2 font-medium text-white disabled:cursor-not-allowed disabled:opacity-50"
          >
            {busy ? "Working…" : status?.present ? "Replace key" : "Save key"}
          </button>
          {status?.present && (
            <button type="button" disabled={busy} onClick={() => call("DELETE")} className="rounded-md border border-line px-4 py-2">
              Remove
            </button>
          )}
        </div>
        {error && <p className="mt-3 rounded-md border border-red-200 bg-red-50 p-3 text-red-900">{error}</p>}
      </section>
      <section className="rounded-lg border border-line bg-white p-5 text-sm text-muted">
        <h2 className="text-lg font-semibold text-foreground">How the key is kept</h2>
        <ul className="mt-2 list-disc space-y-1 pl-5">
          <li>OpenRouter checks the key before it is saved.</li>
          <li>It is encrypted (AES-256-GCM) on our server and stored in your account&apos;s private metadata, bound to your account.</li>
          <li>It is decrypted only to make the model calls you start, and is never sent back to your browser or written to logs.</li>
          <li>Remove it here at any time. You can also revoke it on OpenRouter.</li>
          <li>Ollama runs on your own machine, which our server cannot reach; it will come with the command-line version.</li>
        </ul>
      </section>
    </div>
  );
}
