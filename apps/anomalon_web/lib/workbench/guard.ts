// One idempotency key per logical submit. A second click while the first is in
// flight gets the same key and is told it is a duplicate, so the caller sends
// nothing. After a definitive answer the key is forgotten. After an answer that
// does not say whether the request was handled (network failure, timeout), the
// key is kept, so a deliberate retry reuses it and the engine can return the
// first result instead of dispatching again.

export type Begin = { key: string; duplicate: boolean };

export function randomKey(): string {
  const c = globalThis.crypto;
  if (c && typeof c.randomUUID === "function") return `wb-${c.randomUUID()}`;
  const bytes = new Uint8Array(16);
  if (c && typeof c.getRandomValues === "function") c.getRandomValues(bytes);
  else for (let i = 0; i < bytes.length; i++) bytes[i] = Math.floor(Math.random() * 256);
  return `wb-${Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("")}`;
}

export function createSubmitGuard(makeKey: () => string = randomKey) {
  const state = new Map<string, { key: string; inflight: boolean }>();
  return {
    begin(scope: string): Begin {
      const s = state.get(scope);
      if (s?.inflight) return { key: s.key, duplicate: true };
      const key = s?.key ?? makeKey();
      state.set(scope, { key, inflight: true });
      return { key, duplicate: false };
    },
    // definitive: the engine answered (success or refusal) and said what happened.
    finish(scope: string, definitive: boolean): void {
      if (definitive) state.delete(scope);
      else {
        const s = state.get(scope);
        if (s) state.set(scope, { key: s.key, inflight: false });
      }
    },
    inflight(scope: string): boolean {
      return state.get(scope)?.inflight === true;
    },
  };
}
