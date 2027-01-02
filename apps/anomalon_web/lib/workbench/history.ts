import type { HistoryEntry } from "./types";

// Run history lives in sessionStorage: it is kept in this browser tab only, it
// survives a reload, and it is not a server record. Every access is guarded: the
// accessor can throw (private windows, blocked storage) or be full.

export const HISTORY_KEY = "anomalon.workbench.history.v1";
export const DRAFT_KEY = "anomalon.workbench.draft.v1";
export const MAX_ENTRIES = 20;
export const MAX_STORED_CHARS = 1_800_000;

export type StorageLike = Pick<Storage, "getItem" | "setItem" | "removeItem">;

function store(s?: StorageLike | null): StorageLike | null {
  if (s) return s;
  try {
    return typeof window !== "undefined" ? window.sessionStorage : null;
  } catch {
    return null;
  }
}

function isEntry(x: unknown): x is HistoryEntry {
  if (!x || typeof x !== "object") return false;
  const e = x as Record<string, unknown>;
  const run = e.run as Record<string, unknown> | undefined;
  return typeof e.run_id === "string" && typeof e.seed_text === "string" && !!run && typeof run === "object" && run.run_id === e.run_id;
}

export function readHistory(s?: StorageLike | null): HistoryEntry[] {
  const st = store(s);
  if (!st) return [];
  try {
    const raw = st.getItem(HISTORY_KEY);
    if (!raw) return [];
    const parsed: unknown = JSON.parse(raw);
    if (!Array.isArray(parsed)) return [];
    return parsed.filter(isEntry).slice(-MAX_ENTRIES);
  } catch {
    return [];
  }
}

// Writes the newest entries that fit; returns what was kept.
export function writeHistory(entries: HistoryEntry[], s?: StorageLike | null): HistoryEntry[] {
  const st = store(s);
  let keep = entries.slice(-MAX_ENTRIES);
  if (!st) return keep;
  while (keep.length > 0) {
    const raw = JSON.stringify(keep);
    if (raw.length <= MAX_STORED_CHARS) {
      try {
        st.setItem(HISTORY_KEY, raw);
        return keep;
      } catch {
        // quota or blocked: drop the oldest and try again
      }
    }
    keep = keep.slice(1);
  }
  try {
    st.removeItem(HISTORY_KEY);
  } catch {
    // nothing more to do
  }
  return keep;
}

export function upsertEntry(entries: HistoryEntry[], entry: HistoryEntry): HistoryEntry[] {
  const i = entries.findIndex((e) => e.run_id === entry.run_id);
  if (i < 0) return [...entries, entry];
  const next = entries.slice();
  next[i] = entry;
  return next;
}

export function clearHistory(s?: StorageLike | null): void {
  const st = store(s);
  try {
    st?.removeItem(HISTORY_KEY);
  } catch {
    // ignore
  }
}

export type Draft = { seed: string; family: string; mode: string; active: string | null };

export function readDraft(s?: StorageLike | null): Draft | null {
  const st = store(s);
  if (!st) return null;
  try {
    const raw = st.getItem(DRAFT_KEY);
    if (!raw) return null;
    const d = JSON.parse(raw) as Partial<Draft>;
    if (typeof d.seed !== "string") return null;
    return { seed: d.seed, family: typeof d.family === "string" ? d.family : "auto", mode: typeof d.mode === "string" ? d.mode : "offline", active: typeof d.active === "string" ? d.active : null };
  } catch {
    return null;
  }
}

export function writeDraft(d: Draft, s?: StorageLike | null): void {
  const st = store(s);
  try {
    st?.setItem(DRAFT_KEY, JSON.stringify(d));
  } catch {
    // ignore
  }
}

// Children of a run, for the parent/child trail.
export function childrenOf(entries: HistoryEntry[], runId: string): HistoryEntry[] {
  return entries.filter((e) => e.parent_run === runId);
}
