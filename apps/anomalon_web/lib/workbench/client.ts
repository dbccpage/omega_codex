import type { Refusal, Stage } from "./types";

// Browser-side reading of what /api/workbench/<step> returned.

export type Kind = "ok" | "refused" | "unauthorized" | "gone" | "unreachable" | "in_flight" | "network";

export type Classified = {
  kind: Kind;
  // Whether the answer says what happened to the request. A network failure or
  // an unreachable engine does not: the request may or may not have been handled.
  definitive: boolean;
  refusal: Refusal | null;
};

export function classify(httpStatus: number, json: unknown, networkError = false): Classified {
  if (networkError || httpStatus === 0) return { kind: "network", definitive: false, refusal: null };
  const body = json && typeof json === "object" ? (json as Record<string, unknown>) : null;
  const refusal = body?.refusal && typeof body.refusal === "object" ? (body.refusal as Refusal) : null;
  const code = refusal?.code ?? "";
  if (httpStatus === 401 || code === "UNAUTHORIZED") return { kind: "unauthorized", definitive: true, refusal };
  if (code === "ENGINE_UNREACHABLE") return { kind: "unreachable", definitive: false, refusal };
  if (code === "IN_FLIGHT" || code === "CALL_IN_FLIGHT") return { kind: "in_flight", definitive: false, refusal };
  if (code === "RUN_NOT_FOUND") return { kind: "gone", definitive: true, refusal };
  if (body && body.status === "REFUSED") return { kind: "refused", definitive: true, refusal };
  if (!body || typeof body.status !== "string") return { kind: "refused", definitive: httpStatus < 500, refusal: refusal ?? { code: "BAD_RESPONSE", message: "The server answered in a form the page does not understand." } };
  if (httpStatus >= 400) return { kind: "refused", definitive: true, refusal };
  return { kind: "ok", definitive: true, refusal: null };
}

const MESSAGES: Record<string, string> = {
  UNAUTHORIZED: "Your session has ended. Sign in again; the draft and runs kept in this tab stay here.",
  RUN_NOT_FOUND: "The engine no longer holds this run. Runs are kept in its memory for about two hours and are lost on restart. Prepare it again from your text.",
  RUN_CANCELLED: "This run was cancelled, so nothing further will be sent for it.",
  WORKBENCH_KEY_REQUIRED: "Live execution needs your own OpenRouter key. Save one under Your API key, then try again.",
  RUN_ALREADY_CALLED: "This run has already used its one model call. Prepare a new run to call again.",
  MODE_NOT_LIVE: "This run was prepared without live execution, so no model can be called for it. It can still be checked and downloaded.",
  USER_REQUIRED: "The engine could not tell who you are. Reload the page and sign in again.",
  USER_INVALID: "The engine could not accept the identity of this session. Reload the page and sign in again.",
  IN_FLIGHT: "That call is already in progress. Wait for it to finish; pressing again does not send a second one.",
  CALL_IN_FLIGHT: "Another call of yours is still running. Wait for it to finish; one call at a time is allowed.",
  IDEMPOTENCY_KEY_REUSED: "That request key was already used for a different run, so nothing was sent.",
  USER_DAILY_CAP: "You have used today's call allowance on this site. It resets at 00:00 UTC. Offline preparation still works.",
  SPONSOR_USER_CAP: "Your share of the site's sponsored calls for today is used up. Save your own OpenRouter key to run live, or use offline preparation.",
  SPONSOR_GLOBAL_CAP: "The site's sponsored calls for today are used up. Save your own OpenRouter key to run live, or use offline preparation.",
  SPONSOR_FREE_ONLY: "Sponsored calls can only use free OpenRouter models, so this call was not sent. Use your own OpenRouter key for another model.",
  WORK_MODE_OFF: "The Anthropic work lane is switched off on this site, so no call was sent.",
  WORK_USER_NOT_ALLOWED: "The Anthropic work lane is not open to this account, so no call was sent.",
  WORK_KEY_MISSING: "The Anthropic work lane is on but the site has no Anthropic key set, so no call was sent.",
  WORK_MODEL_UNPRICED: "The work lane's model has no current price on file, so no call was sent.",
  WORK_DAILY_CAP: "Today's Anthropic work-lane budget would be exceeded by this call, so it was not sent. It resets at 00:00 UTC.",
  RUN_STORE_FULL: "The engine is holding as many runs as it allows for you or for everyone. Download what you need and try again later.",
  FIXTURE_UNKNOWN: "The engine has no recorded fixture with that name.",
  FIXTURE_NOT_APPLICABLE: "The recorded fixtures are procurement replies, and this run uses the generic family.",
  SEED_CONTAINS_SECRET: "The prompt looks like it contains a key or token. Remove it and try again; nothing was kept.",
  SEED_EMPTY: "Write or paste a prompt first.",
  PARENT_MISMATCH: "The run to copy from does not match this text, so nothing was changed.",
  OP_UNKNOWN: "The engine does not know that operation, so nothing was changed.",
  SEED_TOO_LARGE: "The prompt is over 16 KiB. Shorten it and try again.",
  SCHEMA_VERSION_MISMATCH: "This record comes from a different version of the workbench, so it is not read as current.",
  REVIEW_DISABLED: "Paper review is not enabled on this site.",
  ENGINE_UNREACHABLE: "The engine did not answer. A free host may be waking up; try again in a minute.",
  ENGINE_NOT_CONFIGURED: "The engine is not connected yet.",
  REQUEST_INVALID: "The request was not accepted as written.",
};

export function describeRefusal(r: Refusal | null | undefined): string {
  if (!r) return "The request was refused.";
  const known = MESSAGES[r.code];
  if (known) return known;
  return r.message ? r.message : `The request was refused (${r.code}).`;
}

// Merge stage lists from several responses; later statuses replace earlier ones.
export function mergeStages(...lists: (Stage[] | null | undefined)[]): Stage[] {
  const out: Stage[] = [];
  for (const list of lists) {
    for (const s of list ?? []) {
      if (!s || typeof s.id !== "string") continue;
      const i = out.findIndex((x) => x.id === s.id);
      if (i >= 0) out[i] = s;
      else out.push(s);
    }
  }
  return out;
}
