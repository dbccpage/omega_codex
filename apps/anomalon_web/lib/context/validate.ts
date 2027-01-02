// Request screen for the observation-cost proxy (EXP-01). Pure functions.
//
// The proxy computes nothing and does not re-encode the body: the engine's
// context seam admits the raw bytes (EC-09a) and builds the typed command
// (IC-1 to IC-9). This screen only refuses early what the seam would refuse
// anyway, and anything that tries to speak for the server: the top-level
// fields allowed are the seam's own, so identity, quota, price, limits and
// authority cannot be sent from the browser. AuthorityEffect: None.

export const SCHEMA = "omega.context.response.v1";
export const OPS = ["solve", "verify"] as const;
export type Op = (typeof OPS)[number];

// Below the engine's own ceilings (solve 1 MiB, verify 16 MiB, jcs.rs), and
// within what a hosted function accepts.
export const MAX_BODY_BYTES: Record<Op, number> = { solve: 1024 * 1024, verify: 4 * 1024 * 1024 };

const CONTEXT_ALLOWED: Record<Op, readonly string[]> = {
  solve: ["instance"],
  verify: ["instance", "certificate"],
};

export type Screened = { ok: true; text: string } | { ok: false; status: number; code: string; message: string };

export function isOp(op: string): op is Op {
  return (OPS as readonly string[]).includes(op);
}

export function utf8Length(s: string): number {
  return new TextEncoder().encode(s).length;
}

export function screenContext(op: Op, text: string): Screened {
  if (utf8Length(text) > MAX_BODY_BYTES[op]) return { ok: false, status: 413, code: "BODY_TOO_LARGE", message: `The request is over ${MAX_BODY_BYTES[op] / 1024} KiB.` };
  let parsed: unknown;
  try {
    parsed = JSON.parse(text);
  } catch {
    return { ok: false, status: 400, code: "REQUEST_INVALID", message: "Body must be JSON." };
  }
  if (parsed === null || typeof parsed !== "object" || Array.isArray(parsed)) {
    return { ok: false, status: 400, code: "REQUEST_INVALID", message: "Body must be a JSON object." };
  }
  for (const k of Object.keys(parsed)) {
    if (!CONTEXT_ALLOWED[op].includes(k)) {
      return { ok: false, status: 400, code: "REQUEST_INVALID", message: `Unknown field "${k.slice(0, 40)}" for ${op}. The server decides identity, limits and authority.` };
    }
  }
  if (!("instance" in parsed)) return { ok: false, status: 400, code: "REQUEST_INVALID", message: "An instance is required." };
  return { ok: true, text };
}
