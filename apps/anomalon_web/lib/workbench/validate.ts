// Request validation for the workbench proxy (app/api/workbench/[step]/route.ts).
// Pure functions: no Clerk, no fetch, so they can be tested directly.
//
// The browser may ask for things (a seed, a family, a mode to try). It may not
// tell the server who it is, how much quota it has, what a call costs, or which
// mode it is granted: those fields are not on any allow-list below, so a body
// that carries them is refused rather than forwarded. The engine decides the
// granted mode from the key and the host policy.

export const SCHEMA = "omega.pfp.workbench-run.v1";
export const STEPS = ["prepare", "call", "check", "package", "cancel"] as const;
export type Step = (typeof STEPS)[number];

export const MAX_BODY_BYTES = 64 * 1024;
export const MAX_SEED_BYTES = 16 * 1024;
export const MAX_REPLY_BYTES = 48 * 1024;

export type Refused = { ok: false; status: number; code: string; message: string };
export type Accepted = {
  ok: true;
  body: Record<string, unknown>;
  // Whether the user's saved OpenRouter key is read and forwarded for this step.
  withKey: boolean;
  timeoutMs: number;
};

const RUN_ID = /^[A-Za-z0-9_-]{8,96}$/;
const IDEMPOTENCY_KEY = /^[A-Za-z0-9_-]{16,128}$/;
const OP_ID = /^[A-Za-z0-9_.-]{1,120}$/;
const FIXTURE_ID = /^[a-z0-9_]{1,64}$/;
const FAMILIES = new Set(["auto", "generic.v1", "procurement_compare.v1"]);
const MODES = new Set(["offline", "live"]);
// Which funded lane a live call asks for. Only the engine decides whether it is served.
const PROVIDERS = new Set(["openrouter", "anthropic"]);
export const MAX_APPLY_OPS = 16;

const ALLOWED: Record<Step, readonly string[]> = {
  prepare: ["seed", "family", "apply_ops", "parent_run", "mode"],
  call: ["run_id", "idempotency_key", "provider"],
  check: ["run_id", "raw_reply", "fixture"],
  package: ["run_id"],
  cancel: ["run_id"],
};

function refuse(status: number, code: string, message: string): Refused {
  return { ok: false, status, code, message };
}

export function isStep(step: string): step is Step {
  return (STEPS as readonly string[]).includes(step);
}

export function utf8Length(s: string): number {
  return new TextEncoder().encode(s).length;
}

function runId(v: unknown): string | Refused {
  if (typeof v !== "string" || !RUN_ID.test(v)) return refuse(400, "REQUEST_INVALID", "run_id is missing or malformed.");
  return v;
}

export function validateStep(step: Step, raw: unknown): Accepted | Refused {
  if (raw === null || typeof raw !== "object" || Array.isArray(raw)) {
    return refuse(400, "REQUEST_INVALID", "Body must be a JSON object.");
  }
  const input = raw as Record<string, unknown>;
  for (const k of Object.keys(input)) {
    if (!ALLOWED[step].includes(k)) {
      return refuse(400, "REQUEST_INVALID", `Unknown field "${k.slice(0, 40)}" for ${step}. The server decides identity, quota, cost and granted mode.`);
    }
  }

  if (step === "prepare") {
    const seed = input.seed;
    if (typeof seed !== "string" || seed.trim() === "") return refuse(400, "REQUEST_INVALID", "Write or paste a prompt first.");
    if (utf8Length(seed) > MAX_SEED_BYTES) return refuse(413, "SEED_TOO_LARGE", "The prompt is over 16 KiB.");
    const body: Record<string, unknown> = { seed };
    if (input.family !== undefined) {
      if (typeof input.family !== "string" || !FAMILIES.has(input.family)) return refuse(400, "REQUEST_INVALID", "family must be auto, generic.v1 or procurement_compare.v1.");
      body.family = input.family;
    }
    if (input.apply_ops !== undefined) {
      const ops = input.apply_ops;
      if (!Array.isArray(ops) || ops.length > MAX_APPLY_OPS || !ops.every((o) => typeof o === "string" && OP_ID.test(o))) {
        return refuse(400, "REQUEST_INVALID", "apply_ops must be a short list of operation ids.");
      }
      body.apply_ops = ops;
    }
    if (input.parent_run !== undefined && input.parent_run !== null) {
      const p = runId(input.parent_run);
      if (typeof p !== "string") return p;
      body.parent_run = p;
    }
    const mode = input.mode === undefined ? "offline" : input.mode;
    if (typeof mode !== "string" || !MODES.has(mode)) return refuse(400, "REQUEST_INVALID", "mode must be offline or live.");
    body.mode = mode;
    // The key is read only to let the engine decide whether live can be granted.
    return { ok: true, body, withKey: mode === "live", timeoutMs: 100_000 };
  }

  const id = runId(input.run_id);
  if (typeof id !== "string") return id;

  if (step === "call") {
    const k = input.idempotency_key;
    if (typeof k !== "string" || !IDEMPOTENCY_KEY.test(k)) return refuse(400, "REQUEST_INVALID", "An idempotency_key of 16 to 128 letters, digits, - or _ is required.");
    const body: Record<string, unknown> = { run_id: id, idempotency_key: k };
    let withKey = true;
    if (input.provider !== undefined) {
      if (typeof input.provider !== "string" || !PROVIDERS.has(input.provider)) return refuse(400, "REQUEST_INVALID", "provider must be openrouter or anthropic.");
      body.provider = input.provider;
      // The host pays for the work lane: the user's own OpenRouter key is not read or forwarded for it.
      if (input.provider === "anthropic") withKey = false;
    }
    return { ok: true, body, withKey, timeoutMs: 115_000 };
  }

  if (step === "check") {
    const hasReply = input.raw_reply !== undefined;
    const hasFixture = input.fixture !== undefined;
    if (hasReply === hasFixture) return refuse(400, "REQUEST_INVALID", "Send either raw_reply or fixture.");
    if (hasReply) {
      if (typeof input.raw_reply !== "string" || input.raw_reply.trim() === "") return refuse(400, "REQUEST_INVALID", "Paste a reply first.");
      if (utf8Length(input.raw_reply) > MAX_REPLY_BYTES) return refuse(413, "REPLY_TOO_LARGE", "The reply is over 48 KiB.");
      return { ok: true, body: { run_id: id, raw_reply: input.raw_reply }, withKey: false, timeoutMs: 60_000 };
    }
    if (typeof input.fixture !== "string" || !FIXTURE_ID.test(input.fixture)) return refuse(400, "REQUEST_INVALID", "fixture must be a short lowercase id.");
    return { ok: true, body: { run_id: id, fixture: input.fixture }, withKey: false, timeoutMs: 60_000 };
  }

  // package, cancel
  return { ok: true, body: { run_id: id }, withKey: false, timeoutMs: 60_000 };
}

// ---- the trajectory in a run record (omega.pfp.workbench-trajectory.v1) ----
// The trajectory comes back in the engine's response, not in a request, so no
// request field is added above. This check is what the page uses before it
// draws one: a trajectory is drawn only when every point carries its whole gate
// vector G1 to G6 next to its quantum picture, so a purity can never be shown
// alone. A record that fails the check is refused with a reason, not drawn.

export const TRAJECTORY_SCHEMA = "omega.pfp.workbench-trajectory.v1";
export const TRAJECTORY_HEADING = "quantum picture (how far this step moved the prompt)";
export const GATE_IDS = ["G1", "G2", "G3", "G4", "G5", "G6"] as const;
const GATE_STATUSES = new Set(["PASS", "FAIL", "NOT_MEASURED", "BASELINE"]);

export type TrajectoryCheck = { ok: true; points: Record<string, unknown>[] } | { ok: false; reason: string };

function isRec(v: unknown): v is Record<string, unknown> {
  return v !== null && typeof v === "object" && !Array.isArray(v);
}

export function validateTrajectory(raw: unknown): TrajectoryCheck {
  if (!isRec(raw)) return { ok: false, reason: "no trajectory" };
  if (raw.schema !== TRAJECTORY_SCHEMA) return { ok: false, reason: "unknown trajectory schema" };
  if (!Array.isArray(raw.points) || raw.points.length === 0) return { ok: false, reason: "no points" };
  const points: Record<string, unknown>[] = [];
  for (const p of raw.points) {
    if (!isRec(p) || typeof p.id !== "string") return { ok: false, reason: "a point has no id" };
    const gates = p.gates;
    if (!Array.isArray(gates) || gates.length !== GATE_IDS.length) return { ok: false, reason: `point ${p.id} has no full gate vector` };
    for (let i = 0; i < GATE_IDS.length; i++) {
      const g = gates[i];
      if (!isRec(g) || g.id !== GATE_IDS[i] || typeof g.status !== "string" || !GATE_STATUSES.has(g.status)) {
        return { ok: false, reason: `point ${p.id} has a malformed gate ${GATE_IDS[i]}` };
      }
    }
    if (!isRec(p.verdict) || typeof p.verdict.status !== "string") return { ok: false, reason: `point ${p.id} has no verdict` };
    const q = p.quantum_picture;
    if (!isRec(q) || q.heading !== TRAJECTORY_HEADING) return { ok: false, reason: `point ${p.id} has no labelled quantum picture` };
    if (q.qjsd_previous !== null && q.qjsd_previous !== undefined && (!isRec(q.qjsd_previous) || q.qjsd_previous.label !== "float")) {
      return { ok: false, reason: `point ${p.id}: the QJSD cell is not labelled float` };
    }
    points.push(p);
  }
  return { ok: true, points };
}

// ---- the clause-slot topology on a trajectory point (omega.pfp.workbench-clause-topology.v1) ----
// A reading, never a verdict. It is drawn only when it is whole: integer Betti
// numbers, a component list that adds up to beta0, a sign class that agrees with
// its own flag, the polarity labelled as a word heuristic, and no verdict or
// "healthier" field of its own. A block that fails is refused with a reason.

export const TOPOLOGY_SCHEMA = "omega.pfp.workbench-clause-topology.v1";
const TOPOLOGY_STATUSES = new Set(["OBSERVED", "NO_CLAUSES", "WITHHELD", "UNAVAILABLE"]);

export type TopologyCheck = { ok: true; status: string } | { ok: false; reason: string };

function count(v: unknown): v is number {
  return typeof v === "number" && Number.isInteger(v) && v >= 0;
}

export function validateTopology(raw: unknown): TopologyCheck {
  if (!isRec(raw)) return { ok: false, reason: "no topology block" };
  if (raw.schema !== TOPOLOGY_SCHEMA) return { ok: false, reason: "unknown topology schema" };
  if (typeof raw.status !== "string" || !TOPOLOGY_STATUSES.has(raw.status)) return { ok: false, reason: "unknown topology status" };
  for (const banned of ["verdict", "healthier", "score", "blocked_by"]) {
    if (banned in raw) return { ok: false, reason: `the topology block carries a "${banned}" field; it is a reading, not a verdict` };
  }
  if (typeof raw.no_verdict !== "string") return { ok: false, reason: "the topology block does not say it carries no verdict" };
  if (raw.status !== "OBSERVED") {
    if ("betti" in raw || "signed" in raw) return { ok: false, reason: `a ${raw.status} topology block must not carry readings` };
    return { ok: true, status: raw.status };
  }
  const b = raw.betti;
  if (!isRec(b) || !count(b.b0) || !count(b.b1) || !count(b.b2_terminal)) return { ok: false, reason: "beta0, beta1 and beta2 must be whole numbers" };
  const comps = raw.components;
  if (!Array.isArray(comps) || !comps.every((c) => Array.isArray(c) && c.length > 0 && c.every((x) => typeof x === "string"))) {
    return { ok: false, reason: "the component list is malformed" };
  }
  if (comps.length !== b.b0) return { ok: false, reason: "the component list does not add up to beta0" };
  if (!Array.isArray(raw.edges) || !Array.isArray(raw.slots)) return { ok: false, reason: "the edge or slot list is missing" };
  const s = raw.signed;
  if (!isRec(s)) return { ok: false, reason: "the signed reading is missing" };
  if (s.class !== "zero" && s.class !== "nonzero") return { ok: false, reason: "the sign class must be zero or nonzero" };
  if (typeof s.frustrated !== "boolean" || s.frustrated !== (s.class === "nonzero")) return { ok: false, reason: "the sign class and the frustration flag disagree" };
  if (s.evidence_status !== "prompt_only") return { ok: false, reason: "polarity must be labelled prompt_only (a word heuristic)" };
  if (s.frustrated && !(Array.isArray(s.loop) && s.loop.length >= 3 && s.loop.every((x) => typeof x === "string"))) {
    return { ok: false, reason: "a frustrated reading must show its loop" };
  }
  if (!s.frustrated && s.loop !== null && s.loop !== undefined) return { ok: false, reason: "a consistent reading has no loop to show" };
  return { ok: true, status: "OBSERVED" };
}
