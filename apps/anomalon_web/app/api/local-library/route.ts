import { mkdirSync } from "node:fs";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { createHash } from "node:crypto";

// Single-machine development library. This is not multi-user authentication.
export const runtime = "nodejs";
export const dynamic = "force-dynamic";
const MAX_BYTES = 2_000_000;

function allowed(request: Request): boolean {
  return process.env.NODE_ENV === "development" && process.env.WORKBENCH_LOCAL_OFFLINE === "1" &&
    request.headers.get("host") === "127.0.0.1:3000" &&
    request.headers.get("x-local-library") === "1" &&
    (request.method === "GET" || request.headers.get("origin") === "http://127.0.0.1:3000");
}

function database() {
  const dir = join(process.cwd(), "local_data");
  mkdirSync(dir, { recursive: true });
  const db = new DatabaseSync(join(dir, "workbench.sqlite"));
  db.exec("PRAGMA busy_timeout = 5000; CREATE TABLE IF NOT EXISTS runs (run_id TEXT PRIMARY KEY, saved_at TEXT NOT NULL, entry_json TEXT NOT NULL); CREATE TABLE IF NOT EXISTS run_versions (version_id TEXT PRIMARY KEY, run_id TEXT NOT NULL, saved_at TEXT NOT NULL, entry_json TEXT NOT NULL); CREATE TABLE IF NOT EXISTS experiments (id TEXT PRIMARY KEY, record_json TEXT NOT NULL); INSERT OR IGNORE INTO run_versions SELECT 'legacy:' || run_id, run_id, saved_at, entry_json FROM runs");
  return db;
}

export async function GET(request: Request) {
  if (!allowed(request)) return Response.json({ error: "Local library unavailable" }, { status: 403 });
  try {
    const db = database();
    try {
      const rows = db.prepare("SELECT v.entry_json FROM run_versions v WHERE v.rowid = (SELECT MAX(x.rowid) FROM run_versions x WHERE x.run_id = v.run_id) ORDER BY v.rowid DESC LIMIT 100").all() as { entry_json: string }[];
      const experiments = db.prepare("SELECT record_json FROM experiments ORDER BY rowid DESC LIMIT 100").all() as { record_json: string }[];
      return Response.json({ entries: rows.map((row) => JSON.parse(row.entry_json)), experiments: experiments.map((row) => {
        const { id, seed, status, failure, operators, cost, note, answer } = JSON.parse(row.record_json);
        return { id, seed, status, failure, operators, cost, note, answer };
      }) }, { headers: { "Cache-Control": "no-store" } });
    } finally { db.close(); }
  } catch { return Response.json({ error: "Could not read local library" }, { status: 500 }); }
}

export async function POST(request: Request) {
  if (!allowed(request)) return Response.json({ error: "Local library unavailable" }, { status: 403 });
  const declared = Number(request.headers.get("content-length"));
  if (Number.isFinite(declared) && declared > MAX_BYTES) return Response.json({ error: "Run is too large to save" }, { status: 413 });
  try {
    const raw = await request.text();
    if (Buffer.byteLength(raw, "utf8") > MAX_BYTES) return Response.json({ error: "Run is too large to save" }, { status: 413 });
    const entry = JSON.parse(raw);
    if (!entry || typeof entry !== "object" || typeof entry.run_id !== "string" || !/^[A-Za-z0-9_-]{8,96}$/.test(entry.run_id) ||
        typeof entry.saved_at !== "string" || typeof entry.seed_text !== "string" || !entry.run || entry.run.run_id !== entry.run_id) {
      return Response.json({ error: "Invalid run record" }, { status: 400 });
    }
    const db = database();
    try {
      const digest = createHash("sha256").update(raw).digest("hex");
      db.prepare("INSERT OR IGNORE INTO run_versions (version_id, run_id, saved_at, entry_json) VALUES (?, ?, ?, ?)")
        .run(`${entry.run_id}:${digest}`, entry.run_id, entry.saved_at, raw);
    } finally { db.close(); }
    return Response.json({ saved: true });
  } catch { return Response.json({ error: "Could not save local run" }, { status: 500 }); }
}
