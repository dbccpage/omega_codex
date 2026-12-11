import { localAllowed } from "@/lib/local-runner";
import { createHash } from "node:crypto";
import { mkdirSync } from "node:fs";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";

export const runtime = "nodejs";
export const dynamic = "force-dynamic";
function hash(value: string) { return createHash("sha256").update(value).digest("hex"); }
function database() {
  const dir = join(process.cwd(), "local_data"); mkdirSync(dir, { recursive: true });
  const db = new DatabaseSync(join(dir, "workbench.sqlite"));
  db.exec("PRAGMA busy_timeout=5000; CREATE TABLE IF NOT EXISTS experiments (id TEXT PRIMARY KEY, record_json TEXT NOT NULL); CREATE TABLE IF NOT EXISTS prompt_families (id TEXT PRIMARY KEY, name TEXT NOT NULL, kind TEXT NOT NULL); CREATE TABLE IF NOT EXISTS prompt_family_members (family_id TEXT NOT NULL, experiment_id TEXT NOT NULL, PRIMARY KEY (family_id, experiment_id))");
  return db;
}

export async function GET(request: Request) {
  if (!localAllowed(request)) return Response.json({ error: "Local library unavailable" }, { status: 403 });
  try {
    const db = database();
    try {
      const experiments = db.prepare("SELECT id, record_json FROM experiments ORDER BY rowid DESC").all() as { id: string; record_json: string }[];
      db.exec("BEGIN IMMEDIATE");
      try {
        for (const row of experiments) {
          const e = JSON.parse(row.record_json);
          if (typeof e.seed !== "string" || !e.seed.trim()) continue;
          const id = `seed-${hash(e.seed)}`;
          db.prepare("INSERT OR IGNORE INTO prompt_families VALUES (?, ?, ?)").run(id, `Seed: ${e.seed.slice(0, 100)}`, "exact-seed");
          db.prepare("INSERT OR IGNORE INTO prompt_family_members VALUES (?, ?)").run(id, row.id);
        }
        db.exec("COMMIT");
      } catch (error) { db.exec("ROLLBACK"); throw error; }
      const families = db.prepare("SELECT id, name, kind FROM prompt_families ORDER BY rowid DESC").all() as { id: string; name: string; kind: string }[];
      const members = db.prepare("SELECT family_id, experiment_id FROM prompt_family_members").all() as { family_id: string; experiment_id: string }[];
      const data = new Map(experiments.map((row) => { const e = JSON.parse(row.record_json); return [row.id, { id: row.id, seed: e.seed, status: e.status, cost: e.cost, operators: e.operators ?? [], answer: e.answer }]; }));
      return Response.json({ families: families.map((f) => ({ ...f, experiments: members.filter((m) => m.family_id === f.id).flatMap((m) => data.has(m.experiment_id) ? [data.get(m.experiment_id)] : []) })) }, { headers: { "Cache-Control": "no-store" } });
    } finally { db.close(); }
  } catch { return Response.json({ error: "Could not read families" }, { status: 500 }); }
}

export async function POST(request: Request) {
  if (!localAllowed(request)) return Response.json({ error: "Local library unavailable" }, { status: 403 });
  try {
    const raw = await request.text();
    if (Buffer.byteLength(raw) > 4096) return Response.json({ error: "Request too large" }, { status: 413 });
    const { experiment_id, name } = JSON.parse(raw);
    if (typeof experiment_id !== "string" || !/^[A-Za-z0-9_-]{1,96}$/.test(experiment_id) || typeof name !== "string" || !name.trim() || name.trim().length > 100) return Response.json({ error: "Invalid family" }, { status: 400 });
    const db = database();
    try {
      if (!db.prepare("SELECT id FROM experiments WHERE id = ?").get(experiment_id)) return Response.json({ error: "Experiment not found" }, { status: 404 });
      const normalized = name.trim(); const id = `named-${hash(normalized.toLocaleLowerCase("en-US"))}`;
      db.exec("BEGIN IMMEDIATE");
      try { db.prepare("INSERT OR IGNORE INTO prompt_families VALUES (?, ?, ?)").run(id, normalized, "named"); db.prepare("INSERT OR IGNORE INTO prompt_family_members VALUES (?, ?)").run(id, experiment_id); db.exec("COMMIT"); }
      catch (error) { db.exec("ROLLBACK"); throw error; }
      return Response.json({ id });
    } finally { db.close(); }
  } catch { return Response.json({ error: "Could not save family" }, { status: 500 }); }
}
