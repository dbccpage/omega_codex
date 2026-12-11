import { localAllowed } from "@/lib/local-runner";
import { exportExperiment } from "@/lib/local-zip";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { existsSync, lstatSync, readFileSync } from "node:fs";

export const runtime = "nodejs";
export async function POST(request: Request) {
  if (!localAllowed(request)) return Response.json({ error: "Local runner unavailable" }, { status: 403 });
  try {
    const text = await request.text();
    if (Buffer.byteLength(text) > 12_000_000) return Response.json({ error: "Package too large" }, { status: 413 });
    const { id, workbench_base64, seed } = JSON.parse(text);
    if (typeof id !== "string" || !/^[A-Za-z0-9_-]{1,96}$/.test(id) || (workbench_base64 !== undefined && (typeof workbench_base64 !== "string" || typeof seed !== "string" || !/^[A-Za-z0-9+/]*={0,2}$/.test(workbench_base64)))) return Response.json({ error: "Invalid export" }, { status: 400 });
    const db = new DatabaseSync(join(process.cwd(), "local_data", "workbench.sqlite"), { readOnly: true });
    try {
      const row = db.prepare("SELECT record_json FROM experiments WHERE id = ?").get(id) as { record_json: string } | undefined;
      if (!row) return Response.json({ error: "Experiment not found" }, { status: 404 });
      const record = JSON.parse(row.record_json);
      if (record.status === "IN_PROGRESS") return Response.json({ error: "Run has not finished" }, { status: 409 });
      if (workbench_base64 && record.seed !== seed) return Response.json({ error: "The selected experiment has a different seed" }, { status: 409 });
      // Older local Runner records predate saving every manifest input in SQLite.
      // Include the fixed supporting files if still present in their run folder.
      if (/^[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$/.test(id)) {
        record.files ??= {};
        for (const phase of ["wf3/mining", "wf3/solver", "wf1"]) for (const name of ["preparation_manifest.json", "prepared.json", "response_schema.json", "system_prompt.txt", "user_prompt.txt", "task.json", "collection.json"]) {
          const relative = `${phase}/${name}`;
          if (record.files[relative]) continue;
          const path = join(process.cwd(), "local_data", "runner", id, ...relative.split("/"));
          if (existsSync(path) && lstatSync(path).isFile() && lstatSync(path).size <= 2_000_000) record.files[relative] = readFileSync(path).toString("base64");
        }
      }
      const zip = exportExperiment(record, workbench_base64 ? Buffer.from(workbench_base64, "base64") : undefined);
      return Response.json({ zip_base64: zip.toString("base64") }, { headers: { "Cache-Control": "no-store" } });
    } finally { db.close(); }
  } catch { return Response.json({ error: "Could not export experiment" }, { status: 500 }); }
}
