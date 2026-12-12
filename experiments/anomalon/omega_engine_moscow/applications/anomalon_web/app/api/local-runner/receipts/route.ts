import { localAllowed } from "@/lib/local-runner";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";

export const runtime = "nodejs";
export const dynamic = "force-dynamic";

export async function GET(request: Request) {
  if (!localAllowed(request)) return Response.json({ error: "Local runner unavailable" }, { status: 403 });
  const id = new URL(request.url).searchParams.get("id");
  if (!id || !/^[A-Za-z0-9_-]{1,96}$/.test(id)) return Response.json({ error: "Invalid run" }, { status: 400 });
  try {
    const db = new DatabaseSync(join(process.cwd(), "local_data", "workbench.sqlite"), { readOnly: true });
    try {
      const row = db.prepare("SELECT record_json FROM experiments WHERE id = ?").get(id) as { record_json: string } | undefined;
      if (!row) return Response.json({ error: "Run not found" }, { status: 404 });
      const record = JSON.parse(row.record_json);
      const allowed = ["preflight.json", "wf3/mining/receipt.json", "wf3/mining/receipt_manifest.json", "wf3/solver/receipt.json", "wf3/solver/receipt_manifest.json", "wf1/receipt.json", "wf1/receipt_manifest.json", "mining/receipt.json", "solver/receipt.json", "receipt.json"];
      const receipts: Record<string, unknown> = {};
      for (const name of allowed) {
        const value = record.files?.[name];
        if (typeof value === "string") {
          try { receipts[name] = JSON.parse(Buffer.from(value, "base64").toString("utf8")); } catch { receipts[name] = "Invalid receipt"; }
        }
      }
      return Response.json({ id, cost: record.cost, receipts }, { headers: { "Cache-Control": "no-store" } });
    } finally { db.close(); }
  } catch { return Response.json({ error: "Could not read receipts" }, { status: 500 }); }
}
