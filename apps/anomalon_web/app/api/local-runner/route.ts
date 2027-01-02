import { claim, localAllowed, pricing, start } from "@/lib/local-runner";
import { mkdirSync } from "node:fs";
import { join } from "node:path";

export const runtime = "nodejs";
export const maxDuration = 300;

export async function GET(request: Request) {
  if (!localAllowed(request)) return Response.json({ error: "Local runner unavailable" }, { status: 403 });
  try { return Response.json(await pricing(), { headers: { "Cache-Control": "no-store" } }); }
  catch { return Response.json({ error: "Could not obtain current model prices; running is disabled." }, { status: 503 }); }
}

export async function POST(request: Request) {
  if (!localAllowed(request)) return Response.json({ error: "Local runner unavailable" }, { status: 403 });
  try {
    const raw = await request.text();
    if (Buffer.byteLength(raw, "utf8") > 20_000) return Response.json({ error: "Request too large" }, { status: 413 });
    const { id, seed, quote } = JSON.parse(raw);
    if (typeof id !== "string" || !/^[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$/.test(id) || typeof seed !== "string" || !seed.trim() || Buffer.byteLength(seed, "utf8") > 16_384 || typeof quote?.prompt !== "string" || typeof quote?.completion !== "string") return Response.json({ error: "Invalid run" }, { status: 400 });
    let current;
    try { current = await pricing(); } catch { return Response.json({ error: "Current pricing unavailable; no run was started." }, { status: 503 }); }
    if (current.prompt !== quote.prompt || current.completion !== quote.completion) return Response.json({ error: "Model prices changed. Check the prices again before running." }, { status: 409 });
    const preflight = { displayed: quote, checked_before_dispatch: current, estimated_workflow_allowance_usd: "0.004999", maximum_workflows: 1, maximum_provider_calls: 2, miner_max_output_tokens: 1000, solver_max_output_tokens: 3000, automatic_fallback: false };
    if (!claim(id, seed, preflight)) return Response.json({ status: "ALREADY_CLAIMED", message: "This run was already started; inspect your library before starting another." }, { status: 409 });
    mkdirSync(join(process.cwd(), "local_data", "runner"), { recursive: true });
    const result = await start(id, seed, preflight);
    return Response.json({ status: result.status, id }, { headers: { "Cache-Control": "no-store" } });
  } catch { return Response.json({ error: "Local runner stopped. Its provider outcome may be unknown; inspect the saved run before trying again." }, { status: 500 }); }
}
