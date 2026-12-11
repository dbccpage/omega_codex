import { auth } from "@clerk/nextjs/server";
import { forward, refusal } from "@/lib/engine";

// Paper review steps: plan, section, assemble (see omega_engine_pfp/engine_rs/src/review.rs).
// Only `section` calls a model, so only it carries the user's key.
export const maxDuration = 300;

const SCHEMA = "omega.pfp.review-run.v1";
const STEPS = new Set(["plan", "section", "assemble"]);
const MAX_PAPER_BYTES = 256 * 1024;

export async function POST(request: Request, { params }: { params: Promise<{ step: string }> }) {
  const { step } = await params;
  if (!STEPS.has(step)) return refusal(404, "NOT_FOUND", "Review steps are plan, section and assemble.", SCHEMA);
  const { userId } = await auth();
  if (!userId) return refusal(401, "UNAUTHORIZED", "Sign in to use the engine.", SCHEMA);

  let body: { paper?: unknown; offline?: unknown } | null;
  try {
    body = await request.json();
  } catch {
    return refusal(400, "REQUEST_INVALID", "Body must be JSON.", SCHEMA);
  }
  if (!body || typeof body.paper !== "string" || body.paper.trim() === "") {
    return refusal(400, "REQUEST_INVALID", "Paste or load a paper first.", SCHEMA);
  }
  if (new TextEncoder().encode(body.paper).length > MAX_PAPER_BYTES) {
    return refusal(413, "PAPER_TOO_LARGE", "The paper is over 256 KiB.", SCHEMA);
  }
  return forward(`/v1/review/${step}`, body, {
    userId,
    withKey: step === "section" && body.offline !== true,
    timeoutMs: step === "section" ? 290_000 : 60_000,
    schema: SCHEMA,
  });
}
