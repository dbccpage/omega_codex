import { auth } from "@clerk/nextjs/server";
import { forwardBytes, refusal } from "@/lib/engine";
import { isOp, MAX_BODY_BYTES, SCHEMA, screenContext } from "@/lib/context/validate";

// Thin proxy to the engine's computation-context seam (EXP-01):
// POST /api/context/observation-cost/{solve,verify} ->
// /v1/context/observation-cost/{solve,verify}. Signed-in users only. The user
// id comes from the Clerk session on the server and goes out as
// X-Anomalon-User; the body is forwarded as the exact text received, so the
// engine's byte admission sees what the browser sent. The answer comes back
// unchanged. Nothing here computes, prices or authorizes. AuthorityEffect: None.
export const maxDuration = 60;

export async function POST(request: Request, { params }: { params: Promise<{ op: string }> }) {
  const { op } = await params;
  if (!isOp(op)) return refusal(404, "NOT_FOUND", "Observation-cost operations are solve and verify.", SCHEMA);
  const { userId } = await auth();
  if (!userId) return refusal(401, "UNAUTHORIZED", "Sign in to run the observation-cost pilot.", SCHEMA);

  const declared = Number(request.headers.get("content-length"));
  if (Number.isFinite(declared) && declared > MAX_BODY_BYTES[op]) return refusal(413, "BODY_TOO_LARGE", "The request is too large.", SCHEMA);
  let text: string;
  try {
    text = await request.text();
  } catch {
    return refusal(400, "REQUEST_INVALID", "Body could not be read.", SCHEMA);
  }
  const screened = screenContext(op, text);
  if (!screened.ok) return refusal(screened.status, screened.code, screened.message, SCHEMA);

  return forwardBytes(`/v1/context/observation-cost/${op}`, screened.text, {
    userId,
    withKey: false,
    timeoutMs: 55_000,
    schema: SCHEMA,
  });
}
