import { auth } from "@clerk/nextjs/server";
import { forward, refusal } from "@/lib/engine";
import { isStep, MAX_BODY_BYTES, SCHEMA, utf8Length, validateStep } from "@/lib/workbench/validate";

// Proxy for the PFP Prompt Workbench (engine routes /v1/workbench/{prepare,call,
// check,package,cancel}). Signed-in users only. The user id comes from the Clerk
// session on the server and goes to the engine as X-Anomalon-User; the browser
// cannot supply or override it, nor quota, cost or the granted mode. The
// browser's idempotency key is passed through for `call`.
export const maxDuration = 120;

export async function POST(request: Request, { params }: { params: Promise<{ step: string }> }) {
  const { step } = await params;
  if (!isStep(step)) return refusal(404, "NOT_FOUND", "Workbench steps are prepare, call, check, package and cancel.", SCHEMA);
  const localOffline = process.env.NODE_ENV === "development" && process.env.WORKBENCH_LOCAL_OFFLINE === "1" && process.env.PFP_ENGINE_URL === "http://127.0.0.1:18080";
  if (localOffline) {
    const origin = request.headers.get("origin");
    const host = request.headers.get("host");
    if (host !== "127.0.0.1:3000" || origin !== "http://127.0.0.1:3000" || step === "call") return refusal(403, "LOCAL_ONLY", "Local offline mode only accepts requests from the local Workbench.", SCHEMA);
  }
  const { userId } = localOffline ? { userId: "local-offline-review" } : await auth();
  if (!userId) return refusal(401, "UNAUTHORIZED", "Sign in to use the workbench.", SCHEMA);

  const declared = Number(request.headers.get("content-length"));
  if (Number.isFinite(declared) && declared > MAX_BODY_BYTES) return refusal(413, "BODY_TOO_LARGE", "The request is over 64 KiB.", SCHEMA);
  let text: string;
  try {
    text = await request.text();
  } catch {
    return refusal(400, "REQUEST_INVALID", "Body could not be read.", SCHEMA);
  }
  if (utf8Length(text) > MAX_BODY_BYTES) return refusal(413, "BODY_TOO_LARGE", "The request is over 64 KiB.", SCHEMA);
  let parsed: unknown;
  try {
    parsed = JSON.parse(text);
  } catch {
    return refusal(400, "REQUEST_INVALID", "Body must be JSON.", SCHEMA);
  }

  const checked = validateStep(step, parsed);
  if (!checked.ok) return refusal(checked.status, checked.code, checked.message, SCHEMA);
  if (localOffline && step === "prepare" && (checked.body as { mode?: string }).mode !== "offline") return refusal(403, "LOCAL_OFFLINE_ONLY", "Local review only supports offline preparation.", SCHEMA);

  return forward(`/v1/workbench/${step}`, checked.body, {
    userId,
    withKey: checked.withKey,
    timeoutMs: checked.timeoutMs,
    schema: SCHEMA,
  });
}
