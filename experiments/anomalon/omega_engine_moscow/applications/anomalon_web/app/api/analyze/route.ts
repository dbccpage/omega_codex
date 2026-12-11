import { auth } from "@clerk/nextjs/server";
import { forward, refusal } from "@/lib/engine";
import { auditPrompt, MAX_PROMPT_BYTES, SAMPLE_PROMPT } from "@/lib/audit";

// The engine runs elsewhere (see omega_engine_pfp/engine_rs). This handler
// lets an unsigned visitor run the built-in sample prompt in one click, gates
// custom prompts behind sign-in, and attaches deterministic rule-span findings
// and a copyable audit record to every completed check.
export const maxDuration = 120;

export async function POST(request: Request) {
  let body: { seed?: unknown; offline?: unknown; evaluatedAt?: unknown };
  try {
    body = await request.json();
  } catch {
    return refusal(400, "REQUEST_INVALID", "Enter a prompt to check before running Audit.");
  }
  if (!body || typeof body !== "object" || typeof body.seed !== "string" || body.seed.trim() === "") {
    return refusal(400, "REQUEST_INVALID", "Enter a prompt to check before running Audit.");
  }
  if (new TextEncoder().encode(body.seed).length > MAX_PROMPT_BYTES) {
    return refusal(
      413,
      "SEED_TOO_LARGE",
      "The prompt is over the 16 KB limit; shorten it and try again."
    );
  }

  let userId: string | null = null;
  try {
    const session = await auth();
    userId = session?.userId ?? null;
  } catch {
    userId = null;
  }

  const evaluatedAt = typeof body.evaluatedAt === "string" ? body.evaluatedAt : undefined;
  const isSample = body.seed.trim() === SAMPLE_PROMPT.trim();

  if (!userId) {
    if (isSample) {
      return Response.json(auditPrompt(SAMPLE_PROMPT, { evaluatedAt }));
    }
    return refusal(
      401,
      "UNAUTHORIZED",
      "Sign in to check your own prompt. The example prompt runs without signing in."
    );
  }

  const localAudit = auditPrompt(body.seed, { evaluatedAt });
  const offline = body.offline === true;
  if (offline) {
    return Response.json(localAudit);
  }

  const upstreamRes = await forward(
    "/v1/analyze",
    { seed: body.seed, offline: false },
    {
      userId,
      withKey: true,
      timeoutMs: 115_000,
      schema: "omega.pfp.beta-run.v1",
    }
  );
  if (!upstreamRes.ok) {
    return upstreamRes;
  }
  try {
    const upstreamJson = await upstreamRes.json();
    return Response.json({
      ...localAudit,
      ...upstreamJson,
      findings: localAudit.findings,
      passes: localAudit.passes,
      recordText: localAudit.recordText,
      inputSha256: localAudit.inputSha256,
      rulesVersion: localAudit.rulesVersion,
      evaluatedAt: localAudit.evaluatedAt,
      overallState: localAudit.overallState,
    });
  } catch {
    return Response.json(localAudit);
  }
}
