import "server-only";
import { userKey, VaultError } from "@/lib/keyvault";

// Forward one request to the engine (omega_engine_pfp/engine_rs) with the
// server-held PFP_ENGINE_TOKEN and, when the user saved one, their own
// OpenRouter key in X-OpenRouter-Key. Neither ever reaches the browser.
// The Clerk user id goes out as X-Anomalon-User, taken from the server-side
// session only; the engine uses it for ownership and quotas and trusts it only
// on Bearer-authenticated requests. Nothing the browser sends can set it.

export function refusal(status: number, code: string, message: string, schema = "omega.pfp.beta-run.v1") {
  return Response.json({ schema_version: schema, status: "REFUSED", refusal: { code, message }, authority_effect: "None" }, { status });
}

type ForwardOpts = { userId: string; withKey: boolean; timeoutMs: number; schema: string };

export async function forward(path: string, body: unknown, opts: ForwardOpts): Promise<Response> {
  return forwardBytes(path, JSON.stringify(body), opts);
}

// Forward the request text exactly as the browser sent it. The context seam
// (/v1/context/*) admits raw bytes itself (EC-09a: duplicate keys, floats,
// BOM, depth), so re-serializing here would hide what it must refuse.
export async function forwardBytes(path: string, bodyText: string, opts: ForwardOpts): Promise<Response> {
  // Clerk ids are short ASCII tokens; anything else is not sent as a header.
  if (!/^[A-Za-z0-9_-]{1,128}$/.test(opts.userId)) {
    return refusal(500, "USER_INVALID", "The session user could not be identified safely.", opts.schema);
  }
  const url = process.env.PFP_ENGINE_URL;
  const token = process.env.PFP_ENGINE_TOKEN;
  if (!url || !token) return refusal(503, "ENGINE_NOT_CONFIGURED", "The engine is not connected yet.", opts.schema);

  const headers: Record<string, string> = {
    "Content-Type": "application/json",
    Authorization: `Bearer ${token}`,
    "X-Anomalon-User": opts.userId,
  };
  if (opts.withKey) {
    try {
      const key = await userKey(opts.userId);
      if (key) headers["X-OpenRouter-Key"] = key;
    } catch (e) {
      if (e instanceof VaultError) return refusal(e.status, e.code, e.message, opts.schema);
      return refusal(502, "KEY_STORE_UNREACHABLE", "Could not read your saved key.", opts.schema);
    }
  }
  try {
    const upstream = await fetch(`${url.replace(/\/$/, "")}${path}`, {
      method: "POST",
      headers,
      body: bodyText,
      signal: AbortSignal.timeout(opts.timeoutMs),
      cache: "no-store",
    });
    const text = await upstream.text();
    return new Response(text, { status: upstream.status, headers: { "Content-Type": "application/json" } });
  } catch {
    return refusal(502, "ENGINE_UNREACHABLE", "The engine did not answer. A free host may be waking up; try again in a minute.", opts.schema);
  }
}
