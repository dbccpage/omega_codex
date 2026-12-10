import { auth } from "@clerk/nextjs/server";
import { checkShape, deleteKey, keyStatus, saveKey, VaultError } from "@/lib/keyvault";
import { checkOpenRouterKey } from "../../../../../omega_engine_woland/infrastructure/providers/openrouter_key_check";

// GET: whether a key is saved (last four characters only). POST {key}: check it
// with OpenRouter, then encrypt and save it. DELETE: remove it.

function refuse(status: number, code: string, message: string) {
  return Response.json({ status: "REFUSED", refusal: { code, message } }, { status });
}

function fromError(e: unknown) {
  if (e instanceof VaultError) return refuse(e.status, e.code, e.message);
  return refuse(502, "KEY_STORE_UNREACHABLE", "Could not reach the key store. Try again.");
}

export async function GET() {
  const { userId } = await auth();
  if (!userId) return refuse(401, "UNAUTHORIZED", "Sign in first.");
  try {
    return Response.json(await keyStatus(userId));
  } catch (e) {
    return fromError(e);
  }
}

export async function POST(request: Request) {
  const { userId } = await auth();
  if (!userId) return refuse(401, "UNAUTHORIZED", "Sign in first.");
  let key: string;
  try {
    key = checkShape(((await request.json()) as { key?: unknown }).key);
  } catch (e) {
    return e instanceof VaultError ? fromError(e) : refuse(400, "REQUEST_INVALID", "Body must be JSON {key}.");
  }
  // OpenRouter's key endpoint answers 200 for a live key and 401 otherwise.
  try {
    const check = await checkOpenRouterKey(key);
    if (check.status === 401 || check.status === 403) return refuse(400, "KEY_REJECTED", "OpenRouter did not accept this key.");
    if (!check.ok) return refuse(502, "KEY_CHECK_UNAVAILABLE", `OpenRouter answered ${check.status}; the key was not saved. Try again.`);
  } catch {
    return refuse(502, "KEY_CHECK_UNAVAILABLE", "Could not reach OpenRouter to check the key; it was not saved.");
  }
  try {
    return Response.json(await saveKey(userId, key));
  } catch (e) {
    return fromError(e);
  }
}

export async function DELETE() {
  const { userId } = await auth();
  if (!userId) return refuse(401, "UNAUTHORIZED", "Sign in first.");
  try {
    return Response.json(await deleteKey(userId));
  } catch (e) {
    return fromError(e);
  }
}
