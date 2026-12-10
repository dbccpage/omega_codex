import "server-only";
import { createCipheriv, createDecipheriv, randomBytes } from "node:crypto";
import { clerkClient } from "@clerk/nextjs/server";

// The user's own OpenRouter key, encrypted with AES-256-GCM under
// ANOMALON_KEY_SECRET (32 random bytes, base64, server env only) and stored in
// the user's Clerk privateMetadata, which only this backend can read. The Clerk
// user id is the additional authenticated data, so a ciphertext copied to
// another account does not decrypt. The plaintext key never reaches the
// browser: only `present`, `last4` and `saved_at` do.

const FIELD = "openrouter_key";
const VERSION = 1;

type Sealed = { v: number; iv: string; ct: string; tag: string; last4: string; saved_at: string };

export type KeyStatus = { present: boolean; last4?: string; saved_at?: string };

export class VaultError extends Error {
  constructor(public code: string, message: string, public status: number) {
    super(message);
  }
}

function secret(): Buffer {
  const raw = process.env.ANOMALON_KEY_SECRET ?? "";
  const key = Buffer.from(raw, "base64");
  if (key.length !== 32) {
    throw new VaultError("KEY_STORE_NOT_CONFIGURED", "Key storage is not set up on this site yet.", 503);
  }
  return key;
}

export function seal(plain: string, userId: string, now = new Date()): Sealed {
  const iv = randomBytes(12);
  const cipher = createCipheriv("aes-256-gcm", secret(), iv);
  cipher.setAAD(Buffer.from(userId, "utf8"));
  const ct = Buffer.concat([cipher.update(plain, "utf8"), cipher.final()]);
  return {
    v: VERSION,
    iv: iv.toString("base64"),
    ct: ct.toString("base64"),
    tag: cipher.getAuthTag().toString("base64"),
    last4: plain.slice(-4),
    saved_at: now.toISOString(),
  };
}

export function unseal(sealed: Sealed, userId: string): string {
  if (sealed.v !== VERSION) throw new VaultError("KEY_UNREADABLE", "Your saved key is in an old format. Save it again.", 409);
  try {
    const decipher = createDecipheriv("aes-256-gcm", secret(), Buffer.from(sealed.iv, "base64"));
    decipher.setAAD(Buffer.from(userId, "utf8"));
    decipher.setAuthTag(Buffer.from(sealed.tag, "base64"));
    return Buffer.concat([decipher.update(Buffer.from(sealed.ct, "base64")), decipher.final()]).toString("utf8");
  } catch (e) {
    if (e instanceof VaultError) throw e;
    throw new VaultError("KEY_UNREADABLE", "Your saved key could not be decrypted. Save it again.", 409);
  }
}

/** Shape check only: OpenRouter keys start with sk-or- and carry no whitespace. */
export function checkShape(key: unknown): string {
  if (typeof key !== "string") throw new VaultError("REQUEST_INVALID", "Send the key as a string.", 400);
  const k = key.trim();
  if (!/^sk-or-[A-Za-z0-9_-]{8,200}$/.test(k)) {
    throw new VaultError("KEY_SHAPE_INVALID", "That does not look like an OpenRouter key (sk-or-…).", 400);
  }
  return k;
}

async function sealedOf(userId: string): Promise<Sealed | null> {
  const client = await clerkClient();
  const user = await client.users.getUser(userId);
  const value = (user.privateMetadata as Record<string, unknown>)[FIELD];
  return value && typeof value === "object" ? (value as Sealed) : null;
}

export async function keyStatus(userId: string): Promise<KeyStatus> {
  const s = await sealedOf(userId);
  return s ? { present: true, last4: s.last4, saved_at: s.saved_at } : { present: false };
}

export async function saveKey(userId: string, plain: string): Promise<KeyStatus> {
  const sealed = seal(plain, userId);
  const client = await clerkClient();
  await client.users.updateUserMetadata(userId, { privateMetadata: { [FIELD]: sealed } });
  return { present: true, last4: sealed.last4, saved_at: sealed.saved_at };
}

export async function deleteKey(userId: string): Promise<KeyStatus> {
  const client = await clerkClient();
  await client.users.updateUserMetadata(userId, { privateMetadata: { [FIELD]: null } });
  return { present: false };
}

/** The plaintext key for one engine request, or null when none is saved. */
export async function userKey(userId: string): Promise<string | null> {
  const s = await sealedOf(userId);
  return s ? unseal(s, userId) : null;
}
