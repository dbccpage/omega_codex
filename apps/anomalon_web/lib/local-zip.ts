import { createHash } from "node:crypto";
import { crc32 } from "@/lib/workbench/zip";

// Stored ZIP, fixed ASCII entry names supplied by the caller. The existing
// Workbench ZIP is nested intact so its own manifest and bytes stay unchanged.
export function makeZip(entries: { name: string; bytes: Uint8Array }[]): Buffer {
  const local: Buffer[] = [], central: Buffer[] = [];
  let offset = 0;
  for (const { name, bytes } of entries) {
    if (!/^[A-Za-z0-9][A-Za-z0-9._-]{0,99}$/.test(name) || name.includes("..")) throw new Error("Invalid entry name");
    const n = Buffer.from(name), body = Buffer.from(bytes), crc = crc32(body);
    const h = Buffer.alloc(30); h.writeUInt32LE(0x04034b50); h.writeUInt16LE(20, 4); h.writeUInt32LE(crc, 14); h.writeUInt32LE(body.length, 18); h.writeUInt32LE(body.length, 22); h.writeUInt16LE(n.length, 26);
    const c = Buffer.alloc(46); c.writeUInt32LE(0x02014b50); c.writeUInt16LE(20, 4); c.writeUInt16LE(20, 6); c.writeUInt32LE(crc, 16); c.writeUInt32LE(body.length, 20); c.writeUInt32LE(body.length, 24); c.writeUInt16LE(n.length, 28); c.writeUInt32LE(offset, 42);
    local.push(h, n, body); central.push(c, n); offset += h.length + n.length + body.length;
  }
  const directory = Buffer.concat(central), end = Buffer.alloc(22);
  end.writeUInt32LE(0x06054b50); end.writeUInt16LE(entries.length, 8); end.writeUInt16LE(entries.length, 10); end.writeUInt32LE(directory.length, 12); end.writeUInt32LE(offset, 16);
  return Buffer.concat([...local, directory, end]);
}

export function exportExperiment(record: { id: string; seed: string; status: string; answer?: string; operators?: unknown; cost?: string; note?: string; files?: Record<string, string> }, workbench?: Buffer): Buffer {
  const summary = { id: record.id, seed: record.seed, status: record.status, answer: record.answer ?? null, operators: record.operators ?? [], cost: record.cost ?? "Unknown", note: record.note ?? "" };
  const entries: { name: string; bytes: Buffer }[] = [
    { name: "START_HERE.txt", bytes: Buffer.from("Runner results are unverified model proposals. The Workbench package, when present, is nested intact. Runner artifacts are preserved as recorded; provider costs may be incomplete. Files can contain your prompt and model responses.\n") },
    { name: "runner-summary.json", bytes: Buffer.from(JSON.stringify(summary, null, 2)) },
  ];
  if (workbench) entries.push({ name: "workbench-package.zip", bytes: workbench });
  // Names originate from saved records, including historical imports. Flatten
  // only safe paths and fail on collisions rather than silently omit data.
  const names = new Set(entries.map((e) => e.name));
  for (const [path, encoded] of Object.entries(record.files ?? {}).sort(([a], [b]) => a.localeCompare(b))) {
    if (!/^[A-Za-z0-9_./-]+$/.test(path) || path.split("/").some((p) => !p || p === "." || p === "..") || typeof encoded !== "string") throw new Error("Invalid stored artifact");
    const name = `runner-${path.replaceAll("/", "--")}`;
    if (names.has(name)) throw new Error("Artifact name collision");
    names.add(name);
    entries.push({ name, bytes: Buffer.from(encoded, "base64") });
  }
  const manifest = entries.map(({ name, bytes }) => ({ name, bytes: bytes.length, sha256: createHash("sha256").update(bytes).digest("hex") }));
  entries.push({ name: "export-manifest.json", bytes: Buffer.from(JSON.stringify({ schema: "local-runner-export-v1", files: manifest }, null, 2)) });
  return makeZip(entries);
}
