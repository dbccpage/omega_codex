// UX-03: the web layer is a projection only. It calls its own /api/ routes,
// lets no request field claim authority, and takes the engine user id from
// the server-side session alone.
//
// LIMIT: this is a text scan of the source tree. It sees fetch calls, the
// ALLOWED field lists and how userId is assigned, by their spelling. It
// cannot see an authority claim built from innocuous field names (a field
// called "status" whose value the engine reads as a permit), a fetch reached
// through an alias or a computed property, or code outside components/, lib/
// and app/api/. A pass means these spellings are absent, nothing more.
//
// PROJECTION_ONLY_ROOT, when set, scans another copy of the tree; the PR body
// records the injection run that uses it.
import assert from "node:assert/strict";
import { readdirSync, readFileSync, statSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { root as defaultRoot } from "./_load.mjs";

const root = process.env.PROJECTION_ONLY_ROOT ? path.resolve(process.env.PROJECTION_ONLY_ROOT) : defaultRoot;

function files(dir, out = []) {
  for (const name of readdirSync(dir)) {
    if (name === "node_modules" || name.startsWith(".")) continue;
    const p = path.join(dir, name);
    if (statSync(p).isDirectory()) files(p, out);
    else if (/\.(ts|tsx)$/.test(name) && !name.endsWith(".d.ts")) out.push(p);
  }
  return out;
}
const rel = (p) => path.relative(root, p).split(path.sep).join("/");
const read = (p) => readFileSync(p, "utf8");

// Server-only modules are the server half of an /api/ route: they hold the
// engine URL and token and are never bundled for the browser.
const isServerOnly = (src) => /^\s*import\s+["']server-only["'];?/m.test(src);

// A fetch whose target is a same-origin static asset, named with the reason.
const STATIC_ASSET_FETCHES = {
  "components/workbench/RecordedDemo.tsx": { arg: "zipPath", constant: ["lib/workbench/recorded.ts", "RECORDED_ZIP_PATH"] },
};

test("every fetch in components/ and lib/ targets /api/, except named server-only and static-asset cases", () => {
  const offenders = [];
  for (const f of [...files(path.join(root, "components")), ...files(path.join(root, "lib"))]) {
    const src = read(f);
    for (const m of src.matchAll(/\bfetch\s*\(\s*([^,)]*)/g)) {
      const arg = m[1].trim();
      if (/^["'`]\/api\//.test(arg)) continue;
      if (isServerOnly(src)) continue;
      const known = STATIC_ASSET_FETCHES[rel(f)];
      if (known && arg === known.arg) {
        const [file, name] = known.constant;
        const def = new RegExp(`export const ${name}\\s*=\\s*"([^"]*)"`).exec(read(path.join(root, file)));
        assert.ok(def, `${name} not found in ${file}`);
        assert.match(def[1], /^\/(?!\/)/, `${name} must be a same-origin path`);
        continue;
      }
      offenders.push(`${rel(f)}: fetch(${arg.slice(0, 60)}`);
    }
  }
  assert.deepEqual(offenders, [], `fetch outside /api/:\n${offenders.join("\n")}`);
});

const FORBIDDEN_FIELDS = ["authority_effect", "authorization", "decision", "approved", "verified"];

// Every string literal inside an `ALLOWED ... = { ... }` or `[ ... ]` block.
function allowedLists(src) {
  const lists = [];
  for (const m of src.matchAll(/\bconst\s+(\w*ALLOWED\w*)\b[^=]*=\s*/g)) {
    const start = m.index + m[0].length;
    const open = src[start];
    const close = open === "{" ? "}" : open === "[" ? "]" : null;
    if (!close) continue;
    let depth = 0;
    let end = start;
    for (; end < src.length; end++) {
      if (src[end] === open) depth++;
      else if (src[end] === close && --depth === 0) break;
    }
    const block = src.slice(start, end + 1);
    lists.push({ name: m[1], fields: [...block.matchAll(/["']([A-Za-z0-9_.-]+)["']/g)].map((x) => x[1]) });
  }
  return lists;
}

test("no ALLOWED list admits an authority field", () => {
  const validate = path.join(root, "lib/workbench/validate.ts");
  const found = allowedLists(read(validate));
  assert.ok(found.length > 0, "lib/workbench/validate.ts has no ALLOWED list to check");
  const hits = [];
  for (const f of files(path.join(root, "lib"))) {
    for (const list of allowedLists(read(f))) {
      for (const field of list.fields) {
        if (FORBIDDEN_FIELDS.includes(field.toLowerCase())) hits.push(`${rel(f)} ${list.name} admits "${field}"`);
      }
    }
  }
  assert.deepEqual(hits, [], hits.join("\n"));
});

// How a route may obtain the id it forwards: the Clerk session, or the
// workbench's development-only loopback identity (README "Local Workbench").
const SESSION_SOURCES = [/await auth\(\)/, /session\?\.userId/, /"local-offline-review"/];

test("forward() takes the user id only from the server-side session", () => {
  const engine = read(path.join(root, "lib/engine.ts"));
  const header = /"X-Anomalon-User":\s*([^,\n}]+)/.exec(engine);
  assert.ok(header, "lib/engine.ts does not set X-Anomalon-User");
  assert.equal(header[1].trim(), "opts.userId", "X-Anomalon-User must come from the caller's opts.userId");

  const routes = files(path.join(root, "app/api")).filter((f) => /\bforward\w*\s*\(/.test(read(f)));
  assert.ok(routes.length >= 3, "expected the engine proxy routes");
  for (const f of routes) {
    const src = read(f);
    const name = rel(f);
    assert.ok(!/headers\.get\(\s*["'`]x-anomalon-user/i.test(src), `${name} reads X-Anomalon-User from the request`);
    assert.ok(!/(body|input|parsed|json)\??\.(userId|user_id|user)\b/.test(src), `${name} reads a user id from the request body`);
    for (const call of src.matchAll(/\bforward\w*\s*\(/g)) {
      const opts = src.slice(call.index, src.indexOf(")", src.indexOf("schema", call.index)) + 1);
      assert.match(opts, /\buserId\b/, `${name}: a forward call without userId`);
    }
    const assignments = [...src.matchAll(/^.*\buserId\b\s*(?:\}\s*)?=(?!=).*$/gm)].map((m) => m[0]);
    assert.ok(assignments.length > 0, `${name} forwards a userId it never assigns`);
    for (const line of assignments) {
      // Clearing to null leads to the 401 refusal, never to a forwarded id.
      if (/userId(:\s*string\s*\|\s*null)?\s*=\s*null;/.test(line)) continue;
      assert.ok(SESSION_SOURCES.some((r) => r.test(line)), `${name}: userId assigned from something other than the session: ${line.trim()}`);
    }
  }
});
