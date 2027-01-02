// Loads TypeScript sources for node --test without a bundler: each file is
// transpiled with the typescript compiler and run in a vm context. Relative and
// "@/" imports are loaded recursively; packages come from node_modules except
// the ones a test replaces.
import { readFileSync, existsSync } from "node:fs";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";
import path from "node:path";
import vm from "node:vm";
import ts from "typescript";

export const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const nodeRequire = createRequire(path.join(root, "package.json"));

function resolveSource(spec, from) {
  const base = spec.startsWith("@/") ? path.join(root, spec.slice(2)) : path.resolve(path.dirname(from), spec);
  for (const ext of ["", ".ts", ".tsx", ".json", "/index.ts", "/index.tsx"]) {
    const p = base + ext;
    if (existsSync(p) && !p.endsWith("/") && /\.(tsx?|json)$/.test(p)) return p;
  }
  throw new Error(`Cannot resolve ${spec} from ${from}`);
}

export function loadTs(file, { mocks = {}, globals = {} } = {}) {
  const cache = new Map();
  const g = { Response, Request, Headers, TextEncoder, TextDecoder, AbortSignal, Buffer, URL, atob, btoa, Blob, crypto: globalThis.crypto, console, ...globals };
  function load(abs) {
    if (cache.has(abs)) return cache.get(abs).exports;
    const mod = { exports: {} };
    cache.set(abs, mod);
    if (abs.endsWith(".json")) {
      mod.exports = JSON.parse(readFileSync(abs, "utf8"));
      return mod.exports;
    }
    const code = ts.transpileModule(readFileSync(abs, "utf8"), {
      fileName: abs,
      compilerOptions: { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022, jsx: ts.JsxEmit.ReactJSX, esModuleInterop: true },
    }).outputText;
    const req = (spec) => {
      if (spec in mocks) return mocks[spec];
      if (spec.startsWith(".") || spec.startsWith("@/")) return load(resolveSource(spec, abs));
      return nodeRequire(spec);
    };
    vm.runInNewContext(code, { module: mod, exports: mod.exports, require: req, process: { env: {} }, ...g }, { filename: abs });
    return mod.exports;
  }
  return load(path.join(root, file));
}
