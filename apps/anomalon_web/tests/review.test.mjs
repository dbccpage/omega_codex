import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import vm from "node:vm";
import * as crypto from "node:crypto";
import ts from "typescript";

const root = new URL("../", import.meta.url);

function load(path, imports, globals = {}) {
  const source = readFileSync(new URL(path, root), "utf8");
  const code = ts.transpileModule(source, {
    compilerOptions: { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022 },
  }).outputText;
  const exports = {};
  vm.runInNewContext(code, {
    exports,
    require(name) {
      assert.ok(name in imports, `Unexpected import ${name}`);
      return imports[name];
    },
    Response, TextEncoder, AbortSignal, Buffer,
    ...globals,
  });
  return exports;
}

function route() {
  let keyReads = 0;
  let forwards = 0;
  class VaultError extends Error {}
  const engine = load("lib/engine.ts", {
    "server-only": {},
    "@/lib/keyvault": {
      VaultError,
      async userKey() {
        keyReads++;
        throw new Error("damaged saved key");
      },
    },
  }, {
    process: { env: { PFP_ENGINE_URL: "https://engine.invalid", PFP_ENGINE_TOKEN: "test-token" } },
    async fetch() {
      forwards++;
      return Response.json({ status: "COMPLETE" });
    },
  });
  const handler = load("app/api/review/[step]/route.ts", {
    "@clerk/nextjs/server": { auth: async () => ({ userId: "test-user" }) },
    "@/lib/engine": engine,
  });
  return {
    handler,
    counts: () => ({ keyReads, forwards }),
  };
}

async function post(handler, step, body) {
  return handler.POST(new Request("http://localhost/api/review/" + step, {
    method: "POST", body: JSON.stringify(body),
  }), { params: Promise.resolve({ step }) });
}

test("offline sections and host steps bypass an unreadable saved key", async () => {
  const { handler, counts } = route();
  for (const step of ["plan", "section", "assemble"]) {
    const result = await post(handler, step, { paper: "A paper", offline: true });
    assert.equal(result.status, 200);
  }
  assert.deepEqual(counts(), { keyReads: 0, forwards: 3 });
});

test("online sections refuse an unreadable key before contacting the engine", async () => {
  const { handler, counts } = route();
  const result = await post(handler, "section", { paper: "A paper", offline: false });
  assert.equal(result.status, 502);
  assert.equal((await result.json()).refusal.code, "KEY_STORE_UNREACHABLE");
  assert.deepEqual(counts(), { keyReads: 1, forwards: 0 });
});

test("malformed JSON bodies return a refusal without forwarding", async () => {
  const { handler, counts } = route();
  for (const body of [null, false, 1, [], {}, { paper: " " }]) {
    assert.equal((await post(handler, "plan", body)).status, 400);
  }
  assert.deepEqual(counts(), { keyReads: 0, forwards: 0 });
});

test("saved keys decrypt only for their bound account", () => {
  const vault = load("lib/keyvault.ts", {
    "server-only": {},
    "node:crypto": crypto,
    "@clerk/nextjs/server": {},
  }, { process: { env: { ANOMALON_KEY_SECRET: Buffer.alloc(32, 7).toString("base64") } } });
  const sealed = vault.seal("sk-or-test-fixture", "owner");
  assert.equal(vault.unseal(sealed, "owner"), "sk-or-test-fixture");
  assert.throws(() => vault.unseal(sealed, "another-user"));
  assert.throws(() => vault.unseal({ ...sealed, ct: "AA==" }, "owner"));
});

const keyProvider = "../../../../../omega_engine_woland/infrastructure/providers/openrouter_key_check";

test("key validation uses the provider owner and saves only accepted keys", async () => {
  for (const [upstream, expected, saves] of [[200, 200, 1], [401, 400, 0], [403, 400, 0], [503, 502, 0], ["timeout", 502, 0]]) {
    let saved = 0;
    const provider = load("../../omega_engine_woland/infrastructure/providers/openrouter_key_check.ts", {}, {
      async fetch(url, options) {
        assert.equal(new URL(url).pathname, "/api/v1/key");
        assert.equal(new URL(url).protocol, "https:");
        assert.equal(options.headers.Authorization, "Bearer synthetic-key");
        assert.equal(options.cache, "no-store");
        assert.ok(options.signal instanceof AbortSignal);
        if (upstream === "timeout") throw new Error("timeout");
        return new Response(null, { status: upstream });
      },
    });
    const handler = load("app/api/key/route.ts", {
      "@clerk/nextjs/server": { auth: async () => ({ userId: "owner" }) },
      "@/lib/keyvault": {
        VaultError: class extends Error {},
        checkShape: (key) => key,
        async saveKey(userId, key) {
          assert.equal(userId, "owner");
          assert.equal(key, "synthetic-key");
          saved++;
          return { saved: true };
        },
      },
      [keyProvider]: provider,
    });
    const result = await handler.POST(new Request("http://localhost/api/key", {
      method: "POST", body: JSON.stringify({ key: "synthetic-key" }),
    }));
    assert.equal(result.status, expected);
    assert.equal(saved, saves);
  }
});

test("unauthenticated key submission cannot reach the provider or vault", async () => {
  const handler = load("app/api/key/route.ts", {
    "@clerk/nextjs/server": { auth: async () => ({ userId: null }) },
    "@/lib/keyvault": {},
    [keyProvider]: { checkOpenRouterKey: () => assert.fail("unauthorized provider call") },
  });
  assert.equal((await handler.POST(new Request("http://localhost/api/key", { method: "POST" }))).status, 401);
});
