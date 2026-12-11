import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import vm from "node:vm";
import * as crypto from "node:crypto";
import ts from "typescript";

const root = new URL("../", import.meta.url);

function loadTs(relPath, imports = {}, globals = {}) {
  const source = readFileSync(new URL(relPath, root), "utf8");
  const code = ts.transpileModule(source, {
    compilerOptions: {
      module: ts.ModuleKind.CommonJS,
      target: ts.ScriptTarget.ES2022,
      jsx: ts.JsxEmit.ReactJSX,
    },
  }).outputText;
  const exports = {};
  const mod = { exports };
  vm.runInNewContext(code, {
    exports,
    module: mod,
    require(name) {
      assert.ok(name in imports, `Unexpected import ${name} in ${relPath}`);
      return imports[name];
    },
    Response,
    Request,
    TextEncoder,
    AbortSignal,
    Buffer,
    crypto,
    ...globals,
  });
  return mod.exports;
}

test("SAMPLE_PROMPT triggers at least one finding and one pass, and every finding has exact input spans and rule", () => {
  const audit = loadTs("lib/audit.ts", { "node:crypto": crypto });
  const res = audit.auditPrompt(audit.SAMPLE_PROMPT, {
    evaluatedAt: "2026-11-05T00:00:00Z",
  });
  assert.equal(res.status, "COMPLETE");
  assert.ok(res.findings.length >= 1, "expected at least one finding on SAMPLE_PROMPT");
  assert.ok(res.passes.length >= 1, "expected at least one passed rule on SAMPLE_PROMPT");

  for (const f of res.findings) {
    assert.ok(f.ruleId && f.ruleName, "finding must name its rule");
    assert.ok(f.whyItMatters && f.whyItMatters.length > 10, "finding must explain why it matters");
    assert.ok(f.fix && f.fix.length > 10, "finding must show the fix or question to answer");
    assert.ok(Array.isArray(f.spans) && f.spans.length >= 1, `finding ${f.ruleId} must have at least one span`);
    for (const sp of f.spans) {
      assert.ok(Number.isInteger(sp.start) && Number.isInteger(sp.end) && sp.end > sp.start);
      assert.equal(
        audit.SAMPLE_PROMPT.slice(sp.start, sp.end),
        sp.quote,
        `span quote mismatch for ${f.ruleId}`
      );
    }
  }
});

test("deterministic record: running the same input against the same rules version produces the exact same record", () => {
  const audit = loadTs("lib/audit.ts", { "node:crypto": crypto });
  const r1 = audit.auditPrompt(audit.SAMPLE_PROMPT, {
    evaluatedAt: "2026-11-05T12:00:00Z",
  });
  const r2 = audit.auditPrompt(audit.SAMPLE_PROMPT, {
    evaluatedAt: "2026-11-05T12:00:00Z",
  });
  assert.equal(r1.recordText, r2.recordText);
  assert.ok(r1.recordText.includes(`input_sha256: ${r1.inputSha256}`));
  assert.ok(r1.recordText.includes(`rules_version: ${r1.rulesVersion}`));
  assert.ok(r1.recordText.includes("overall_state:"));
  assert.ok(r1.recordText.includes("evaluated_at: 2026-11-05T12:00:00Z"));
  for (const f of r1.findings) {
    assert.ok(r1.recordText.includes(f.ruleId));
    assert.ok(r1.recordText.includes(f.ruleName));
  }
});

test("plain failure messages for empty input and oversized input without raw status codes or stack traces", () => {
  const audit = loadTs("lib/audit.ts", { "node:crypto": crypto });
  const emptyRes = audit.auditPrompt("   ");
  assert.equal(emptyRes.status, "REFUSED");
  assert.equal(emptyRes.refusal.message, "Enter a prompt to check before running Audit.");
  assert.ok(!/\b(400|413|500|502|503|Error:|at )\b/.test(emptyRes.refusal.message));

  const hugeRes = audit.auditPrompt("a".repeat(16 * 1024 + 10));
  assert.equal(hugeRes.status, "REFUSED");
  assert.equal(
    hugeRes.refusal.message,
    "The prompt is over the 16 KB limit; shorten it and try again."
  );
  assert.ok(!/\b(400|413|500|502|503|Error:|at )\b/.test(hugeRes.refusal.message));
});

test("/api/analyze allows unsigned visitors to run the sample only and gates custom inputs behind sign-in", async () => {
  const audit = loadTs("lib/audit.ts", { "node:crypto": crypto });
  const engine = loadTs(
    "lib/engine.ts",
    {
      "server-only": {},
      "@/lib/keyvault": {
        VaultError: class extends Error {},
        async userKey() {
          return null;
        },
      },
    },
    { process: { env: {} } }
  );
  const route = loadTs("app/api/analyze/route.ts", {
    "@clerk/nextjs/server": {
      auth: async () => ({ userId: null }),
    },
    "@/lib/engine": engine,
    "@/lib/audit": audit,
  });

  // Unsigned sample request succeeds with 200 and full audit result
  const sampleRes = await route.POST(
    new Request("http://localhost/api/analyze", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ seed: audit.SAMPLE_PROMPT, offline: true }),
    })
  );
  assert.equal(sampleRes.status, 200);
  const sampleJson = await sampleRes.json();
  assert.equal(sampleJson.status, "COMPLETE");
  assert.ok(sampleJson.findings.length >= 1);
  assert.ok(sampleJson.passes.length >= 1);

  // Unsigned custom prompt is gated with 401 and a plain sentence
  const customRes = await route.POST(
    new Request("http://localhost/api/analyze", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ seed: "Check my custom prompt please.", offline: true }),
    })
  );
  assert.equal(customRes.status, 401);
  const customJson = await customRes.json();
  assert.equal(customJson.status, "REFUSED");
  assert.equal(
    customJson.refusal.message,
    "Sign in to check your own prompt. The example prompt runs without signing in."
  );
});
