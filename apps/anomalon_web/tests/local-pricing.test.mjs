import assert from "node:assert/strict";
import { test } from "node:test";
import { fetchOpenRouterModelPricing } from "../../../omega_engine_woland/infrastructure/providers/openrouter_pricing.ts";

const model = "deepseek/deepseek-v4.1-flash";

test("public pricing keeps exact decimal strings and source without sending credentials", async (t) => {
  let seen;
  t.mock.method(globalThis, "fetch", async (url, options) => {
    seen = url;
    assert.equal(new URL(url).pathname, "/api/v1/models");
    assert.equal(new URL(url).protocol, "https:");
    assert.equal(options.headers, undefined);
    assert.equal(options.body, undefined);
    assert.equal(options.cache, "no-store");
    assert.ok(options.signal instanceof AbortSignal);
    return Response.json({ data: [{ id: model, pricing: { prompt: "0.000001", completion: "0" } }] });
  });
  const quote = await fetchOpenRouterModelPricing(model);
  assert.equal(quote.model, model);
  assert.equal(quote.prompt, "0.000001");
  assert.equal(quote.completion, "0");
  assert.equal(quote.source, seen);
  assert.ok(Number.isFinite(Date.parse(quote.observed_at)));
});

for (const pricing of [undefined, { prompt: 1, completion: "2" }, { prompt: "-1", completion: "2" }, { prompt: "1", completion: "Infinity" }]) {
  test(`invalid pricing refuses: ${JSON.stringify(pricing)}`, async (t) => {
    t.mock.method(globalThis, "fetch", async () => Response.json({ data: [{ id: model, pricing }] }));
    await assert.rejects(fetchOpenRouterModelPricing(model), /PRICING_UNAVAILABLE/);
  });
}

test("missing model refuses", async (t) => {
  t.mock.method(globalThis, "fetch", async () => Response.json({ data: [{ id: "other", pricing: { prompt: "1", completion: "2" } }] }));
  await assert.rejects(fetchOpenRouterModelPricing(model), /PRICING_UNAVAILABLE/);
});

test("failed HTTP refuses without a second request", async (t) => {
  const mock = t.mock.method(globalThis, "fetch", async () => new Response("unavailable", { status: 503 }));
  await assert.rejects(fetchOpenRouterModelPricing(model), /PRICING_UNAVAILABLE/);
  assert.equal(mock.mock.callCount(), 1);
});
