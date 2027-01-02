// UX-01: exact number rendering. No float is parsed or produced, and a
// missing value is "not reported", never 0.
import assert from "node:assert/strict";
import { test } from "node:test";
import { loadTs } from "./_load.mjs";

const exact = loadTs("lib/exact.ts");
const format = loadTs("lib/workbench/format.ts");
const funding = loadTs("lib/workbench/funding.ts");

test("a decimal point and an exponent are refused, never rounded", () => {
  for (const parse of [exact.parseNatural, exact.parseInteger, exact.parseRational]) {
    assert.equal(parse("0.5").code, "DECIMAL_POINT");
    assert.equal(parse("1e3").code, "EXPONENT");
    assert.equal(parse("1E3").code, "EXPONENT");
    assert.equal(parse(0.5).code, "NOT_TEXT");
  }
  assert.equal(exact.readCount(0.5).ok, false);
  assert.equal(exact.readCount(2 ** 53).ok, false, "an unsafe integer may already be rounded");
});

test("canonical text only, matching the Rust Price::exact contract", () => {
  assert.equal(exact.parseNatural("007").code, "NOT_CANONICAL");
  assert.equal(exact.parseNatural("+7").code, "NOT_CANONICAL");
  assert.equal(exact.parseInteger("-0").code, "NOT_CANONICAL");
  assert.equal(exact.parseInteger("-12").value, -12n);
  assert.equal(exact.parseRational("2/4").code, "NOT_REDUCED");
  assert.equal(exact.parseRational("3/1").code, "NOT_CANONICAL");
  assert.equal(exact.parseRational("0/5").code, "NOT_CANONICAL");
  assert.equal(exact.parseRational("1/0").code, "ZERO_DENOMINATOR");
  assert.equal(exact.parseRational("x".repeat(5000)).code, "TOO_LONG");
  const r = exact.parseRational("3/2");
  assert.equal(r.value.num, 3n);
  assert.equal(r.value.den, 2n);
  assert.equal(exact.formatRational(r.value), "3/2");
  assert.equal(exact.parseRational("0").value.num, 0n, "'0' stays an exact zero");
});

test("a missing residual renders 'not reported', never 0", () => {
  assert.equal(format.residualLabel(undefined), "not reported");
  assert.equal(format.residualLabel(null), "not reported");
  assert.match(format.residualReading(undefined), /^not reported: .*It is not 0\.$/);
  assert.match(format.residualReading(0), /^0: these word checks found no catalogue patterns/);
  assert.match(format.residualReading("0"), /^0: /);
  assert.match(format.residualReading("7/2"), /^7\/2: the weighted count/);
  assert.match(format.residualReading(0.5), /^refused \(NOT_TEXT\)/);
  assert.match(format.residualReading("0.5"), /^refused \(DECIMAL_POINT\)/);
});

test("'12345678901234567890' micro-USD renders exactly", () => {
  assert.equal(funding.microUsd("12345678901234567890"), "$12345678901234.567890");
  assert.equal(exact.microUsd("12345678901234567890"), "$12345678901234.567890");
  assert.equal(funding.microUsd("0"), "$0.000000");
  assert.equal(funding.microUsd(5400), "$0.005400");
  assert.equal(funding.microUsd(undefined), "unknown");
  assert.equal(funding.microUsd("1.5"), "unknown");
  assert.equal(funding.microUsd("-1"), "unknown");
});

test("formatBytes uses integer arithmetic, rounding half up to one decimal", () => {
  assert.equal(format.formatBytes(1023), "1023 B");
  assert.equal(format.formatBytes(1024), "1.0 KiB");
  assert.equal(format.formatBytes(1536), "1.5 KiB");
  assert.equal(format.formatBytes(1075), "1.0 KiB");
  assert.equal(format.formatBytes(1076), "1.1 KiB");
  assert.equal(format.formatBytes("1099511627776"), "1073741824.0 KiB");
  assert.equal(format.formatBytes(undefined), "—");
  assert.equal(format.formatBytes(1.5), "—");
});

test("format.ts and funding.ts no longer call toFixed or parseFloat", async () => {
  const { readFileSync } = await import("node:fs");
  const { root } = await import("./_load.mjs");
  for (const f of ["lib/exact.ts", "lib/workbench/format.ts", "lib/workbench/funding.ts"]) {
    const src = readFileSync(`${root}/${f}`, "utf8");
    for (const word of ["toFixed", "parseFloat", "Math.round"]) assert.ok(!src.includes(word), `${f} uses ${word}`);
  }
});
