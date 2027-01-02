// UX-07: the residual view model reads the BS-05 goldens that omega_types
// writes. The fixtures are copies, pinned by digest; the web authors none.
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";
import { loadTs, root } from "./_load.mjs";
import { checkPinned, digestMismatches, repo } from "./_fixtures.mjs";

const plain = (x) => JSON.parse(JSON.stringify(x === undefined ? null : x));
const residual = loadTs("lib/solve/residual.ts");
const GOLDENS = "omega_engine/crates_rs/tests/omega_types/fixtures/context_outcome";

test("the fixtures are the omega_types goldens, byte for byte, and all of them", () => {
  const { manifest } = checkPinned("lib/solve/fixtures");
  const rust = readdirSync(path.join(repo, GOLDENS)).filter((n) => n.endsWith(".json")).sort();
  assert.deepEqual(manifest.files.map((f) => f.path).sort(), rust, "every Rust golden is copied, and nothing else");
  const web = readdirSync(path.join(root, "lib/solve/fixtures")).filter((n) => n.endsWith(".json") && n !== "manifest.json").sort();
  assert.deepEqual(web, rust, "no hand-authored fixture sits beside the copies");
});

test("a fixture edited by hand fails the digest check", () => {
  const dir = path.join(root, "lib/solve/fixtures");
  const manifest = JSON.parse(readFileSync(path.join(dir, "manifest.json"), "utf8"));
  const target = "residual_time_microusd.json";
  const edited = (p) => {
    const bytes = readFileSync(p);
    return path.basename(p) === target ? Buffer.from(bytes.toString("utf8").replace('"1250"', '"1251"')) : bytes;
  };
  assert.deepEqual(digestMismatches(dir, manifest, edited), [target]);
});

test("every golden reads into a view; prices are exact or 'unknown'", () => {
  const dir = path.join(root, "lib/solve/fixtures");
  const views = {};
  for (const name of readdirSync(dir).filter((n) => n !== "manifest.json")) {
    const r = residual.readOutcome(JSON.parse(readFileSync(path.join(dir, name), "utf8")));
    assert.ok(r.ok, `${name}: ${r.code} ${r.detail}`);
    views[name] = plain(r.view);
  }
  assert.equal(views["residual_compute_unknown.json"].price.text, "unknown");
  assert.equal(views["residual_compute_unknown.json"].causeLabel, "not enough compute");
  assert.equal(views["residual_compute_unknown.json"].replay, "no execution record yet");
  assert.equal(views["residual_time_microusd.json"].price.text, "$0.001250");
  assert.equal(views["residual_time_microusd.json"].causeLabel, "took too long");
  assert.equal(views["residual_no_known_answer_work_units.json"].price.text, "1040 work units");
  assert.equal(views["refused_cap_exceeded.json"].code, "CapExceeded");
  assert.equal(views["stopped_operator.json"].atStep, "3");
  assert.equal(views["resolved_feasible.json"].kind, "resolved");
});

test("what the Rust type refuses is refused here", () => {
  const base = JSON.parse(readFileSync(path.join(root, "lib/solve/fixtures/residual_time_microusd.json"), "utf8"));
  const withPrice = (price) => ({ ...base, residual: { ...base.residual, price } });
  assert.equal(residual.readOutcome(withPrice({ unit: "microusd", value: 1250 })).code, "BAD_PRICE");
  assert.equal(residual.readOutcome(withPrice({ unit: "microusd", value: "12.5" })).code, "BAD_PRICE");
  assert.equal(residual.readOutcome(withPrice({ unit: "instrument_cost", value: "2/4" })).code, "BAD_PRICE");
  assert.equal(residual.readOutcome(withPrice(0)).code, "BAD_PRICE", "0 is not unknown");
  assert.equal(residual.readOutcome(withPrice({ unit: "instrument_cost", value: "3/2" })).view.price.text, "3/2 (instrument cost scale)");
  assert.equal(residual.readOutcome(withPrice({ unit: "work_units", value: "0" })).view.price.text, "0 work units", "'0' stays exact zero");
  assert.equal(residual.readOutcome({ ...base, extra: 1 }).code, "UNKNOWN_FIELD");
  assert.equal(residual.readOutcome({ ...base, residual: { ...base.residual, cause: "luck" } }).code, "UNKNOWN_CAUSE");
  assert.equal(residual.readOutcome({ kind: "maybe" }).code, "UNKNOWN_KIND");
});

test("an unbalanced census is refused (BS-06: open = eligible - selected - pruned)", () => {
  assert.deepEqual(plain(residual.checkCensus({ eligible: "10", selected: "1", pruned: "6", open: "3" }).view), { eligible: "10", selected: "1", pruned: "6", open: "3" });
  assert.equal(residual.checkCensus({ eligible: "10", selected: "1", pruned: "6", open: "4" }).code, "CENSUS_UNBALANCED");
  assert.equal(residual.checkCensus({ eligible: "3", selected: "2", pruned: "2", open: "0" }).code, "CENSUS_UNBALANCED");
  assert.equal(residual.checkCensus({ eligible: "10", selected: "1", pruned: "6", open: "3.0" }).code, "CENSUS_NOT_EXACT");
  assert.equal(residual.checkCensus({ eligible: "10", selected: "1", pruned: "6" }).code, "MISSING_FIELD");
  assert.equal(
    residual.checkCensus({ eligible: "123456789012345678901234567890", selected: "1", pruned: "0", open: "123456789012345678901234567889" }).ok,
    true,
  );
});

test("cause_map.json matches OUTCOME_MAP and ResidualCause in the Rust source", async () => {
  const { outcomeRows, causeNames } = await import("../scripts/sync-engine-fixtures.mjs");
  const map = JSON.parse(readFileSync(path.join(root, "lib/solve/cause_map.json"), "utf8"));
  const rs = readFileSync(path.join(repo, map.source), "utf8");
  assert.deepEqual(map.outcome_map, outcomeRows(rs));
  assert.equal(map.outcome_map.length, 38);
  assert.deepEqual(Object.keys(map.causes), causeNames(rs));
  assert.deepEqual(Object.keys(map.causes), ["compute", "no_known_answer", "time"]);
});
