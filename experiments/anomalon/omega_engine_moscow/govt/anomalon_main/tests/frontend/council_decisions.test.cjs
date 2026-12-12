"use strict";

const test = require("node:test");
const assert = require("node:assert/strict");
const { bindDecisionView, bindConfiguredMeetings, decisionText } = require("../../frontend/web_ui/council_decisions.js");

function view(fetcher, configured = false) {
  const nodes = new Map();
  function element() {
    return {
      value: "", textContent: "", disabled: false, children: [],
      addEventListener(event, handler) { this.handler = handler; },
      replaceChildren(...children) { this.children = children; },
      set innerHTML(value) { assert.fail("Server text must not become HTML"); },
    };
  }
  const doc = {
    createElement: element,
    getElementById(id) {
      if (!nodes.has(id)) {
        const node = element();
        if (id === "fixture-evidence") {
          let textareaValue = "";
          Object.defineProperty(node, "value", {
            get() { return textareaValue; },
            set(value) { textareaValue = String(value).replace(/\r\n?/g, "\n"); },
          });
        }
        nodes.set(id, node);
      }
      return nodes.get(id);
    },
  };
  bindDecisionView(doc, fetcher);
  if (configured) bindConfiguredMeetings(doc, fetcher);
  doc.getElementById("decision-session").value = "session/one";
  doc.getElementById("decision-token").value = "test-only-token";
  return { get: id => doc.getElementById(id),
    submit: () => doc.getElementById("decision-form").handler({ preventDefault() {} }),
    load: () => doc.getElementById("configured-load").handler(),
    choose(profileId) {
      doc.getElementById("configured-profile").value = profileId;
      doc.getElementById("configured-profile").handler();
    },
    create: () => doc.getElementById("configured-form").handler({ preventDefault() {} }),
    closeNoQuorum() {
      const handler = doc.getElementById("no-quorum-form").handler;
      assert.equal(typeof handler, "function", "The no-quorum closure form must be bound");
      return handler({ preventDefault() {} });
    },
    resume() {
      const handler = doc.getElementById("resume-form").handler;
      assert.equal(typeof handler, "function", "The linked-resumption form must be bound");
      return handler({ preventDefault() {} });
    },
    runFixture() {
      const handler = doc.getElementById("fixture-form").handler;
      assert.equal(typeof handler, "function", "The fixture observation form must be bound");
      return handler({ preventDefault() {} });
    },
    importFixture(file) {
      const input = doc.getElementById("fixture-evidence-file");
      input.files = file ? [file] : [];
      assert.equal(typeof input.handler, "function", "Fixture evidence file input must be bound");
      return input.handler({ target: input });
    },
  };
}

test("reopens once with a header credential, clears it, and renders stored text safely", async () => {
  let requests = 0;
  const ui = view(async (url, options) => {
    requests++;
    assert.equal(url, "/api/councils/meetings/decision?session_id=session%2Fone");
    assert.equal(options.headers.Authorization, "Bearer test-only-token");
    assert.equal(options.redirect, "error");
    assert.equal(options.cache, "no-store");
    assert.equal(ui.get("decision-token").value, "");
    assert.equal(ui.get("decision-open").disabled, true);
    return { ok: true, json: async () => ({
      session_id: "session/one", topic: "<img src=x onerror=alert(1)>", status: "RESOLVED",
      outcome: "SUPPORTED_PROPOSAL", authority_effect: "None", context_digest: "context",
      context: { council_id: "Council", motion_id: "motion", motion_revision: 1,
        motion_digest: "motion-digest", seats: [{ seat_id: "A", weight: [1, 2], role: "VOTER" }] },
      ballots: [{ seat_id: "A", principal_id: "operator", choice: "AYE" }],
      decree: { text: "<script>bad()</script>", receipt_digest: "receipt" },
      observations: {
        woland_interjections: [{ proposition: "<img src=x onerror=bad()>", satire_notes: "Dissent" }],
        yeshua_proclamations: ["An ethical concern"], divine_revelations: ["Supplied attribution"],
        anomalon_postcards: [{ text: "A postcard", coordinates: "Boundary A" }],
      },
    }) };
  });
  await ui.submit();
  assert.equal(requests, 1);
  assert.match(ui.get("decision-record").textContent, /<script>bad\(\)<\/script>/);
  assert.match(ui.get("decision-record").textContent, /A: 1\/2/);
  assert.match(ui.get("decision-record").textContent, /participation and origin unverified/);
  assert.match(ui.get("decision-record").textContent, /outside the decision receipt/);
  assert.match(ui.get("decision-record").textContent, /<img src=x onerror=bad\(\)>/);
  assert.match(ui.get("decision-record").textContent, /Dissent/);
  assert.match(ui.get("decision-record").textContent, /An ethical concern/);
  assert.match(ui.get("decision-record").textContent, /Supplied attribution/);
  assert.match(ui.get("decision-record").textContent, /Coordinates: Boundary A/);
  assert.equal(ui.get("decision-open").disabled, false);
});

test("fixture form binds the loaded active session", async () => {
  const record = fixtureMeeting();
  const ui = view(async () => response(200, record));
  await ui.runFixture();
  await ui.submit();
  assert.equal(ui.get("fixture-form").hidden, false);
  assert.equal(ui.get("fixture-run").disabled, false);
});

const FIXTURE_EVIDENCE = "  <script>suppliedEvidence()</script>\nλ / café / cafe\u0301  \n";
const FIXTURE_NOVELLA = "  <img src=x onerror=novella()>\r\nScripted λ / café / cafe\u0301\nFINAL NOVELLA TAIL  ";

function fixtureMeeting(changes = {}) {
  return { ...storedMeeting(), storage_revision: 4, context_digest: "a".repeat(64),
    fixture_observations: [], ...changes };
}

function fixtureBody(record, changes = {}) {
  return { context_digest: record.context_digest, expected_storage_revision: record.storage_revision,
    request_id: "fixture-once", evidence_text: FIXTURE_EVIDENCE, ...changes };
}

function fixtureEntry(body = fixtureBody(fixtureMeeting())) {
  return { sequence: 1, command: { ...body }, command_digest: "1".repeat(64), input_json: "{}",
    input_digest: "2".repeat(64), record_digest: "3".repeat(64),
    result: { task_key: "council-fixture-scripted", receipt_id: `sha256:${"4".repeat(64)}`,
      native_binary_sha256: "5".repeat(64), status: "BOUNDED_RESIDUAL", disposition: "HOLD",
      routing_terminal: "Repair", raw_result_json: "{}", artifacts: [{ name: "novella.md",
        content_b64: Buffer.from(FIXTURE_NOVELLA, "utf8").toString("base64"), sha256: "6".repeat(64) }] } };
}

function fixtureSuccess(record, body = fixtureBody(record), changes = {}) {
  return { ...record, storage_revision: record.storage_revision + 1,
    fixture_observations: [...record.fixture_observations, fixtureEntry(body)], ...changes };
}

function fillFixture(ui, token = "fresh-fixture-token") {
  ui.get("fixture-token").value = token;
  ui.get("fixture-request-id").value = "fixture-once";
  ui.get("fixture-evidence").value = FIXTURE_EVIDENCE;
}

test("fixture eligibility is bound to safe loaded context revision history and exact motion", async () => {
  const eligible = [fixtureMeeting(), fixtureMeeting({ status: "DELIBERATING", outcome: "REJECTED" })];
  const invalid = [
    { status: "RESOLVED" }, { status: "VETOED" }, { status: "REJECTED" }, { status: "CLOSED_NO_QUORUM" },
    { motion_text: null }, { motion_text: "" }, { storage_revision: 0 }, { storage_revision: -1 },
    { storage_revision: 1.5 }, { storage_revision: "4" }, { storage_revision: true },
    { storage_revision: Number.MAX_SAFE_INTEGER + 1 }, { context_digest: "A".repeat(64) },
    { context_digest: "a".repeat(63) }, { fixture_observations: undefined },
    { fixture_observations: null }, { fixture_observations: {} },
    { fixture_observations: Array.from({ length: 8 }, () => fixtureEntry()) },
  ].map(changes => fixtureMeeting(changes));
  for (const [index, record] of [...eligible, ...invalid].entries()) {
    let posts = 0;
    const ui = view(async (url, options) => {
      if (options.method) posts++;
      return response(200, record);
    });
    assert.equal(ui.get("fixture-form").hidden, true);
    await ui.submit();
    assert.equal(ui.get("fixture-run").disabled, index >= eligible.length, JSON.stringify(record));
    if (index >= eligible.length) {
      fillFixture(ui);
      await ui.runFixture();
      assert.equal(posts, 0);
    }
  }
});

test("fixture submits only the exact loaded four fields once and clears the fresh token", async () => {
  const record = fixtureMeeting({ session_id: "legal/../fixture" });
  const waiting = deferred();
  let posts = 0;
  const ui = view(async (url, options) => {
    if (!options.method) return response(200, record);
    posts++;
    assert.equal(url, "/api/councils/meetings/fixture-observations?session_id=legal%2F..%2Ffixture");
    assertSafeTransport(options, "fresh-fixture-token");
    assert.equal(options.method, "POST");
    assert.equal(options.headers["Content-Type"], "application/json");
    assert.deepEqual(JSON.parse(options.body), fixtureBody(record));
    assert.equal(ui.get("fixture-token").value, "");
    assert.equal(ui.get("fixture-run").disabled, true);
    return waiting.promise;
  });
  await ui.submit();
  assert.ok(ui.get("fixture-target").textContent.includes(record.session_id));
  assert.ok(ui.get("fixture-target").textContent.includes(EXACT_MOTION));
  fillFixture(ui);
  const pending = ui.runFixture();
  await ui.runFixture();
  assert.equal(posts, 1);
  waiting.resolve(response(200, fixtureSuccess(record)));
  await pending;
  assert.equal(ui.get("decision-record").textContent, decisionText(fixtureSuccess(record)));
  assert.equal(ui.get("fixture-request-id").readOnly, false);
  assert.equal(ui.get("fixture-evidence").readOnly, false);
});

test("fixture evidence validates exact UTF8 bytes without replacement or trimming", async () => {
  const record = fixtureMeeting();
  const bodies = [];
  const ui = view(async (url, options) => {
    if (!options.method) return response(200, record);
    const body = JSON.parse(options.body);
    bodies.push(body);
    return response(200, fixtureSuccess(record, body));
  });
  await ui.submit();
  for (const invalid of ["é".repeat(32769), "a\ud800b", "a\udc00b"]) {
    fillFixture(ui);
    ui.get("fixture-evidence").value = invalid;
    await ui.runFixture();
    assert.equal(ui.get("fixture-token").value, "");
    assert.equal(bodies.length, 0);
  }
  for (const valid of ["é".repeat(32768), "", "  😀\n "]) {
    await ui.submit();
    fillFixture(ui);
    ui.get("fixture-evidence").value = valid;
    await ui.runFixture();
    assert.equal(bodies.at(-1).evidence_text, valid);
  }
});

for (const failure of ["network", "503", "409", "json"]) {
  test(`uncertain fixture ${failure} pins exact body despite script-edited controls`, async () => {
    const record = fixtureMeeting();
    const bodies = [];
    const ui = view(async (url, options) => {
      if (!options.method) return response(200, record);
      bodies.push(options.body);
      assert.equal(options.headers.Authorization, `Bearer fixture-token-${bodies.length}`);
      if (bodies.length === 1) {
        if (failure === "network") throw new Error("private runner diagnostic");
        if (failure === "json") return { ok: true, status: 200, json: async () => { throw new Error("private parse detail"); } };
        return { ok: false, status: Number(failure), json: () => assert.fail("Raw refusal exposed") };
      }
      return response(200, fixtureSuccess(record, fixtureBody(record), { status: "RESOLVED", storage_revision: 19 }));
    });
    await ui.submit();
    fillFixture(ui, "fixture-token-1");
    await ui.runFixture();
    assert.equal(bodies.length, 1);
    assert.equal(ui.get("fixture-token").value, "");
    assert.equal(ui.get("fixture-request-id").readOnly, true);
    assert.equal(ui.get("fixture-evidence").readOnly, true);
    assert.doesNotMatch(ui.get("fixture-message").textContent, /private runner|private parse/);
    ui.get("fixture-request-id").value = "script-changed-key";
    ui.get("fixture-evidence").value = "script-changed-evidence";
    await ui.runFixture();
    assert.equal(bodies.length, 1, "A retry needs a fresh credential");
    ui.get("fixture-token").value = "fixture-token-2";
    await ui.runFixture();
    assert.equal(bodies.length, 2);
    assert.equal(bodies[1], bodies[0]);
    assert.equal(ui.get("fixture-form").hidden, true);
    assert.match(ui.get("decision-record").textContent, /Status: RESOLVED/);
  });
}

for (const mismatch of ["session", "context", "missing", "duplicate", "key", "evidence", "revision", "command-context", "201"]) {
  test(`fixture success with mismatched ${mismatch} is not confirmed`, async () => {
    const record = fixtureMeeting();
    const returned = fixtureSuccess(record);
    if (mismatch === "session") returned.session_id = "foreign";
    if (mismatch === "context") returned.context_digest = "b".repeat(64);
    if (mismatch === "missing") returned.fixture_observations = [];
    if (mismatch === "duplicate") returned.fixture_observations.push(fixtureEntry());
    const changes = { key: ["request_id", "foreign"], evidence: ["evidence_text", "altered"],
      revision: ["expected_storage_revision", "4"], "command-context": ["context_digest", "b".repeat(64)] };
    if (changes[mismatch]) returned.fixture_observations[0].command[changes[mismatch][0]] = changes[mismatch][1];
    let posts = 0;
    const ui = view(async (url, options) => {
      if (!options.method) return response(200, record);
      posts++;
      return response(mismatch === "201" ? 201 : 200, returned);
    });
    await ui.submit();
    fillFixture(ui);
    await ui.runFixture();
    assert.equal(posts, 1);
    assert.doesNotMatch(ui.get("decision-record").textContent, /FINAL NOVELLA TAIL/);
    assert.equal(ui.get("fixture-request-id").readOnly, true);
    assert.equal(ui.get("fixture-evidence").readOnly, true);
    assert.match(ui.get("fixture-message").textContent, /not.*confirmed|could not.*confirm/i);
  });
}

test("fixture history renders scripted provenance hashes and raw novella only as literal text", async () => {
  const record = fixtureSuccess(fixtureMeeting());
  const before = structuredClone(record);
  const ui = view(async () => response(200, record));
  await ui.submit();
  const text = ui.get("decision-record").textContent;
  assert.ok(text.includes(FIXTURE_NOVELLA));
  assert.match(text, /scripted/i);
  assert.match(text, /(?:outside|separate from).*decision receipt/i);
  assert.match(text, /no.*votes|do not.*votes/i);
  assert.match(text, /no.*authority|do not.*authoriz|AuthorityEffect: None/i);
  for (const digest of [record.fixture_observations[0].result.receipt_id, "2".repeat(64), "3".repeat(64), "5".repeat(64)]) {
    assert.ok(text.includes(digest));
  }
  assert.deepEqual(record, before);
});

test("missing fixture history is unknown while an empty history has no retained fixtures", () => {
  const missing = decisionText(storedMeeting());
  const empty = decisionText(fixtureMeeting());
  assert.match(missing, /fixture.*unknown|fixture.*unavailable/i);
  assert.doesNotMatch(missing, /No fixture observations|No retained fixtures/i);
  assert.match(empty, /No fixture observations|No retained fixtures/i);
});

test("fixture readback preserves raw appeal input JSON without rounding signed integers", async () => {
  const record = fixtureSuccess(fixtureMeeting());
  const raw = '{"schema":"oegov-fixture-input-v3","appeal_link":{"source":{"storage_revision":9007199254740993,"dissent":"<img src=x onerror=bad()> λ\\r\\n"}}}';
  record.fixture_observations[0].input_json = raw;
  const ui = view(async () => response(200, record)); await ui.submit();
  const text = ui.get("decision-record").textContent;
  assert.ok(text.includes(raw));
  assert.match(text, /declares appeal provenance/i);
  assert.doesNotMatch(text, /9007199254740992/);
});

for (const schema of ["oegov-fixture-input-v1", "oegov-fixture-input-v2", "unknown"]) {
  test(`historical fixture appeal coverage stays explicit for ${schema}`, () => {
    const record = fixtureSuccess(fixtureMeeting());
    const raw = JSON.stringify({ schema, context: { appeal_binding: "f".repeat(64) } });
    record.fixture_observations[0].input_json = raw;
    const text = decisionText(record);
    assert.ok(text.includes(raw));
    assert.doesNotMatch(text, /declares appeal provenance/i);
    assert.match(text, schema === "unknown" ? /coverage: unknown/i : /did not capture appeal provenance/i);
  });
}

for (const content of ["%%%", "a", Buffer.from([0xff]).toString("base64"), null]) {
  test(`invalid fixture novella text is explicitly unavailable (${content})`, () => {
    const record = fixtureSuccess(fixtureMeeting());
    record.fixture_observations[0].result.artifacts[0].content_b64 = content;
    const text = decisionText(record);
    assert.match(text, /novella.*unavailable|raw.*text.*unavailable/i);
    assert.doesNotMatch(text, /FINAL NOVELLA TAIL|\ufffd/);
    assert.ok(text.includes(record.fixture_observations[0].result.receipt_id));
  });
}

for (const later of ["read", "create"]) {
  for (const delayed of ["response", "json"]) {
    test(`newer ${later} wins over fixture with a delayed ${delayed}`, async () => {
      const entered = deferred();
      const release = deferred();
      const original = fixtureMeeting({ session_id: "old/session" });
      const newer = fixtureMeeting({ session_id: "new/session", context_digest: "b".repeat(64), topic: "Newer display" });
      let reads = 0;
      const ui = view(async (url, options) => {
        if (url.endsWith("/profiles")) return response(200, { profiles: [PROFILE] });
        if (url.includes("/configured")) return response(201, newer);
        if (!options.method) return response(200, ++reads === 1 ? original : newer);
        assert.ok(url.includes("/fixture-observations?"));
        if (delayed === "response") {
          entered.resolve();
          await release.promise;
          return response(200, fixtureSuccess(original));
        }
        return { ok: true, status: 200, json: async () => {
          entered.resolve();
          await release.promise;
          return fixtureSuccess(original);
        } };
      }, true);
      await ui.load();
      ui.choose(PROFILE.profile_id);
      await ui.submit();
      fillFixture(ui);
      const pending = ui.runFixture();
      await entered.promise;
      if (later === "create") {
        fillMeeting(ui);
        await ui.create();
      } else {
        ui.get("decision-token").value = "fresh-read-token";
        ui.get("decision-session").value = newer.session_id;
        await ui.submit();
      }
      const message = ui.get("decision-message").textContent;
      const target = ui.get("fixture-target").textContent;
      release.resolve();
      await pending;
      assert.equal(ui.get("decision-record").textContent, decisionText(newer));
      assert.equal(ui.get("decision-message").textContent, message);
      assert.equal(ui.get("fixture-target").textContent, target);
      assert.ok(target.includes(newer.session_id));
      assert.equal(ui.get("fixture-message").textContent, "");
      assert.equal(ui.get("fixture-run").disabled, false);
      assert.equal(ui.get("fixture-request-id").readOnly, false);
      assert.equal(ui.get("fixture-evidence").value, "");
    });
  }
}

for (const delayed of ["response", "json"]) {
  test(`a newer close remains visible after stale fixture ${delayed}`, async () => {
    const entered = deferred();
    const release = deferred();
    const original = fixtureMeeting();
    const closed = noQuorumClosed(original);
    const ui = view(async (url, options) => {
      if (!options.method) return response(200, original);
      if (url.includes("/no-quorum?")) return response(200, closed);
      if (delayed === "response") {
        entered.resolve();
        await release.promise;
        return response(200, fixtureSuccess(original));
      }
      return { ok: true, status: 200, json: async () => {
        entered.resolve();
        await release.promise;
        return fixtureSuccess(original);
      } };
    });
    await ui.submit();
    fillFixture(ui);
    const pending = ui.runFixture();
    await entered.promise;
    // Mutation forms intentionally hide during execution; explicitly reopen to close.
    ui.get("decision-token").value = "reopen-before-close";
    await ui.submit();
    ui.get("no-quorum-token").value = "fresh-close-token";
    ui.get("no-quorum-request-id").value = "newer-close";
    await ui.closeNoQuorum();
    const message = ui.get("decision-message").textContent;
    release.resolve();
    await pending;
    assert.equal(ui.get("decision-record").textContent, decisionText(closed));
    assert.equal(ui.get("decision-message").textContent, message);
    assert.equal(ui.get("fixture-form").hidden, true);
    assert.equal(ui.get("fixture-message").textContent, "");
  });
}

test("a failed newer read clears the uncertain fixture target and pinned body", async () => {
  let reads = 0;
  let posts = 0;
  const ui = view(async (url, options) => {
    if (options.method) { posts++; return response(503, {}); }
    return ++reads === 1 ? response(200, fixtureMeeting()) : response(404, {});
  });
  await ui.submit();
  fillFixture(ui);
  await ui.runFixture();
  ui.get("decision-token").value = "new-read-token";
  await ui.submit();
  assert.equal(ui.get("fixture-form").hidden, true);
  assert.equal(ui.get("fixture-target").textContent, "");
  assert.equal(ui.get("fixture-evidence").readOnly, false);
  fillFixture(ui);
  await ui.runFixture();
  assert.equal(posts, 1);
});

test("fixture HTML control IDs and hidden CSS rule match the bound form", () => {
  const { readFileSync } = require("node:fs");
  const { join } = require("node:path");
  const html = readFileSync(join(__dirname, "../../frontend/web_ui/decisions.html"), "utf8");
  const css = readFileSync(join(__dirname, "../../frontend/web_ui/style.css"), "utf8");
  for (const suffix of ["form", "token", "request-id", "evidence", "run", "target", "message",
    "evidence-file", "file-message"]) {
    assert.equal((html.match(new RegExp(`id="fixture-${suffix}"`, "g")) || []).length, 1);
  }
  const form = html.match(/<form\b[^>]*id="fixture-form"[^>]*>/)[0];
  assert.match(form, /\bhidden\b/);
  assert.match(css, /#fixture-form\[hidden\][^{]*\{[^}]*display\s*:\s*none\b/);
});

function evidenceFile(text) {
  const bytes = new TextEncoder().encode(text);
  return { size: bytes.byteLength, arrayBuffer: async () => bytes.buffer };
}

test("fixture file bytes preserve BOM CRLF and CR despite normalized textarea preview", async () => {
  const record = fixtureMeeting();
  const exact = "\uFEFF  <script>fileEvidence()</script>\r\nλ\rfinal spaces  \n";
  const bodies = [];
  const ui = view(async (url, options) => {
    if (!options.method) return response(200, record);
    const body = JSON.parse(options.body);
    bodies.push(body);
    return response(200, fixtureSuccess(record, body));
  });
  await ui.submit();
  fillFixture(ui);
  ui.get("fixture-evidence").value = exact; // Model a normalized preview of the same file content.
  await ui.importFixture(evidenceFile(exact));
  assert.equal(bodies.length, 0, "File selection never submits automatically");
  assert.equal(ui.get("fixture-evidence").value, exact.replace(/\r\n?/g, "\n"));
  assert.notEqual(ui.get("fixture-evidence").value, exact);
  await ui.runFixture();
  assert.deepEqual(bodies, [fixtureBody(record, { evidence_text: exact })]);
});

for (const invalid of ["oversize", "invalid-utf8", "read-failure"]) {
  test(`fixture ${invalid} file blocks transport until selection is explicitly cleared`, async () => {
    let posts = 0;
    const record = fixtureMeeting();
    const ui = view(async (url, options) => {
      if (!options.method) return response(200, record);
      posts++;
      return response(200, fixtureSuccess(record, JSON.parse(options.body)));
    });
    await ui.submit();
    fillFixture(ui);
    const file = invalid === "oversize" ? { size: 65537, arrayBuffer: () => assert.fail("Oversized file was read") }
      : invalid === "invalid-utf8" ? { size: 1, arrayBuffer: async () => new Uint8Array([0xff]).buffer }
      : { size: 8, arrayBuffer: async () => { throw new Error("private file error"); } };
    await ui.importFixture(file);
    assert.equal(ui.get("fixture-run").disabled, true);
    assert.doesNotMatch(ui.get("fixture-file-message").textContent, /private file error/);
    ui.get("fixture-evidence").value = "Do not silently fall back to this preview";
    await ui.runFixture();
    assert.equal(posts, 0);
    await ui.importFixture(null);
    fillFixture(ui);
    await ui.runFixture();
    assert.equal(posts, 1);
  });
}

test("uncertain fixture retry pins imported bytes and disables file replacement", async () => {
  const exact = "\uFEFFline one\r\nline two\r";
  const record = fixtureMeeting();
  const bodies = [];
  const ui = view(async (url, options) => {
    if (!options.method) return response(200, record);
    const body = JSON.parse(options.body);
    bodies.push(body);
    if (bodies.length === 1) throw new Error("uncertain transport");
    return response(200, fixtureSuccess(record, body));
  });
  await ui.submit();
  fillFixture(ui);
  await ui.importFixture(evidenceFile(exact));
  await ui.runFixture();
  assert.equal(ui.get("fixture-evidence-file").disabled, true);
  await ui.importFixture(evidenceFile("different selected file"));
  ui.get("fixture-evidence").value = "different preview";
  ui.get("fixture-token").value = "fresh-retry-token";
  await ui.runFixture();
  assert.deepEqual(bodies, [fixtureBody(record, { evidence_text: exact }), fixtureBody(record, { evidence_text: exact })]);
});

for (const later of ["read", "clear", "file"]) {
  test(`late evidence file completion cannot replace a newer ${later}`, async () => {
    const entered = deferred();
    const release = deferred();
    const record = fixtureMeeting();
    const newer = fixtureMeeting({ session_id: "newer/session", context_digest: "b".repeat(64) });
    let reads = 0;
    const bodies = [];
    const ui = view(async (url, options) => {
      if (!options.method) return response(200, ++reads === 1 ? record : newer);
      const body = JSON.parse(options.body);
      bodies.push(body);
      return response(200, fixtureSuccess(later === "read" ? newer : record, body));
    });
    await ui.submit();
    fillFixture(ui);
    const pending = ui.importFixture({ size: 14, arrayBuffer: async () => {
      entered.resolve();
      return release.promise;
    } });
    await entered.promise;
    assert.equal(ui.get("fixture-run").disabled, true);
    await ui.runFixture();
    assert.equal(bodies.length, 0);
    if (later === "read") {
      ui.get("decision-token").value = "new-read-token";
      ui.get("decision-session").value = newer.session_id;
      await ui.submit();
    } else {
      await ui.importFixture(later === "clear" ? null : evidenceFile("newer file\r\n"));
    }
    release.resolve(new TextEncoder().encode("stale old file").buffer);
    await pending;
    assert.equal(bodies.length, 0);
    const token = "after-file-token";
    ui.get("fixture-token").value = token;
    ui.get("fixture-request-id").value = "after-file";
    if (later !== "file") ui.get("fixture-evidence").value = "new typed evidence";
    await ui.runFixture();
    assert.equal(bodies.length, 1);
    assert.deepEqual(bodies[0], fixtureBody(later === "read" ? newer : record, {
      request_id: "after-file", evidence_text: later === "file" ? "newer file\r\n" : "new typed evidence",
    }));
  });
}

for (const status of [401, 403, 404, 409, 503]) {
  test(`refusal ${status} clears stale results without displaying server error content`, async () => {
    const ui = view(async () => ({ ok: false, status, json: () => assert.fail("Raw error read") }));
    ui.get("decision-record").textContent = "previous decision";
    await ui.submit();
    assert.equal(ui.get("decision-record").textContent, "");
    assert.equal(ui.get("decision-token").value, "");
    assert.equal(ui.get("decision-open").disabled, false);
    assert.notEqual(ui.get("decision-message").textContent, "Stored decision opened.");
  });
}

test("network failure clears the credential and allows retry", async () => {
  const ui = view(async () => { throw new Error("private transport details"); });
  await ui.submit();
  assert.equal(ui.get("decision-token").value, "");
  assert.equal(ui.get("decision-open").disabled, false);
  assert.doesNotMatch(ui.get("decision-message").textContent, /private transport/);
});

const PROFILE = {
  profile_id: "standard", council_id: "<img src=x onerror=bad()>", roster_revision: "roster-2",
  seats: [{ seat_id: "A", weight: [1, 2], role: "VOTER", recused: false }],
  contract_digest: "b".repeat(64), policy_id: "standard-proposal-v1", profile_digest: "a".repeat(64),
};
const EXACT_MOTION = "  Examine <script>bad()</script>\nwith λ and final spaces.  \n";

function storedMeeting(motion = EXACT_MOTION) {
  return {
    session_id: "new/session", topic: "A distinct topic", status: "CONVENED",
    outcome: "NO_QUORUM", authority_effect: "None", context_digest: "context",
    context: { council_id: PROFILE.council_id, motion_id: "motion-2", motion_revision: 2,
      motion_digest: "d".repeat(64), seats: PROFILE.seats },
    ballots: [], decree: null, motion_text: motion,
  };
}

function emptyObservations() {
  return { woland_interjections: [], yeshua_proclamations: [], divine_revelations: [], anomalon_postcards: [] };
}

function noQuorumClosed(record = storedMeeting()) {
  return { ...record, status: "CLOSED_NO_QUORUM", no_quorum_close: { receipt_digest: "8".repeat(64) } };
}

function resumptionSource() {
  const record = noQuorumClosed();
  return { ...record, session_id: "closed/source", context_digest: "f".repeat(64),
    context: { ...record.context, policy_id: PROFILE.policy_id, contract_digest: PROFILE.contract_digest } };
}

function resumptionBody(source) {
  return { session_id: "resumed/child", request_id: "resume-once", profile_id: PROFILE.profile_id,
    profile_digest: PROFILE.profile_digest, source_context_digest: source.context_digest,
    source_receipt_digest: source.no_quorum_close.receipt_digest };
}

function resumedChild(source, body = resumptionBody(source)) {
  return { ...storedMeeting(), session_id: body.session_id, context_digest: "c".repeat(64),
    context: { ...source.context, motion_revision: source.context.motion_revision + 1 },
    resumption_link: { source_session_id: source.session_id, source_context_digest: body.source_context_digest,
      source_receipt_digest: body.source_receipt_digest, profile_id: body.profile_id,
      profile_digest: body.profile_digest, child_context_digest: "c".repeat(64),
      request_id: body.request_id, command_digest: "9".repeat(64) } };
}

async function prepareResumption(ui) {
  await ui.load();
  ui.choose(PROFILE.profile_id);
  await ui.submit();
  ui.get("resume-token").value = "fresh-resume-token";
  ui.get("resume-session").value = "resumed/child";
  ui.get("resume-request-id").value = "resume-once";
}

test("resumed child displays its source link outside the decision receipt as literal text", () => {
  const source = { ...resumptionSource(), session_id: "<script>source()</script>" };
  const text = decisionText(resumedChild(source));
  assert.ok(text.includes(`Resumed from session: ${source.session_id}`));
  assert.ok(text.includes(`Source closure receipt: ${source.no_quorum_close.receipt_digest}`));
  assert.match(text, /The resumption link is outside this decision receipt\./);
  assert.match(text, /This separate meeting requires fresh voting grants\./);
  assert.ok(text.includes(EXACT_MOTION));
  assert.doesNotMatch(decisionText(storedMeeting()), /Resumed from session:/);
});

test("resumption requires a closed source, known motion and a compatible selected host profile", async () => {
  const source = resumptionSource();
  let record = source;
  let posts = 0;
  const incompatible = { ...PROFILE, profile_id: "other-council", council_id: "Another council" };
  const ui = view(async (url, options) => {
    if (options.method) posts++;
    return url.endsWith("/profiles") ? response(200, { profiles: [PROFILE, incompatible] }) : response(200, record);
  }, true);
  assert.equal(ui.get("resume-form").hidden, true);
  await ui.resume();
  await ui.submit();
  assert.equal(ui.get("resume-form").hidden, false);
  assert.equal(ui.get("resume-create").disabled, true);
  await ui.resume();
  await ui.load();
  ui.choose("other-council");
  assert.equal(ui.get("resume-create").disabled, true);
  ui.choose(PROFILE.profile_id);
  assert.equal(ui.get("resume-create").disabled, false);
  for (const ineligible of [storedMeeting(), { ...source, motion_text: null },
    { ...source, status: "REJECTED" }, { ...source, no_quorum_close: null }]) {
    record = ineligible;
    await ui.submit();
    assert.equal(ui.get("resume-form").hidden, true);
    await ui.resume();
  }
  assert.equal(posts, 0);
});

test("resumption sends only bound source, child, key and host profile with a fresh cleared credential", async () => {
  const source = resumptionSource();
  const child = resumedChild(source);
  const pendingResponse = deferred();
  let posts = 0;
  const ui = view(async (url, options) => {
    if (url.endsWith("/profiles")) return response(200, { profiles: [PROFILE] });
    if (!options.method) return response(200, source);
    posts++;
    assert.equal(url, "/api/councils/meetings/resume?session_id=closed%2Fsource");
    assertSafeTransport(options, "fresh-resume-token");
    assert.equal(options.method, "POST");
    assert.equal(options.headers["Content-Type"], "application/json");
    assert.deepEqual(JSON.parse(options.body), resumptionBody(source));
    assert.equal(ui.get("resume-token").value, "");
    return pendingResponse.promise;
  }, true);
  await prepareResumption(ui);
  const pending = ui.resume();
  await ui.resume();
  assert.equal(posts, 1);
  pendingResponse.resolve(response(201, child));
  await pending;
  assert.equal(ui.get("decision-record").textContent, decisionText(child));
  assert.equal(ui.get("decision-session").value, "resumed/child");
  assert.equal(ui.get("resume-form").hidden, true);
  assert.match(ui.get("decision-message").textContent, /fresh voting grants/);
  assert.equal(source.status, "CLOSED_NO_QUORUM");
});

for (const profileChange of ["selection", "removed catalog"]) {
  test(`uncertain resumption retries its original exact body after ${profileChange} changes`, async () => {
    const source = resumptionSource();
    const other = { ...PROFILE, profile_id: "new-roster", profile_digest: "b".repeat(64) };
    const bodies = [];
    let catalog = [PROFILE, other];
    const ui = view(async (url, options) => {
      if (url.endsWith("/profiles")) return response(200, { profiles: catalog });
      if (!options.method) return response(200, source);
      bodies.push(options.body);
      if (bodies.length === 1) throw new Error("private response-loss detail");
      return response(201, { ...resumedChild(source), status: "DELIBERATING", outcome: "SUPPORTED_PROPOSAL",
        ballots: [{ seat_id: "A", principal_id: "new-grant-holder", choice: "AYE" }] });
    }, true);
    await prepareResumption(ui);
    await ui.resume();
    assert.equal(bodies.length, 1);
    assert.equal(ui.get("resume-token").value, "");
    assert.equal(ui.get("resume-session").readOnly, true);
    assert.equal(ui.get("resume-request-id").readOnly, true);
    assert.match(ui.get("resume-message").textContent, /original child ID, request ID and profile/);
    assert.doesNotMatch(ui.get("resume-message").textContent, /private response/);
    if (profileChange === "selection") ui.choose(other.profile_id);
    else { catalog = []; await ui.load(); }
    assert.equal(ui.get("resume-create").disabled, false);
    assert.match(ui.get("resume-target").textContent, /Bound profile: standard/);
    ui.get("resume-token").value = "retry-token";
    await ui.resume();
    assert.equal(bodies.length, 2);
    assert.equal(bodies[0], bodies[1]);
    assert.match(ui.get("decision-record").textContent, /Status: DELIBERATING/);
    assert.match(ui.get("decision-record").textContent, /new-grant-holder/);
  });
}

for (const delayed of ["response", "json"]) {
  test(`newer display wins over resumption with a delayed ${delayed}`, async () => {
    const source = resumptionSource();
    const entered = deferred();
    const release = deferred();
    const newer = { ...storedMeeting("Another exact motion"), session_id: "other/session" };
    let reads = 0;
    const ui = view(async (url, options) => {
      if (url.endsWith("/profiles")) return response(200, { profiles: [PROFILE] });
      if (!options.method) return response(200, ++reads === 1 ? source : newer);
      if (delayed === "response") {
        entered.resolve();
        await release.promise;
        return response(201, resumedChild(source));
      }
      return { ok: true, status: 201, json: async () => {
        entered.resolve();
        await release.promise;
        return resumedChild(source);
      } };
    }, true);
    await prepareResumption(ui);
    const pending = ui.resume();
    await entered.promise;
    ui.get("decision-session").value = "other/session";
    await ui.submit();
    release.resolve();
    await pending;
    assert.equal(ui.get("decision-record").textContent, decisionText(newer));
    assert.equal(ui.get("decision-session").value, "other/session");
    assert.equal(ui.get("resume-form").hidden, true);
    assert.equal(ui.get("no-quorum-close").disabled, false);
  });
}

test("terminal no-quorum closure preserves the unfinished motion and is distinct from an active tally", () => {
  const record = storedMeeting();
  record.no_quorum_close = { receipt_digest: "uncommitted" };
  assert.doesNotMatch(decisionText(record), /Closed without a decision|Decision receipt: uncommitted/);
  const text = decisionText(noQuorumClosed(record));
  assert.match(text, /Closed without a decision: ballot quorum was not reached\./);
  assert.match(text, /The motion remains unfinished\. Attendance reports do not determine ballot quorum\./);
  assert.ok(text.includes(EXACT_MOTION));
  assert.ok(text.includes(`Closure receipt: ${"8".repeat(64)}`));
  assert.doesNotMatch(text, /No finalized proposal|Proposal rejected|Finalized proposal:/);
});

test("only a loaded active no-quorum record with exact motion enables closure", async () => {
  const records = [storedMeeting(), { ...storedMeeting(), status: "DELIBERATING" },
    storedMeeting(null), { ...storedMeeting(), outcome: "SUPPORTED_PROPOSAL" },
    { ...storedMeeting(), outcome: "REJECTED" },
    ...["RESOLVED", "VETOED", "REJECTED", "CLOSED_NO_QUORUM"].map(status => ({ ...storedMeeting(), status }))];
  for (const [index, record] of records.entries()) {
    let calls = 0;
    const ui = view(async () => { calls++; return response(200, record); });
    assert.equal(ui.get("no-quorum-form").hidden, true);
    assert.equal(ui.get("no-quorum-close").disabled, true);
    await ui.closeNoQuorum();
    assert.equal(calls, 0);
    await ui.submit();
    assert.equal(ui.get("no-quorum-form").hidden, index >= 2);
    assert.equal(ui.get("no-quorum-close").disabled, index >= 2);
    if (index >= 2) {
      await ui.closeNoQuorum();
      assert.equal(calls, 1, "Ineligible records cannot dispatch a closure");
    }
  }
});

test("no-quorum form posts exact loaded bindings once with a fresh cleared credential", async () => {
  const record = storedMeeting();
  const closed = noQuorumClosed(record);
  const waiting = deferred();
  const calls = [];
  const ui = view(async (url, options) => {
    calls.push({ url, options });
    if (calls.length === 1) return response(200, record);
    assert.equal(url, "/api/councils/meetings/no-quorum?session_id=new%2Fsession");
    assertSafeTransport(options, "fresh-close-token");
    assert.equal(ui.get("no-quorum-token").value, "");
    assert.equal(ui.get("no-quorum-close").disabled, true);
    assert.equal(options.method, "POST");
    assert.equal(options.headers["Content-Type"], "application/json");
    assert.deepEqual(JSON.parse(options.body), {
      context_digest: record.context_digest, motion_text: EXACT_MOTION, request_id: "close-once",
    });
    return waiting.promise;
  });
  await ui.submit();
  assert.ok(ui.get("no-quorum-target").textContent.includes(record.session_id));
  assert.ok(ui.get("no-quorum-target").textContent.includes(EXACT_MOTION));
  ui.get("no-quorum-token").value = "fresh-close-token";
  ui.get("no-quorum-request-id").value = "close-once";
  const pending = ui.closeNoQuorum();
  await ui.closeNoQuorum();
  assert.equal(calls.length, 2);
  waiting.resolve(response(200, closed));
  await pending;
  assert.equal(ui.get("decision-record").textContent, decisionText(closed));
  assert.equal(ui.get("no-quorum-form").hidden, true);
  assert.equal(ui.get("no-quorum-close").disabled, true);
  assert.equal(ui.get("no-quorum-request-id").value, "close-once");
  assert.match(ui.get("decision-message").textContent, /Closed without a decision/);
});

test("uncertain closure retains its exact key for explicit retry without automatic POST", async () => {
  const bodies = [];
  let calls = 0;
  const record = storedMeeting();
  const ui = view(async (url, options) => {
    if (++calls === 1) return response(200, record);
    bodies.push(options.body);
    assert.equal(options.headers.Authorization, `Bearer token-${calls}`);
    if (calls === 2) throw new Error("private transport detail");
    return response(200, noQuorumClosed(record));
  });
  await ui.submit();
  ui.get("no-quorum-request-id").value = "retained-key";
  ui.get("no-quorum-token").value = "token-2";
  await ui.closeNoQuorum();
  assert.equal(calls, 2);
  assert.equal(ui.get("no-quorum-form").hidden, false);
  assert.equal(ui.get("no-quorum-close").disabled, false);
  assert.equal(ui.get("no-quorum-token").value, "");
  assert.equal(ui.get("no-quorum-request-id").value, "retained-key");
  assert.match(ui.get("no-quorum-message").textContent, /Open this session.*same request ID/);
  assert.doesNotMatch(ui.get("no-quorum-message").textContent, /private transport/);
  ui.get("no-quorum-token").value = "token-3";
  await ui.closeNoQuorum();
  assert.equal(calls, 3);
  assert.equal(bodies[0], bodies[1]);
});

for (const status of [403, 409]) {
  test(`closure refusal ${status} clears credentials and never displays server details`, async () => {
    let calls = 0;
    const ui = view(async () => ++calls === 1 ? response(200, storedMeeting()) : {
      ok: false, status, json: () => assert.fail("Raw closure refusal must not be displayed"),
    });
    await ui.submit();
    ui.get("no-quorum-token").value = "close-token";
    ui.get("no-quorum-request-id").value = "refused-key";
    await ui.closeNoQuorum();
    assert.equal(calls, 2);
    assert.equal(ui.get("no-quorum-token").value, "");
    assert.equal(ui.get("no-quorum-request-id").value, "refused-key");
    assert.match(ui.get("no-quorum-message").textContent, /refused|Open/);
    assert.doesNotMatch(ui.get("decision-record").textContent, /Closed without a decision/);
  });
}

for (const delayed of ["response", "json"]) {
  test(`newer read wins over an earlier close with a delayed ${delayed}`, async () => {
    const entered = deferred();
    const release = deferred();
    const original = storedMeeting();
    const newer = { ...storedMeeting("A newer motion"), session_id: "other/session", context_digest: "other-context" };
    let reads = 0;
    const ui = view(async url => {
      if (!url.includes("/no-quorum?")) return response(200, ++reads === 1 ? original : newer);
      if (delayed === "response") {
        entered.resolve();
        await release.promise;
        return response(200, noQuorumClosed(original));
      }
      return { ok: true, status: 200, json: async () => {
        entered.resolve();
        await release.promise;
        return noQuorumClosed(original);
      } };
    });
    await ui.submit();
    ui.get("no-quorum-token").value = "old-close-token";
    ui.get("no-quorum-request-id").value = "old-key";
    const pending = ui.closeNoQuorum();
    await entered.promise;
    ui.get("decision-session").value = "other/session";
    await ui.submit();
    assert.equal(ui.get("no-quorum-request-id").value, "");
    release.resolve();
    await pending;
    assert.equal(ui.get("decision-record").textContent, decisionText(newer));
    assert.equal(ui.get("decision-message").textContent, "Stored decision opened.");
    assert.ok(ui.get("no-quorum-target").textContent.includes("other/session"));
    assert.equal(ui.get("no-quorum-close").disabled, false);
  });
}

test("a new failed read invalidates the old closure target", async () => {
  let calls = 0;
  const ui = view(async () => ++calls === 1 ? response(200, storedMeeting()) : response(404, {}));
  await ui.submit();
  ui.get("no-quorum-token").value = "unused-close-token";
  ui.get("decision-session").value = "missing";
  await ui.submit();
  assert.equal(ui.get("no-quorum-token").value, "");
  assert.equal(ui.get("no-quorum-form").hidden, true);
  await ui.closeNoQuorum();
  assert.equal(calls, 2);
});

for (const attendance of [undefined, null]) {
  test(`missing attendance stays unknown despite ballots and frozen seats (${attendance})`, async () => {
    const record = storedMeeting();
    record.attendance = attendance;
    record.ballots = [{ seat_id: "A", principal_id: "operator-a", choice: "AYE" }];
    const ui = view(async () => response(200, record));
    await ui.submit();
    const text = ui.get("decision-record").textContent;
    assert.match(text, /Attendance: unknown; no attendance report data in this response\./);
    assert.match(text, /A: AYE \(operator-a\)/);
    assert.doesNotMatch(text, /Seat A:|Reported attendance|PRESENT|ABSENT/);
  });
}

test("unreported attendance shows unknown for seats and every invited report subject", async () => {
  const record = storedMeeting();
  const guests = ["blackrod", "woland-retinue", "yeshua-ha-notsri", "god-open-invitation"];
  record.attendance = { provenance: "OPERATOR_REPORTED", identity_verification: "UNVERIFIED", entries: [],
    current: [{ target_type: "SEAT", target_id: "A", presence: "UNKNOWN", report_sequence: null, note: null },
      ...guests.map(target_id => ({ target_type: "INVITED_GUEST", target_id,
        presence: "UNKNOWN", report_sequence: null, note: null }))] };
  const ui = view(async () => response(200, record));
  await ui.submit();
  const text = ui.get("decision-record").textContent;
  assert.match(text, /Reported attendance — identity unverified/);
  assert.match(text, /Seat A: UNKNOWN \(unreported\)/);
  for (const guest of guests) assert.ok(text.includes(`Invited guest subject ${guest}: UNKNOWN (unreported)`));
  assert.match(text, /No attendance reports recorded\./);
  assert.doesNotMatch(text, /PRESENT|ABSENT|operator reported; report/);
});

test("reported attendance keeps corrections, literal notes and separate decision evidence", async () => {
  const record = storedMeeting();
  const seatId = "<img src=x onerror=seat()>";
  const firstNote = "  <script>arrival()</script>\nKeep original report.  ";
  const latestNote = "  <img src=x onerror=note()>\nPresence is now uncertain.  ";
  record.status = "REJECTED";
  record.outcome = "REJECTED";
  record.rejection = { receipt_digest: "7".repeat(64) };
  record.ballots = [{ seat_id: seatId, principal_id: "operator-a", choice: "NAY" }];
  record.observation_history = { unordered: emptyObservations(), entries: [
    { sequence: 1, kind: "yeshua_proclamation", text: "Separate observation", detail: null },
  ] };
  record.attendance = { provenance: "OPERATOR_REPORTED", identity_verification: "UNVERIFIED",
    entries: [
      { sequence: 1, request_id: "arrival", target_type: "SEAT", target_id: seatId,
        presence: "PRESENT", previous_report_sequence: null, note: firstNote, command_digest: "1".repeat(64) },
      { sequence: 2, request_id: "departure", target_type: "SEAT", target_id: seatId,
        presence: "ABSENT", previous_report_sequence: 1, note: "Departure reported", command_digest: "2".repeat(64) },
      { sequence: 3, request_id: "uncertain", target_type: "SEAT", target_id: seatId,
        presence: "UNKNOWN", previous_report_sequence: 2, note: latestNote, command_digest: "3".repeat(64) },
      { sequence: 4, request_id: "guest", target_type: "INVITED_GUEST", target_id: "god-open-invitation",
        presence: "PRESENT", previous_report_sequence: null, note: "Operator attribution only", command_digest: "4".repeat(64) },
    ], current: [
      { target_type: "SEAT", target_id: seatId, presence: "UNKNOWN", report_sequence: 3, note: latestNote },
      { target_type: "SEAT", target_id: "B", presence: "UNKNOWN", report_sequence: null, note: null },
      { target_type: "INVITED_GUEST", target_id: "god-open-invitation", presence: "PRESENT", report_sequence: 4,
        note: "Operator attribution only" },
    ] };
  const before = structuredClone(record);
  const ui = view(async () => response(200, record));
  await ui.submit();
  const text = ui.get("decision-record").textContent;
  assert.match(text, /Reported attendance — identity unverified/);
  assert.match(text, /Provenance: OPERATOR_REPORTED; identity verification: UNVERIFIED/);
  assert.match(text, /Attendance reports are outside the decision receipt and do not change votes or quorum\./);
  assert.match(text, /Attendance report order is separate from observation order\./);
  assert.ok(text.includes(`Seat ${seatId}: UNKNOWN (operator reported; report 3)`));
  assert.match(text, /Seat B: UNKNOWN \(unreported\)/);
  assert.match(text, /Invited guest subject god-open-invitation: PRESENT \(operator reported; report 4\)/);
  const history = text.split("Attendance report history:")[1];
  assert.ok(history, "Report history must remain visible alongside latest reports");
  for (const [index, entry] of record.attendance.entries.entries()) {
    const label = entry.target_type === "SEAT" ? "Seat" : "Invited guest subject";
    assert.ok(history.includes(`${index + 1}. ${label} ${entry.target_id}: ${entry.presence}`));
    if (index) assert.ok(history.indexOf(`${index}. `) < history.indexOf(`${index + 1}. `));
  }
  assert.match(history, /Corrects report 1/);
  assert.match(history, /Corrects report 2/);
  assert.ok(history.includes(firstNote));
  assert.ok(history.includes(latestNote));
  assert.ok(text.includes(EXACT_MOTION));
  assert.ok(text.includes(`${seatId}: NAY (operator-a)`));
  assert.ok(text.includes(`Decision receipt: ${"7".repeat(64)}`));
  assert.match(text, /1\. Yeshua proclamation\nSeparate observation/);
  assert.deepEqual(record, before);
});

test("closed rejection renders its receipt and preserves literal meeting evidence", async () => {
  const record = storedMeeting();
  record.status = "REJECTED";
  record.outcome = "REJECTED";
  record.rejection = { receipt_digest: "7".repeat(64) };
  record.ballots = [
    { seat_id: "A", principal_id: "operator-a", choice: "NAY" },
    { seat_id: "B", principal_id: "operator-b", choice: "ABSTAIN" },
  ];
  const dissent = "  <img src=x onerror=bad()>\nKeep this dissent.  ";
  record.observations = { ...emptyObservations(),
    woland_interjections: [{ proposition: dissent, satire_notes: "<script>notes()</script>" }] };
  record.observation_history = { unordered: emptyObservations(), entries: [
    { sequence: 1, kind: "woland_interjection", text: dissent, detail: "<script>notes()</script>" },
  ] };
  const before = structuredClone(record);
  const ui = view(async () => response(200, record));
  await ui.submit();
  const text = ui.get("decision-record").textContent;
  assert.match(text, /Proposal rejected and closed/);
  assert.ok(text.includes(`Decision receipt: ${"7".repeat(64)}`));
  assert.ok(text.includes(EXACT_MOTION));
  assert.match(text, /A: NAY \(operator-a\)/);
  assert.match(text, /B: ABSTAIN \(operator-b\)/);
  assert.ok(text.includes(dissent));
  assert.equal(text.split(dissent).length - 1, 1);
  assert.ok(text.includes("<script>notes()</script>"));
  assert.match(text, /participation and origin unverified/);
  assert.match(text, /AuthorityEffect: None/);
  assert.doesNotMatch(text, /No finalized proposal|Finalized proposal:/);
  assert.deepEqual(record, before);
});

for (const rejection of [null, { receipt_digest: "uncommitted-receipt" }]) {
  test(`active rejected tally does not display terminal closure (${rejection ? "stray metadata" : "no metadata"})`, async () => {
    const record = storedMeeting();
    record.status = "DELIBERATING";
    record.outcome = "REJECTED";
    record.rejection = rejection;
    const ui = view(async () => response(200, record));
    await ui.submit();
    const text = ui.get("decision-record").textContent;
    assert.match(text, /Status: DELIBERATING/);
    assert.match(text, /Current vote outcome: REJECTED/);
    assert.match(text, /No finalized proposal/);
    assert.doesNotMatch(text, /Proposal rejected and closed|Decision receipt:/);
  });
}

test("ordered attributions keep mixed-kind order and render exact text once", async () => {
  const record = storedMeeting();
  record.observations = {
    ...emptyObservations(),
    woland_interjections: [{ proposition: "<script>A()</script>", satire_notes: "first" },
      { proposition: " C with spaces  \n", satire_notes: "third" }],
    yeshua_proclamations: ["B concerns λ"],
  };
  record.observation_history = {
    entries: [
      { sequence: 1, kind: "woland_interjection", text: "<script>A()</script>", detail: "first" },
      { sequence: 2, kind: "yeshua_proclamation", text: "B concerns λ", detail: null },
      { sequence: 3, kind: "woland_interjection", text: " C with spaces  \n", detail: "third" },
    ],
    unordered: emptyObservations(),
  };
  const ui = view(async () => response(200, record));
  await ui.submit();
  const text = ui.get("decision-record").textContent;
  assert.match(text, /Recorded order:/);
  assert.ok(text.indexOf("<script>A()</script>") < text.indexOf("B concerns λ"));
  assert.ok(text.indexOf("B concerns λ") < text.indexOf(" C with spaces  \n"));
  assert.equal(text.split("<script>A()</script>").length - 1, 1);
  assert.match(text, /1\. Woland interjection/);
  assert.match(text, /2\. Yeshua proclamation/);
  assert.match(text, /3\. Woland interjection/);
  assert.match(text, /participation and origin unverified/);
  assert.match(text, /outside the decision receipt/);
  assert.doesNotMatch(text, /Earlier attributions/);
});

test("legacy attributions retain unknown order beside an ordered tail", () => {
  const record = storedMeeting();
  const legacy = { ...emptyObservations(), divine_revelations: ["Legacy supplied text"] };
  record.observations = { ...legacy, yeshua_proclamations: ["Later recorded text"] };
  record.observation_history = { unordered: legacy,
    entries: [{ sequence: 1, kind: "yeshua_proclamation", text: "Later recorded text", detail: null }] };
  const text = decisionText(record);
  assert.match(text, /Earlier attributions: order unknown/);
  assert.equal(text.split("Legacy supplied text").length - 1, 1);
  assert.equal(text.split("Later recorded text").length - 1, 1);
  assert.ok(text.indexOf("Legacy supplied text") < text.indexOf("Recorded order:"));
  delete record.observation_history;
  assert.match(decisionText(record), /order unknown/);
  assert.doesNotMatch(decisionText(record), /Recorded order:/);
});

function response(status, payload) {
  return { status, ok: status >= 200 && status < 300, json: async () => payload };
}

function fillMeeting(ui) {
  ui.get("configured-token").value = "create-only-token";
  ui.get("configured-session").value = "new/session";
  ui.get("configured-topic").value = "A distinct topic";
  ui.get("configured-motion-id").value = "motion-2";
  ui.get("configured-motion-revision").value = "2";
  ui.get("configured-motion-text").value = EXACT_MOTION;
  ui.get("configured-evidence").value = "e".repeat(64);
}

function assertSafeTransport(options, token) {
  assert.equal(options.headers.Authorization, `Bearer ${token}`);
  assert.equal(options.credentials, "omit");
  assert.equal(options.redirect, "error");
  assert.equal(options.cache, "no-store");
  assert.equal(options.mode, "same-origin");
}

test("profiles and creation use only explicit authenticated requests with exact motion bytes", async () => {
  const calls = [];
  const ui = view(async (url, options) => {
    calls.push(url);
    assert.equal(ui.get("configured-token").value, "");
    assert.equal(ui.get("configured-create").disabled, true);
    if (calls.length === 1) {
      assert.equal(url, "/api/councils/meetings/profiles");
      assertSafeTransport(options, "load-only-token");
      return response(200, { profiles: [PROFILE], authority_effect: "None" });
    }
    assert.equal(url, "/api/councils/meetings/configured");
    assertSafeTransport(options, "create-only-token");
    assert.equal(options.method, "POST");
    assert.equal(options.headers["Content-Type"], "application/json");
    assert.deepEqual(JSON.parse(options.body), {
      profile_id: "standard", profile_digest: "a".repeat(64), session_id: "new/session",
      topic: "A distinct topic", motion_id: "motion-2", motion_revision: 2,
      motion_text: EXACT_MOTION, evidence_digest: "e".repeat(64),
    });
    assert.doesNotMatch(options.body, /token|grants|policy_id|seats|contract_digest/);
    return response(201, storedMeeting());
  }, true);
  assert.equal(calls.length, 0, "Binding a view must not dispatch any service or provider");
  assert.equal(ui.get("configured-create").disabled, true);
  ui.get("configured-token").value = "load-only-token";
  await ui.load();
  assert.equal(ui.get("configured-token").value, "");
  assert.equal(ui.get("configured-profile").children[1].textContent,
    "<img src=x onerror=bad()> — roster-2 (standard)");
  ui.choose("standard");
  assert.equal(ui.get("configured-create").disabled, false);
  assert.match(ui.get("configured-profile-summary").textContent, /A: 1\/2/);
  fillMeeting(ui);
  await ui.create();
  assert.equal(calls.length, 2, "Creation must not invoke votes, Woland or another provider route");
  assert.equal(ui.get("configured-token").value, "");
  assert.equal(ui.get("decision-session").value, "new/session");
  assert.ok(ui.get("decision-record").textContent.includes(EXACT_MOTION));
  assert.match(ui.get("configured-message").textContent, /Voting still requires grants/);
});

test("unknown historical motion text remains unknown even when topic or decree exists", () => {
  const record = storedMeeting(null);
  record.decree = { text: "A finalized decree", receipt_digest: "receipt" };
  const text = decisionText(record);
  assert.match(text, /Exact motion text: unknown in this stored record/);
  assert.doesNotMatch(text, /Exact recorded motion:/);
  assert.match(text, /Finalized proposal:\nA finalized decree/);
  delete record.motion_text;
  assert.match(decisionText(record), /Exact motion text: unknown/);
});

test("a stale profile refusal requires reload and never retries creation automatically", async () => {
  let calls = 0;
  const ui = view(async () => {
    calls++;
    return calls === 1 ? response(200, { profiles: [PROFILE] })
      : response(409, { detail: { code: "COUNCIL_PROFILE_CHANGED", private: "secret server text" } });
  }, true);
  await ui.load();
  ui.choose("standard");
  fillMeeting(ui);
  ui.get("decision-record").textContent = "previous record";
  await ui.create();
  assert.equal(calls, 2);
  assert.equal(ui.get("configured-create").disabled, true);
  assert.equal(ui.get("configured-profile").disabled, true);
  assert.equal(ui.get("configured-motion-text").value, EXACT_MOTION);
  assert.equal(ui.get("decision-record").textContent, "");
  assert.match(ui.get("configured-message").textContent, /Reload profiles/);
  assert.doesNotMatch(ui.get("configured-message").textContent, /secret server/);
  await ui.create();
  assert.equal(calls, 2, "Cleared profile must not be submitted again");
});

test("duplicate creation offers explicit GET recovery through the existing read form", async () => {
  const calls = [];
  const ui = view(async (url, options) => {
    calls.push(url);
    if (calls.length === 1) return response(200, { profiles: [PROFILE] });
    if (calls.length === 2) return response(409, { detail: { code: "SESSION_ALREADY_EXISTS" } });
    assert.equal(url, "/api/councils/meetings/decision?session_id=new%2Fsession");
    assertSafeTransport(options, "recovery-token");
    return response(200, storedMeeting());
  }, true);
  await ui.load();
  ui.choose("standard");
  fillMeeting(ui);
  await ui.create();
  assert.equal(calls.length, 2);
  assert.match(ui.get("configured-message").textContent, /already exists.*Open it below/);
  ui.get("decision-token").value = "recovery-token";
  await ui.submit();
  assert.equal(calls.length, 3);
  assert.match(ui.get("decision-message").textContent, /Stored decision opened/);
  assert.equal(ui.get("decision-token").value, "");
});

test("an uncertain creation response retains the session ID and does not repeat the POST", async () => {
  let calls = 0;
  const ui = view(async () => {
    if (++calls === 1) return response(200, { profiles: [PROFILE] });
    throw new Error("private transport contents");
  }, true);
  await ui.load();
  ui.choose("standard");
  fillMeeting(ui);
  await ui.create();
  assert.equal(calls, 2);
  assert.equal(ui.get("configured-token").value, "");
  assert.equal(ui.get("decision-session").value, "new/session");
  assert.match(ui.get("configured-message").textContent, /Open this session below before retrying/);
  assert.doesNotMatch(ui.get("configured-message").textContent, /private transport/);
});

test("profile loading refusals clear selection and credentials without exposing response content", async () => {
  const ui = view(async () => ({ ok: false, status: 403,
    json: () => assert.fail("Profile refusal content must not be displayed") }), true);
  ui.get("configured-token").value = "bad-credential";
  await ui.load();
  assert.equal(ui.get("configured-token").value, "");
  assert.equal(ui.get("configured-create").disabled, true);
  assert.equal(ui.get("configured-profile").disabled, true);
  assert.match(ui.get("configured-message").textContent, /credential was refused/);
});

test("duplicate submits while creation is pending send only one POST", async () => {
  let finish;
  let calls = 0;
  const ui = view(async () => {
    if (++calls === 1) return response(200, { profiles: [PROFILE] });
    return new Promise(resolve => { finish = resolve; });
  }, true);
  await ui.load();
  ui.choose("standard");
  fillMeeting(ui);
  const pending = ui.create();
  await ui.create();
  await ui.load();
  assert.equal(calls, 2);
  finish(response(201, storedMeeting()));
  await pending;
  assert.equal(ui.get("configured-create").disabled, false);
  assert.equal(ui.get("configured-load").disabled, false);
});

test("non-integer or unsafe motion revisions do not reach transport", async () => {
  let calls = 0;
  const ui = view(async () => {
    calls++;
    return response(200, { profiles: [PROFILE] });
  }, true);
  await ui.load();
  ui.choose("standard");
  fillMeeting(ui);
  for (const revision of ["0", "1.5", "true", "9007199254740993"]) {
    ui.get("configured-motion-revision").value = revision;
    await ui.create();
    assert.match(ui.get("configured-message").textContent, /positive whole number/);
  }
  assert.equal(calls, 1);
});

function deferred() {
  let resolve;
  const promise = new Promise(done => { resolve = done; });
  return { promise, resolve };
}

for (const first of ["read", "create"]) {
  for (const delayed of ["response", "json"]) {
    test(`latest display wins when earlier ${first} has a delayed ${delayed}`, async () => {
      const waiting = deferred();
      const release = deferred();
      const existing = { ...storedMeeting("Existing exact motion"), session_id: "existing/session" };
      const created = storedMeeting();
      const calls = [];
      const ui = view(async url => {
        calls.push(url);
        if (url.endsWith("/profiles")) return response(200, { profiles: [PROFILE] });
        const operation = url.endsWith("/configured") ? "create" : "read";
        const payload = operation === "create" ? created : existing;
        const status = operation === "create" ? 201 : 200;
        if (operation !== first) return response(status, payload);
        if (delayed === "response") {
          waiting.resolve();
          await release.promise;
          return response(status, payload);
        }
        return { ok: true, status, json: async () => {
          waiting.resolve();
          await release.promise;
          return payload;
        } };
      }, true);
      await ui.load();
      ui.choose("standard");
      fillMeeting(ui);
      ui.get("decision-session").value = existing.session_id;
      const pending = first === "read" ? ui.submit() : ui.create();
      await waiting.promise;
      if (first === "read") {
        await ui.create();
      } else {
        ui.get("decision-session").value = existing.session_id;
        await ui.submit();
      }
      const expected = first === "read" ? created : existing;
      const expectedMessage = first === "read" ? "Stored configured meeting created." : "Stored decision opened.";
      assert.equal(ui.get("decision-record").textContent, decisionText(expected));
      assert.equal(ui.get("decision-message").textContent, expectedMessage);
      release.resolve();
      await pending;
      assert.equal(ui.get("decision-record").textContent, decisionText(expected));
      assert.equal(ui.get("decision-message").textContent, expectedMessage);
      assert.equal(ui.get("decision-session").value, expected.session_id);
      assert.match(ui.get("configured-message").textContent, /Meeting created/);
      assert.equal(ui.get("decision-open").disabled, false);
      assert.equal(ui.get("configured-create").disabled, false);
      assert.equal(ui.get("configured-load").disabled, false);
      assert.equal(calls.length, 3, "Late results must not trigger a recovery request or provider");
    });
  }
}
