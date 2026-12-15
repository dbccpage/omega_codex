"use strict";

const test = require("node:test");
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const { bindDecisionView, decisionText } = require("../../frontend/web_ui/council_decisions.js");

const PREFIX = "action-proposal-";
const FIELD_IDS = ["request-id", "action-id", "owner", "description", "due", "scope"];
const INPUT = { request_id: "proposal:one", action_id: "action/one", proposed_owner_label: "  Owner λ  ",
  description: "  <script>proposal()</script>\nExact café / cafe\u0301  ",
  due_condition: "After independent review\n  ", execution_scope: "No dispatch <img src=x onerror=bad()>" };

function meeting(changes = {}) {
  return { session_id: "resolved/../session", topic: "A bounded proposal", status: "RESOLVED",
    outcome: "SUPPORTED_PROPOSAL", authority_effect: "None", storage_revision: 4,
    context_digest: "a".repeat(64), motion_text: "Exact approved motion λ",
    context: { council_id: "LogosTechne", motion_id: "motion-1", motion_revision: 1,
      motion_digest: "b".repeat(64), seats: [] }, ballots: [],
    decree: { text: "Exact approved motion λ", receipt_digest: "c".repeat(64) },
    action_proposals: { provenance: "OPERATOR_RECORDED", owner_identity_verification: "UNVERIFIED", entries: [] },
    ...changes };
}

function response(status, payload) {
  return { ok: status >= 200 && status < 300, status, json: async () => payload };
}

function view(fetcher) {
  const nodes = new Map();
  function element() {
    return { value: "", textContent: "", disabled: false, children: [], handlers: {},
      addEventListener(event, handler) { this.handlers[event] = handler; },
      replaceChildren(...children) { this.children = children; },
      set innerHTML(value) { assert.fail("Server or operator text cannot become HTML"); } };
  }
  const doc = { createElement: element, getElementById(id) {
    if (!nodes.has(id)) {
      const node = element();
      if (["description", "due", "scope"].some(field => id === PREFIX + field)) {
        let raw = "";
        Object.defineProperty(node, "value", { get() { return raw; },
          set(value) { raw = String(value).replace(/\r\n?/g, "\n"); } });
      }
      nodes.set(id, node);
    }
    return nodes.get(id);
  } };
  bindDecisionView(doc, fetcher);
  const get = id => doc.getElementById(id);
  get("decision-session").value = meeting().session_id;
  get("decision-token").value = "operator-test-token";
  return { get, open: () => get("decision-form").handlers.submit({ preventDefault() {} }),
    propose() {
      const handler = get("action-proposal-form").handlers.submit;
      assert.equal(typeof handler, "function", "The action-proposal form must be bound");
      return handler({ preventDefault() {} });
    } };
}

test("action proposal form binds a loaded resolved decision", async () => {
  const ui = view(async () => response(200, meeting()));
  await ui.open();
  await ui.propose();
  assert.equal(ui.get("action-proposal-form").hidden, false);
  assert.equal(ui.get("action-proposal-submit").disabled, false);
});

function body(record, changes = {}) {
  return { ...INPUT, context_digest: record.context_digest, source_receipt_digest: record.decree.receipt_digest,
    expected_storage_revision: record.storage_revision, ...changes };
}

function entry(command, sequence = 1) {
  const { context_digest, ...fields } = command;
  assert.equal(typeof context_digest, "string");
  return { ...fields, sequence, command_digest: "d".repeat(64), status: "PROPOSED",
    acceptance: "NOT_RECORDED", execution: "NOT_REQUESTED", authority_effect: "None" };
}

function success(record, command = body(record)) {
  return { ...record, storage_revision: record.storage_revision + 1,
    action_proposals: { ...record.action_proposals,
      entries: [...record.action_proposals.entries, entry(command, record.action_proposals.entries.length + 1)] } };
}

function fill(ui, values = INPUT, token = "fresh-operator-token") {
  ui.get(PREFIX + "token").value = token;
  for (const [id, key] of [["request-id", "request_id"], ["action-id", "action_id"],
    ["owner", "proposed_owner_label"], ["description", "description"], ["due", "due_condition"],
    ["scope", "execution_scope"]]) ui.get(PREFIX + id).value = values[key];
}

function deferred() {
  let resolve, reject;
  const promise = new Promise((yes, no) => { resolve = yes; reject = no; });
  return { promise, resolve, reject };
}

function safeTransport(options, token) {
  assert.equal(options.headers.Authorization, `Bearer ${token}`);
  assert.equal(options.mode, "same-origin");
  assert.equal(options.credentials, "omit");
  assert.equal(options.cache, "no-store");
  assert.equal(options.redirect, "error");
}

test("only a safely pinned resolved supported source with known capacity enables proposals", async () => {
  const invalid = [
    ...["CONVENED", "DELIBERATING", "REJECTED", "VETOED", "CLOSED_NO_QUORUM"].map(status => ({ status })),
    { outcome: "NO_QUORUM" }, { outcome: "REJECTED" }, { decree: null },
    { decree: { text: "approved", receipt_digest: "C".repeat(64) } },
    { context_digest: "a".repeat(63) }, { context_digest: "A".repeat(64) },
    ...[0, -1, 1.5, "4", true, Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER + 1].map(storage_revision => ({ storage_revision })),
    { authority_effect: "Ratified" }, { context: { ...meeting().context, motion_digest: "invalid" } },
    { decree: { ...meeting().decree, text: "different motion" } },
    { action_proposals: undefined }, { action_proposals: null },
    { action_proposals: { entries: {} } },
    { action_proposals: { ...meeting().action_proposals, entries: Array.from({ length: 64 }, () => entry(body(meeting()))) } },
  ];
  for (const changes of [{}, ...invalid]) {
    let posts = 0;
    const ui = view(async (url, options) => {
      if (options.method) posts++;
      return response(200, meeting(changes));
    });
    assert.equal(ui.get(PREFIX + "form").hidden, true);
    assert.equal(ui.get(PREFIX + "submit").disabled, true);
    await ui.open();
    const eligible = Object.keys(changes).length === 0;
    assert.equal(ui.get(PREFIX + "form").hidden, !eligible, JSON.stringify(changes));
    assert.equal(ui.get(PREFIX + "submit").disabled, !eligible, JSON.stringify(changes));
    if (!eligible) { fill(ui); await ui.propose(); assert.equal(posts, 0); }
  }
});

test("proposal posts exact loaded bindings and literal fields once with a cleared credential", async () => {
  const record = meeting(), waiting = deferred();
  let posts = 0;
  const ui = view(async (url, options) => {
    if (!options.method) return response(200, record);
    posts++;
    assert.equal(url, "/api/councils/meetings/action-proposals?session_id=resolved%2F..%2Fsession");
    safeTransport(options, "fresh-operator-token");
    assert.equal(options.method, "POST");
    assert.equal(options.headers["Content-Type"], "application/json");
    assert.deepEqual(JSON.parse(options.body), body(record));
    assert.equal(ui.get(PREFIX + "token").value, "");
    assert.equal(ui.get(PREFIX + "submit").disabled, true);
    return waiting.promise;
  });
  await ui.open();
  assert.ok(ui.get(PREFIX + "target").textContent.includes(record.session_id));
  assert.ok(ui.get(PREFIX + "target").textContent.includes(record.decree.receipt_digest));
  fill(ui);
  const pending = ui.propose();
  await ui.propose();
  assert.equal(posts, 1);
  waiting.resolve(response(200, success(record)));
  await pending;
  assert.equal(ui.get("decision-record").textContent, decisionText(success(record)));
  assert.ok(ui.get("decision-record").textContent.includes(INPUT.description));
  assert.match(ui.get("decision-record").textContent, /UNVERIFIED/);
  assert.match(ui.get("decision-record").textContent, /Acceptance: NOT_RECORDED; execution: NOT_REQUESTED/);
});

test("text validation counts exact UTF8 bytes and refuses replacement of lone surrogates", async () => {
  const record = meeting(), posts = [];
  const ui = view(async (url, options) => {
    if (!options.method) return response(200, record);
    const command = JSON.parse(options.body);
    posts.push(command);
    return response(200, success(record, command));
  });
  const fields = [["proposed_owner_label", 256], ["description", 8192], ["due_condition", 4096], ["execution_scope", 8192]];
  await ui.open();
  for (const [field, limit] of fields) {
    for (const value of [" \r\n\t", "é".repeat(limit / 2 + 1), "bad\ud800text", "bad\udc00text"]) {
      fill(ui, { ...INPUT, [field]: value });
      const before = posts.length;
      await ui.propose();
      assert.equal(ui.get(PREFIX + "token").value, "");
      assert.equal(posts.length, before, field);
    }
    await ui.open();
    const exact = "é".repeat(limit / 2);
    fill(ui, { ...INPUT, [field]: exact });
    await ui.propose();
    assert.equal(posts.at(-1)[field], exact);
    await ui.open();
  }
});

test("identifiers and fresh credentials refuse malformed values before dispatch", async () => {
  const record = meeting();
  let posts = 0;
  const ui = view(async (url, options) => {
    if (options.method) posts++;
    return response(200, record);
  });
  await ui.open();
  for (const key of ["request_id", "action_id"]) {
    for (const value of ["", " white", "white ", "a?b", "λ", "a".repeat(257)]) {
      fill(ui, { ...INPUT, [key]: value });
      await ui.propose();
      assert.equal(ui.get(PREFIX + "token").value, "");
      assert.equal(posts, 0, `${key}: ${value}`);
    }
  }
  fill(ui, INPUT, "");
  await ui.propose();
  assert.equal(posts, 0);
});

for (const failure of ["network", "503", "invalid-json", "unmatched-command"]) {
  test(`uncertain ${failure} response pins the original command for fresh-token retry`, async () => {
    const record = meeting(), calls = [];
    const ui = view(async (url, options) => {
      if (!options.method) return response(200, record);
      calls.push({ url, options });
      if (calls.length === 1) {
        if (failure === "network") throw new Error("private-token-and-server-details");
        if (failure === "503") return response(503, { secret: "private-token-and-server-details" });
        if (failure === "invalid-json") return { ok: true, status: 200, json: async () => { throw new Error("private-json"); } };
        return response(200, success(record, { ...body(record), description: "foreign description" }));
      }
      safeTransport(options, "replacement-token");
      return response(200, success(record));
    });
    await ui.open();
    fill(ui);
    await ui.propose();
    assert.equal(calls.length, 1);
    for (const id of FIELD_IDS) assert.equal(ui.get(PREFIX + id).readOnly, true, id);
    assert.equal(ui.get(PREFIX + "token").value, "");
    assert.doesNotMatch(ui.get(PREFIX + "message").textContent, /private-token|private-json/);
    fill(ui, { ...INPUT, request_id: "changed-key", action_id: "changed-action", description: "programmatic\r\nchange" }, "replacement-token");
    ui.get("decision-session").value = "unloaded-other-session";
    await ui.propose();
    assert.equal(calls.length, 2);
    assert.equal(calls[1].url, calls[0].url);
    assert.equal(calls[1].options.body, calls[0].options.body);
    assert.equal(ui.get("decision-record").textContent, decisionText(success(record)));
  });
}

test("success requires source pins unique exact command and non-authoritative pending states", async () => {
  const record = meeting(), expected = body(record);
  const attacks = [
    value => { value.session_id = "foreign-session"; },
    value => { value.context_digest = "e".repeat(64); },
    value => { value.motion_text = "foreign motion"; },
    value => { value.context = { ...value.context, motion_digest: "e".repeat(64) }; },
    value => { value.decree = { ...value.decree, receipt_digest: "e".repeat(64) }; },
    value => { value.decree.text = "different motion"; },
    value => { value.status = "VETOED"; }, value => { value.outcome = "REJECTED"; },
    value => { value.authority_effect = "Ratified"; },
    value => { value.storage_revision = record.storage_revision; },
    value => { value.storage_revision = Number.MAX_SAFE_INTEGER + 1; },
    value => { value.action_proposals.provenance = "AUTHENTICATED_OWNER"; },
    value => { value.action_proposals.owner_identity_verification = "VERIFIED"; },
    value => { value.action_proposals.entries = []; },
    value => { value.action_proposals.entries.push({ ...value.action_proposals.entries[0] }); },
    value => { value.action_proposals.entries[0].command_digest = "not-a-digest"; },
    value => { value.action_proposals.entries.push({ ...entry(expected, 2), request_id: "other", execution: "EXECUTED" }); },
    ...Object.keys(expected).filter(key => key !== "context_digest").map(key => value => {
      value.action_proposals.entries[0][key] = key === "expected_storage_revision" ? 999 : "foreign";
    }),
    ...["status", "acceptance", "execution", "authority_effect"].map(key => value => {
      value.action_proposals.entries[0][key] = "PROMOTED";
    }),
  ];
  for (const attack of attacks) {
    const forged = structuredClone(success(record));
    attack(forged);
    const ui = view(async (url, options) => response(200, options.method ? forged : record));
    await ui.open();
    fill(ui);
    await ui.propose();
    assert.equal(ui.get("decision-record").textContent, decisionText(record));
    for (const id of FIELD_IDS) assert.equal(ui.get(PREFIX + id).readOnly, true);
    assert.equal(ui.get(PREFIX + "token").value, "");
  }
});

test("historical success accepts a newer stored revision and additional other proposals", async () => {
  const record = meeting(), result = success(record);
  result.storage_revision = record.storage_revision + 5;
  result.action_proposals.entries.push(entry(body(record, { request_id: "other", action_id: "other",
    expected_storage_revision: record.storage_revision + 1 }), 2));
  const ui = view(async (url, options) => response(200, options.method ? result : record));
  await ui.open();
  fill(ui);
  await ui.propose();
  assert.equal(ui.get("decision-record").textContent, decisionText(result));
});

for (const delay of ["transport", "json"]) {
  test(`newer read suppresses an older action proposal ${delay} response`, async () => {
    const old = meeting(), newer = meeting({ session_id: "newer/source", context_digest: "e".repeat(64) });
    const waiting = deferred(), started = deferred();
    let reads = 0, oldJsonCalls = 0;
    const ui = view(async (url, options) => {
      if (!options.method) return response(200, reads++ ? newer : old);
      if (delay === "transport") { started.resolve(); return waiting.promise; }
      return { ok: true, status: 200, json() { oldJsonCalls++; started.resolve(); return waiting.promise; } };
    });
    await ui.open();
    fill(ui);
    const pending = ui.propose();
    await started.promise;
    ui.get("decision-session").value = newer.session_id;
    ui.get("decision-token").value = "new-read-token";
    await ui.open();
    const target = ui.get(PREFIX + "target").textContent;
    assert.ok(target.includes(newer.session_id));
    for (const id of FIELD_IDS) assert.equal(ui.get(PREFIX + id).value, "");
    waiting.resolve(delay === "json" ? success(old) : {
      ok: true, status: 200, json: async () => { oldJsonCalls++; return success(old); } });
    await pending;
    assert.equal(ui.get("decision-record").textContent, decisionText(newer));
    assert.equal(ui.get(PREFIX + "target").textContent, target);
    assert.equal(oldJsonCalls, delay === "json" ? 1 : 0);
  });
}

test("a failed newer read clears the old source and cannot send a proposal", async () => {
  let reads = 0, posts = 0;
  const ui = view(async (url, options) => {
    if (options.method) { posts++; return response(500, {}); }
    return response(reads++ ? 404 : 200, meeting());
  });
  await ui.open();
  fill(ui);
  await ui.open();
  assert.equal(ui.get(PREFIX + "form").hidden, true);
  assert.equal(ui.get(PREFIX + "target").textContent, "");
  await ui.propose();
  assert.equal(posts, 0);
});

test("the form never reads or writes browser credential storage", async () => {
  const saved = new Map();
  for (const name of ["localStorage", "sessionStorage"]) {
    saved.set(name, Object.getOwnPropertyDescriptor(globalThis, name));
    Object.defineProperty(globalThis, name, { configurable: true, get() { assert.fail(`Unexpected ${name} access`); } });
  }
  try {
    const record = meeting();
    const ui = view(async (url, options) => response(200, options.method ? success(record) : record));
    await ui.open();
    fill(ui);
    await ui.propose();
    assert.equal(ui.get("decision-record").textContent, decisionText(success(record)));
    assert.equal(ui.get(PREFIX + "token").value, "");
  } finally {
    for (const [name, descriptor] of saved) {
      if (descriptor) Object.defineProperty(globalThis, name, descriptor);
      else delete globalThis[name];
    }
  }
});

test("HTML contains the hidden form credential controls and no inline event handlers", () => {
  const html = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/decisions.html"), "utf8");
  const css = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/style.css"), "utf8");
  const form = html.match(/<form\b[^>]*id="action-proposal-form"[^>]*>[\s\S]*?<\/form>/)?.[0];
  assert.ok(form);
  assert.match(form.split(">")[0], /\bhidden\b/);
  for (const id of ["token", ...FIELD_IDS, "submit", "target", "message"]) {
    assert.ok(form.includes(`id="${PREFIX}${id}"`), id);
  }
  assert.match(form, /<input\b[^>]*id="action-proposal-token"[^>]*type="password"|<input\b[^>]*type="password"[^>]*id="action-proposal-token"/);
  assert.doesNotMatch(form, /\son[a-z]+\s*=/i);
  assert.match(css, /#action-proposal-form\[hidden\]/);
});
