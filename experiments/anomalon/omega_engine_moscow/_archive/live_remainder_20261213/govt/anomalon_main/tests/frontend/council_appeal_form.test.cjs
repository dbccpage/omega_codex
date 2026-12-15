"use strict";

const test = require("node:test");
const assert = require("node:assert/strict");
const { createHash, createHmac } = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");
const { bindDecisionView, bindConfiguredMeetings, decisionText } = require("../../frontend/web_ui/council_decisions.js");

const POLICY = { id: "standard-proposal-v1", quorum: "2 * participating_weight > seated_voting_weight",
  approval: "2 * aye_weight > participating_weight", abstentions: "participate without affirmative weight",
  recusals: "cannot vote; retain seated voting weight", authority_effect: "None" };
function canonical(value) {
  const sort = item => Array.isArray(item) ? item.map(sort) : item && typeof item === "object"
    ? Object.fromEntries(Object.keys(item).sort().map(key => [key, sort(item[key])])) : item;
  return JSON.stringify(sort(value)).replace(/[\u007f-\uffff]/g, char => `\\u${char.charCodeAt(0).toString(16).padStart(4, "0")}`);
}
function digest(text) { return createHash("sha256").update(text).digest("hex"); }
function hash(value) { return digest(canonical(value)); }
function signed(payload) {
  // Fixture preparation only: this key and signer never enter either browser binder.
  return { ...payload, signature: createHmac("sha256", "host-only-appeal-test-key-1234567890").update(canonical(payload)).digest("hex") };
}
function emptyStatements() {
  return { provenance: "CONFIGURED_CREDENTIAL_AT_ADMISSION", legal_identity_verification: "UNVERIFIED",
    current_grant_validity: "NOT_RECHECKED", authority_effect: "None", entries: [] };
}
function observationRecords() {
  return { woland_interjections: [], yeshua_proclamations: [], divine_revelations: [], anomalon_postcards: [] };
}
function ballot(record, choice = record.ballots[0]?.choice || "AYE") {
  return signed({ scheme: "oegov-ballot-hmac-sha256-v1", session_id: record.session_id,
    context_digest: record.context_digest, principal_id: record.ballots[0]?.principal_id || "independent-principal",
    seat_id: record.context.seats[0].seat_id, grant_id: "vote-grant", choice });
}

function jurisdiction() {
  return { schema: "oegov-council-jurisdiction-v1", topology_revision: "topology-1", motion_scope: "research",
    councils: [
      { council_id: "Council", parents: ["Root"], can_decide: ["research"], cannot_decide: ["deployment"] },
      { council_id: "Peer", parents: ["Root"], can_decide: ["research"], cannot_decide: [] },
      { council_id: "Root", parents: [], can_decide: ["research"], cannot_decide: [] }],
    routes: [{ source_council_id: "Council", target_council_id: "Peer", kind: "PEER_REVIEW" },
      { source_council_id: "Council", target_council_id: "Root", kind: "ESCALATION" },
      { source_council_id: "Peer", target_council_id: "Root", kind: "ESCALATION" }], authority_effect: "None" };
}

function profile(council = "Root") {
  const value = { profile_id: `${council.toLowerCase()}-profile`, council_id: council, roster_revision: "target-roster",
    seats: [{ seat_id: "new-seat", weight: [1, 1], role: "VOTER", recused: false }],
    contract_digest: "c".repeat(64), policy_id: "standard-proposal-v1",
    jurisdiction: jurisdiction() };
  return { ...value, profile_digest: hash({ schema: "oegov-council-profile-v2", ...value }) };
}

function meeting(changes = {}) {
  const record = { session_id: "source/../meeting", topic: "Retain the bounded source", status: "RESOLVED", storage_revision: 6,
    context: { council_id: "Council", roster_revision: "source-roster", seats: [
      { seat_id: "seat", weight: [1, 1], role: "VOTER", recused: false }], motion_id: "source-motion", motion_revision: 1,
      motion_digest: "a".repeat(64), evidence_digest: "b".repeat(64), contract_digest: "c".repeat(64),
      policy_id: "standard-proposal-v1", jurisdiction: jurisdiction() },
    context_digest: "e".repeat(64), motion_text: "Exact source motion λ",
    ballots: [{ seat_id: "seat", principal_id: "original-principal", choice: "AYE" }], outcome: "SUPPORTED_PROPOSAL",
    decree: { text: "Exact source motion λ", receipt_digest: "f".repeat(64) }, rejection: null, no_quorum_close: null,
    authority_effect: "None", appeal_link: null,
    statements: emptyStatements(), observations: observationRecords(), observation_history: { entries: [], unordered: observationRecords() },
    attendance: { provenance: "OPERATOR_REPORTED", identity_verification: "UNVERIFIED", entries: [], current: [] }, fixture_observations: [] };
  record.context.motion_digest = digest(record.motion_text);
  record.context_digest = hash({ context: record.context, policy: POLICY });
  const statement = signed({ schema: "oegov-council-statement-v1", session_id: record.session_id,
    context_digest: record.context_digest, principal_id: "source-speaker", seat_id: "seat", grant_id: "statement-grant",
    expected_storage_revision: 1, request_id: "source-statement", kind: "OPPOSITION", text: "Retain this dissent λ\r\n<script>literal()</script>\r",
    evidence_digest: null, reply_to_request_id: null });
  record.statements.entries.push({ sequence: 1, statement, statement_digest: hash(statement) });
  record.decree.receipt_digest = hash({ schema: "oegov-standard-decision-v2", session_id: record.session_id,
    context_digest: record.context_digest, ballots: [ballot(record)], outcome: record.outcome, authority_effect: "None" });
  return { ...record, ...changes };
}

function rejected() {
  const source = meeting(); source.status = "REJECTED"; source.outcome = "REJECTED"; source.ballots[0].choice = "NAY";
  source.rejection = { receipt_digest: hash({ schema: "oegov-standard-decision-v2", session_id: source.session_id,
    context_digest: source.context_digest, ballots: [ballot(source)], outcome: source.outcome, authority_effect: "None" }) };
  source.decree = null;
  return source;
}

function sourceSnapshot(source) {
  const receipt = (source.decree || source.rejection).receipt_digest;
  const finalization = source.status === "RESOLVED"
    ? { schema: "oegov-finalization-request-v1", request_id: "source-final", command_digest: hash({
      schema: "oegov-finalization-command-v1", request_id: "source-final", session_id: source.session_id,
      context_digest: source.context_digest, motion_digest: source.context.motion_digest }) }
    : { schema: "oegov-finalization-request-v2", kind: "CLOSE_REJECTED", request_id: "source-final",
      decision_receipt_digest: receipt, command_digest: hash({ schema: "oegov-finalization-command-v2", kind: "CLOSE_REJECTED",
        request_id: "source-final", session_id: source.session_id, context_digest: source.context_digest,
        motion_digest: source.context.motion_digest, decision_receipt_digest: receipt }) };
  return { schema: "oegov-appeal-source-v1", session_id: source.session_id, storage_revision: source.storage_revision,
    topic: source.topic, status: source.status, decision: { schema: source.context.appeal_binding ? "oegov-standard-decision-v3" : "oegov-standard-decision-v2",
      authority_effect: "None", context: structuredClone(source.context), context_digest: source.context_digest, ballots: [ballot(source)] },
    motion_text: source.motion_text, finalization_request: finalization, receipt_digest: receipt,
    statements: structuredClone(source.statements), observations: { schema: "oegov-observations-v3", session_id: source.session_id,
      context_digest: source.context_digest, records: structuredClone(source.observations),
      requests: Object.fromEntries(source.observation_history.entries.map(entry => [entry.request_id, entry.command_digest])),
      entries: structuredClone(source.observation_history.entries),
      legacy_counts: Object.fromEntries(Object.keys(observationRecords()).map(key => [key, 0])), legacy_request_ids: [] },
    attendance: { provenance: "OPERATOR_REPORTED", identity_verification: "UNVERIFIED", entries: structuredClone(source.attendance.entries) },
    fixture_observations: structuredClone(source.fixture_observations),
    original_evidence: { digest: source.context.evidence_digest, content_status: source.fixture_observations.length ? "RETAINED_FIXTURE_INPUT_BYTES" : "REFERENCE_ONLY" },
    prior_appeal: source.appeal_link, authority_effect: "None" };
}

function command(source, target = profile(), changes = {}) {
  return { child_session_id: "child/../appeal", request_id: "appeal-once", expected_source_revision: source.storage_revision,
    source_context_digest: source.context_digest, source_receipt_digest: (source.decree || source.rejection).receipt_digest,
    profile_id: target.profile_id, profile_digest: target.profile_digest, route_kind: target.council_id === "Peer" ? "PEER_REVIEW" : "ESCALATION",
    motion_id: "appeal-motion", topic: "Reconsider λ", reason: "Retain the prior dissent <script>literal()</script>",
    new_evidence_text: "New evidence λ\nKeep this exact tail. ", ...changes };
}

function child(source, body = command(source), target = profile()) {
  const snapshot = sourceSnapshot(source), sourceDigest = hash(snapshot);
  const commandDigest = hash({ schema: "oegov-appeal-command-v1", source_session_id: source.session_id, ...body });
  const evidence = canonical({ schema: "oegov-appeal-evidence-v1", source_snapshot_digest: sourceDigest, new_evidence_digest: digest(body.new_evidence_text) });
  const motion = canonical({ schema: "oegov-appeal-motion-v1", source_session_id: source.session_id,
    source_context_digest: source.context_digest, source_receipt_digest: body.source_receipt_digest, source_snapshot_digest: sourceDigest,
    profile_id: body.profile_id, profile_digest: body.profile_digest, route_kind: body.route_kind, reason: body.reason,
    new_evidence_digest: digest(body.new_evidence_text), authority_effect: "None" });
  const context = { council_id: target.council_id, roster_revision: target.roster_revision, seats: structuredClone(target.seats),
    motion_id: body.motion_id, motion_revision: 1, motion_digest: digest(motion), evidence_digest: digest(evidence),
    contract_digest: target.contract_digest, policy_id: target.policy_id, jurisdiction: structuredClone(target.jurisdiction),
    appeal_binding: hash({ schema: "oegov-appeal-binding-v1", source_snapshot_digest: sourceDigest, command_digest: commandDigest }) };
  const contextDigest = hash({ context, policy: POLICY });
  const link = { schema: "oegov-council-appeal-v1", command: structuredClone(body), command_digest: commandDigest,
    source: snapshot, source_snapshot_digest: sourceDigest, evidence_text: evidence, child_context_digest: contextDigest, authority_effect: "None" };
  return { ...meeting(), session_id: body.child_session_id, topic: body.topic, status: "CONVENED", storage_revision: 1,
    outcome: "NO_QUORUM", context, context_digest: contextDigest, motion_text: motion, ballots: [], decree: null, rejection: null,
    statements: emptyStatements(), appeal_link: { ...link, link_digest: hash(link) } };
}

function response(status, payload) { return { ok: status >= 200 && status < 300, status, json: async () => payload }; }

function view(fetcher) {
  const nodes = new Map();
  const element = () => ({ value: "", textContent: "", disabled: false, children: [], handlers: {},
    addEventListener(name, handler) { this.handlers[name] = handler; },
    replaceChildren(...children) { this.children = children; },
    appendChild(child) { this.children.push(child); },
    set innerHTML(_) { assert.fail("Appeal source and evidence must stay literal text"); } });
  const doc = { createElement: element, getElementById(id) {
    if (!nodes.has(id)) {
      const node = element();
      if (id === "appeal-route") node.value = "ESCALATION";
      if (["appeal-topic", "appeal-reason", "appeal-evidence"].includes(id)) {
        let text = "";
        Object.defineProperty(node, "value", { get() { return text; }, set(value) {
          text = id === "appeal-topic" ? String(value).replace(/[\r\n]/g, "") : String(value).replace(/\r\n?/g, "\n");
        } });
      }
      nodes.set(id, node);
    }
    return nodes.get(id);
  } };
  bindDecisionView(doc, fetcher);
  bindConfiguredMeetings(doc, fetcher);
  const get = id => doc.getElementById(id);
  get("decision-session").value = meeting().session_id;
  get("decision-token").value = "read-credential";
  get("configured-token").value = "catalog-credential";
  return { get, open: () => get("decision-form").handlers.submit({ preventDefault() {} }),
    load() { get("configured-token").value = "catalog-credential"; return get("configured-load").handlers.click(); },
    choose(id) { get("configured-profile").value = id; get("configured-profile").handlers.change(); },
    change(id, value) { get(id).value = value; get(id).handlers.change?.(); get(id).handlers.input?.(); },
    create: () => get("configured-form").handlers.submit({ preventDefault() {} }),
    appeal() {
      const handler = get("appeal-form").handlers.submit;
      assert.equal(typeof handler, "function", "The council appeal form must be bound");
      return handler({ preventDefault() {} });
    } };
}

test("appeal form binds a closed source to a selected declared target profile", async () => {
  const source = meeting(), target = profile();
  const ui = view(async url => response(200, url.endsWith("/profiles") ? { profiles: [target] } : source));
  await ui.load(); ui.choose(target.profile_id); await ui.open();
  await ui.appeal();
  assert.equal(ui.get("appeal-form").hidden, false);
  assert.equal(ui.get("appeal-create").disabled, false);
});

const INPUTS = { child_session_id: "appeal-session", request_id: "appeal-request-id", motion_id: "appeal-motion-id",
  topic: "appeal-topic", reason: "appeal-reason", new_evidence_text: "appeal-evidence", route_kind: "appeal-route" };
function fill(ui, body, token = "fresh-appeal-credential") {
  for (const [key, id] of Object.entries(INPUTS)) ui.change(id, body[key]);
  ui.get("appeal-token").value = token;
}
async function prepare(ui, source, target = profile(), body = command(source, target)) {
  await ui.load(); ui.choose(target.profile_id);
  ui.get("decision-session").value = source.session_id; await ui.open(); fill(ui, body);
}
function deferred() {
  let resolve, reject; const promise = new Promise((yes, no) => { resolve = yes; reject = no; });
  return { promise, resolve, reject };
}
function safeTransport(options, token) {
  assert.equal(options.method, "POST"); assert.equal(options.headers.Authorization, `Bearer ${token}`);
  assert.equal(options.headers["Content-Type"], "application/json");
  assert.equal(options.credentials, "omit"); assert.equal(options.cache, "no-store");
  assert.equal(options.mode, "same-origin"); assert.equal(options.redirect, "error");
}
function notAcknowledged(ui, source, returned) {
  assert.equal(ui.get("decision-session").value, source.session_id);
  assert.notEqual(ui.get("decision-record").textContent, decisionText(returned));
  assert.ok(ui.get("appeal-message").textContent.length > 0);
}
function advanced(record, principal = "independent-principal") {
  const result = structuredClone(record);
  result.storage_revision = 4; result.status = "RESOLVED"; result.outcome = "SUPPORTED_PROPOSAL";
  result.ballots = [{ seat_id: result.context.seats[0].seat_id, principal_id: principal, choice: "AYE" }];
  result.decree = { text: result.motion_text, receipt_digest: hash({ schema: "oegov-standard-decision-v3", session_id: result.session_id,
    context_digest: result.context_digest, ballots: [ballot(result)], outcome: result.outcome, authority_effect: "None" }) };
  return result;
}

function withEvidence() {
  const source = meeting({ storage_revision: 8 });
  source.observations.woland_interjections.push({ proposition: "Operator-attributed dissent", satire_notes: "",
    speaker: "Woland & Retinue", authority_effect: "None" });
  source.observation_history.entries.push({ sequence: 1, kind: "woland_interjection", text: "Operator-attributed dissent",
    detail: "", request_id: "source-observation", command_digest: hash({ schema: "oegov-observation-request-v1",
      session_id: source.session_id, context_digest: source.context_digest, kind: "woland_interjection", text: "Operator-attributed dissent", detail: "" }) });
  source.attendance.entries.push({ sequence: 1, request_id: "attendance-once", target_type: "SEAT", target_id: "seat",
    presence: "PRESENT", previous_report_sequence: null, note: "Operator report", command_digest: "1".repeat(64) });
  const input = canonical({ schema: "oegov-fixture-input-v2", session_id: source.session_id, statements: source.statements });
  const fixtureCommand = { context_digest: source.context_digest, expected_storage_revision: 4,
    request_id: "fixture-once", evidence_text: "Retained original evidence" };
  const artifacts = ["receipt.json", "summary.json", "novella.md", "ddc.jsonl", "open_obligations.jsonl"].map(name => {
    const text = name === "novella.md" ? "Scripted fixture, not council votes.\n" : "{}";
    return { name, content_b64: Buffer.from(text).toString("base64"), sha256: digest(text) };
  });
  // Synthetic browser DTO only: this test does not certify native execution or fixture admission.
  source.fixture_observations.push({ sequence: 1, command: fixtureCommand,
    command_digest: hash({ schema: "oegov-fixture-observation-command-v1", session_id: source.session_id, ...fixtureCommand }),
    input_json: input, input_digest: digest(input), record_digest: "2".repeat(64),
    result: { task_key: "fixture-task", receipt_id: "3".repeat(64), native_binary_sha256: "4".repeat(64),
      status: "COMPLETED", disposition: "CAPTURED", routing_terminal: "fixture", raw_result_json: "{}", artifacts } });
  return source;
}

const custodyAttacks = [
  ["dropped source fixture", result => { result.appeal_link.source.fixture_observations = []; }],
  ["changed source attendance", result => { result.appeal_link.source.attendance.entries[0].presence = "ABSENT"; }],
  ["changed source observations", result => { result.appeal_link.source.observations.entries[0].text = "Replacement attribution"; }],
  ["foreign child motion", result => { result.motion_text = "Foreign independent motion"; result.context.motion_digest = digest(result.motion_text); }],
  ["foreign evidence packet", result => { result.appeal_link.evidence_text = canonical({ schema: "oegov-appeal-evidence-v1",
    source_snapshot_digest: "0".repeat(64), new_evidence_digest: "1".repeat(64) }); }],
  ["original principal voting again", result => { const later = advanced(result); Object.assign(result, later);
    result.ballots[0].principal_id = "original-principal"; }],
];
for (const [name, mutate] of custodyAttacks) {
  test(`appeal acknowledgement refuses ${name}`, async () => {
    const source = withEvidence(), result = child(source); mutate(result); let posts = 0;
    const ui = view(async (url, options) => {
      if (url.endsWith("/profiles")) return response(200, { profiles: [profile()] });
      if (!options.method) return response(200, source);
      posts++; return response(201, result);
    });
    await prepare(ui, source); await ui.appeal(); assert.equal(posts, 1);
    notAcknowledged(ui, source, result);
  });
}

for (const [status, route] of [["RESOLVED", "ESCALATION"], ["REJECTED", "PEER_REVIEW"]]) {
  test(`${status} source submits exact ${route} command once and opens the independent child`, async () => {
    const source = status === "RESOLVED" ? meeting() : rejected(), target = profile(route === "ESCALATION" ? "Root" : "Peer");
    const body = command(source, target), result = child(source, body, target), waiting = deferred();
    const original = structuredClone(source); let posts = 0;
    const ui = view(async (url, options) => {
      if (url.endsWith("/profiles")) return response(200, { profiles: [target] });
      if (!options.method) return response(200, source);
      posts++; assert.equal(url, "/api/councils/meetings/appeal?session_id=source%2F..%2Fmeeting");
      safeTransport(options, "fresh-appeal-credential"); assert.deepEqual(JSON.parse(options.body), body);
      assert.equal(Object.keys(JSON.parse(options.body)).length, 12);
      assert.equal(ui.get("appeal-token").value, "");
      assert.equal(ui.get("appeal-create").disabled, true);
      return waiting.promise;
    });
    await prepare(ui, source, target, body);
    assert.ok(ui.get("appeal-target").textContent.includes(source.session_id));
    const pending = ui.appeal(); await ui.appeal(); assert.equal(posts, 1);
    waiting.resolve(response(201, result)); await pending;
    assert.equal(ui.get("decision-session").value, result.session_id);
    assert.equal(ui.get("decision-record").textContent, decisionText(result));
    assert.deepEqual(source, original);
    assert.ok(ui.get("decision-record").textContent.includes(body.reason));
    assert.ok(ui.get("decision-record").textContent.includes(JSON.stringify(source.statements.entries[0].statement.text)));
  });
}

test("source MAX_SAFE_INTEGER remains usable because appeal does not advance its revision", async () => {
  const source = meeting({ storage_revision: Number.MAX_SAFE_INTEGER }), target = profile(), body = command(source);
  const result = child(source, body); let sent;
  const ui = view(async (url, options) => {
    if (url.endsWith("/profiles")) return response(200, { profiles: [target] });
    if (!options.method) return response(200, source);
    sent = JSON.parse(options.body); return response(201, result);
  });
  await prepare(ui, source); await ui.appeal();
  assert.equal(sent.expected_source_revision, Number.MAX_SAFE_INTEGER);
  assert.equal(ui.get("decision-record").textContent, decisionText(result));
});

test("missing malformed or nonterminal source data never offers a fresh appeal", async () => {
  const mutations = [
    record => { record.status = "CONVENED"; }, record => { record.status = "CLOSED_NO_QUORUM"; },
    record => { record.context.jurisdiction = null; }, record => { delete record.context.jurisdiction; },
    record => { record.context_digest = "A".repeat(64); }, record => { record.context.motion_digest = "bad"; },
    record => { record.motion_text = null; }, record => { record.decree = null; },
    record => { record.decree.receipt_digest = "a".repeat(64) + "\n"; },
    record => { record.decree.text = "Foreign motion"; }, record => { record.authority_effect = "Execute"; },
    record => { record.ballots = []; }, record => { record.statements = null; },
    ...[0, -1, true, "6", 1.5, Number.MAX_SAFE_INTEGER + 1].map(value => record => { record.storage_revision = value; }),
  ];
  for (const mutate of mutations) {
    const source = meeting(); mutate(source); let posts = 0;
    const ui = view(async (url, options) => {
      if (options.method) posts++;
      return response(200, url.endsWith("/profiles") ? { profiles: [profile()] } : source);
    });
    await ui.load(); ui.choose(profile().profile_id); await ui.open();
    await ui.appeal(); assert.equal(posts, 0);
    assert.equal(ui.get("appeal-form").hidden, true);
  }
});

test("fresh submission requires a declared matching target profile and allowed scope", async () => {
  const mutations = [
    target => { target.council_id = "Council"; }, target => { target.contract_digest = "0".repeat(64); },
    target => { target.policy_id = "other-policy"; }, target => { target.profile_digest = "invalid"; },
    target => { target.jurisdiction.topology_revision = "changed"; }, target => { target.jurisdiction.motion_scope = "deployment"; },
    target => { target.jurisdiction.routes = []; }, target => { target.jurisdiction.councils[2].can_decide = []; },
  ];
  for (const mutate of mutations) {
    const source = meeting(), target = profile(); mutate(target); let posts = 0;
    const ui = view(async (url, options) => {
      if (options.method) posts++;
      return response(200, url.endsWith("/profiles") ? { profiles: [target] } : source);
    });
    await prepare(ui, source, target); await ui.appeal(); assert.equal(posts, 0);
    assert.equal(ui.get("appeal-create").disabled, true);
  }
  const source = meeting(), target = profile("Peer"); let posts = 0;
  const ui = view(async (url, options) => {
    if (options.method) posts++;
    return response(200, url.endsWith("/profiles") ? { profiles: [target] } : source);
  });
  await prepare(ui, source, target, command(source, target, { route_kind: "ESCALATION" }));
  await ui.appeal(); assert.equal(posts, 0);
});

test("invalid exact identifiers UTF8 text and route values refuse before dispatch and clear credentials", async () => {
  const cases = [
    ["child_session_id", "bad?query"], ["child_session_id", "child\n"], ["child_session_id", meeting().session_id],
    ["request_id", "request "], ["request_id", "x".repeat(257)], ["motion_id", "motion\n"],
    ["topic", " "], ["topic", "é".repeat(513)], ["reason", "😀".repeat(2049)],
    ["new_evidence_text", "é".repeat(32769)], ["new_evidence_text", "\ud800"],
    ["reason", "\udfff"], ["topic", "\ud800"], ["new_evidence_text", "\t\n"], ["route_kind", "DELEGATION"],
  ];
  for (const [key, value] of cases) {
    const source = meeting(); let posts = 0;
    const ui = view(async (url, options) => {
      if (options.method) posts++;
      return response(200, url.endsWith("/profiles") ? { profiles: [profile()] } : source);
    });
    await prepare(ui, source); ui.change(INPUTS[key], value); await ui.appeal();
    assert.equal(posts, 0, key); assert.equal(ui.get("appeal-token").value, "", key);
  }
});

test("UTF8 boundary values and normalized textarea content are copied without truncation", async () => {
  const source = meeting(), body = command(source, profile(), { topic: "é".repeat(512), reason: "😀".repeat(2048),
    new_evidence_text: "é".repeat(32768) }); let sent;
  const result = child(source, body);
  const ui = view(async (url, options) => {
    if (url.endsWith("/profiles")) return response(200, { profiles: [profile()] });
    if (!options.method) return response(200, source);
    sent = JSON.parse(options.body); return response(201, result);
  });
  await prepare(ui, source, profile(), body); await ui.appeal();
  assert.deepEqual(sent, body); assert.equal(ui.get("decision-session").value, body.child_session_id);
  const normalized = command(source, profile(), { topic: "Topicline", reason: "Reason\nline\ntail", new_evidence_text: "New\nevidence\ntail" });
  const second = view(async (url, options) => {
    if (url.endsWith("/profiles")) return response(200, { profiles: [profile()] });
    if (!options.method) return response(200, source);
    assert.deepEqual(JSON.parse(options.body), normalized); return response(201, child(source, normalized));
  });
  await prepare(second, source); second.change("appeal-topic", "Topic\r\nline");
  second.change("appeal-reason", "Reason\r\nline\rtail"); second.change("appeal-evidence", "New\r\nevidence\rtail");
  await second.appeal(); assert.equal(second.get("decision-session").value, normalized.child_session_id);
});

test("uncertain network retry pins original bytes source and profile despite all control and catalog edits", async () => {
  const source = meeting(), target = profile(), body = command(source), result = advanced(child(source, body));
  let catalog = [target, profile("Peer")]; const sent = [];
  const ui = view(async (url, options) => {
    if (url.endsWith("/profiles")) return response(200, { profiles: catalog });
    if (!options.method) return response(200, source);
    sent.push(options.body); safeTransport(options, sent.length === 1 ? "fresh-appeal-credential" : "retry-credential");
    if (sent.length === 1) throw new Error("private failed socket sentinel");
    return response(201, result);
  });
  await prepare(ui, source); await ui.appeal();
  assert.equal(sent.length, 1); assert.doesNotMatch(ui.get("appeal-message").textContent, /private failed socket/);
  for (const id of Object.values(INPUTS).filter(id => id !== "appeal-route")) assert.equal(ui.get(id).readOnly, true, id);
  assert.equal(ui.get("appeal-route").disabled, true);
  fill(ui, command(source, profile("Peer"), { child_session_id: "changed", reason: "Edited reason", new_evidence_text: "Edited evidence" }), "");
  await ui.appeal(); assert.equal(sent.length, 1, "Retry still needs a new credential");
  catalog = []; await ui.load(); ui.choose("");
  ui.get("appeal-token").value = "retry-credential"; await ui.appeal();
  assert.equal(sent.length, 2); assert.equal(sent[1], sent[0]); assert.deepEqual(JSON.parse(sent[1]), body);
  assert.equal(ui.get("decision-record").textContent, decisionText(result));
});

test("server refusals and malformed JSON retain one uncertain command for exact retry", async () => {
  for (const failed of [response(409, { detail: { code: "private-server-sentinel" } }), response(200, child(meeting())),
    { ok: true, status: 201, json: async () => { throw new Error("private-json-sentinel"); } }]) {
    const source = meeting(), body = command(source), sent = []; let count = 0;
    const ui = view(async (url, options) => {
      if (url.endsWith("/profiles")) return response(200, { profiles: [profile()] });
      if (!options.method) return response(200, source);
      sent.push(options.body); return count++ === 0 ? failed : response(201, child(source, body));
    });
    await prepare(ui, source); await ui.appeal();
    assert.equal(ui.get("decision-session").value, source.session_id);
    assert.doesNotMatch(ui.get("appeal-message").textContent, /private-/);
    ui.change("appeal-evidence", "Changed after uncertain response"); ui.get("appeal-token").value = "retry";
    await ui.appeal(); assert.equal(sent[1], sent[0]); assert.equal(ui.get("decision-session").value, body.child_session_id);
  }
});

test("acknowledgement binds all command fields source pins target roster and current child shape", async () => {
  const mutations = [
    ...["child_session_id", "request_id", "profile_id", "motion_id", "topic", "reason", "new_evidence_text"]
      .map(key => result => { result.appeal_link.command[key] += "-changed"; }),
    result => { result.appeal_link.command.expected_source_revision++; },
    result => { result.appeal_link.command.profile_digest = "0".repeat(64); },
    result => { result.appeal_link.command.route_kind = "PEER_REVIEW"; },
    result => { result.appeal_link.command.source_context_digest = "0".repeat(64); },
    result => { result.appeal_link.command.source_receipt_digest = "0".repeat(64); },
    result => { result.appeal_link.command.extra = true; },
    result => { result.appeal_link.source.session_id = "another-source"; },
    result => { result.appeal_link.source.storage_revision++; },
    result => { result.appeal_link.source.receipt_digest = "0".repeat(64); },
    result => { result.appeal_link.source.decision.context_digest = "0".repeat(64); },
    result => { result.appeal_link.source.statements.entries[0].statement.text = "Dropped dissent"; },
    result => { result.appeal_link.source.decision.ballots[0].principal_id = "replacement-principal"; },
    result => { result.appeal_link.child_context_digest = "0".repeat(64); },
    result => { result.appeal_link.link_digest = "A".repeat(64); },
    result => { result.context.roster_revision = "replaced-roster"; },
    result => { result.context.seats[0].weight = [2, 1]; },
    result => { result.context.contract_digest = "0".repeat(64); },
    result => { result.status = "RESOLVED"; result.outcome = "SUPPORTED_PROPOSAL";
      result.decree = { text: result.motion_text, receipt_digest: "0".repeat(64) }; },
    result => { result.storage_revision = Number.MAX_SAFE_INTEGER + 1; },
  ];
  for (const mutate of mutations) {
    const source = meeting(), result = child(source); mutate(result); let posts = 0;
    const ui = view(async (url, options) => {
      if (url.endsWith("/profiles")) return response(200, { profiles: [profile()] });
      if (!options.method) return response(200, source);
      posts++; return response(201, result);
    });
    await prepare(ui, source); await ui.appeal(); assert.equal(posts, 1); notAcknowledged(ui, source, result);
  }
});

test("nested appeal custody excludes every ancestor principal and refuses unsafe retained integers", async () => {
  const original = meeting(), peer = profile("Peer");
  const source = advanced(child(original, command(original, peer), peer));
  const body = command(source, profile(), { child_session_id: "grandchild/appeal", request_id: "grandchild-once", motion_id: "grandchild-motion" });
  const safe = advanced(child(source, body), "new-grandchild-principal");
  for (const mode of ["valid", "ancestor-principal", "unsafe-ancestor"]) {
    const result = structuredClone(safe);
    if (mode === "ancestor-principal") result.ballots[0].principal_id = "original-principal";
    if (mode === "unsafe-ancestor") result.appeal_link.source.prior_appeal.source.storage_revision = JSON.parse("9007199254740993");
    const ui = view(async (url, options) => {
      if (url.endsWith("/profiles")) return response(200, { profiles: [profile()] });
      return response(options.method ? 201 : 200, options.method ? result : source);
    });
    await prepare(ui, source, profile(), body); await ui.appeal();
    if (mode === "valid") assert.equal(ui.get("decision-record").textContent, decisionText(result));
    else notAcknowledged(ui, source, result);
  }
  const unsafeSource = withEvidence();
  unsafeSource.fixture_observations[0].command.expected_storage_revision = JSON.parse("9007199254740993");
  let posts = 0;
  const ui = view(async (url, options) => {
    if (options.method) posts++;
    return response(200, url.endsWith("/profiles") ? { profiles: [profile()] } : unsafeSource);
  });
  await prepare(ui, unsafeSource); await ui.appeal();
  assert.equal(posts, 0); assert.equal(ui.get("appeal-form").hidden, true);
});

for (const stage of ["fetch", "json"]) {
  test(`a stale ${stage} completion cannot replace a newer opened source`, async () => {
    const source = meeting(), result = child(source), waiting = deferred(), jsonStarted = deferred();
    const newer = meeting({ topic: "Newer view must win", session_id: "new/source", statements: emptyStatements() });
    let reads = 0;
    const ui = view(async (url, options) => {
      if (url.endsWith("/profiles")) return response(200, { profiles: [profile()] });
      if (!options.method) return response(200, reads++ ? newer : source);
      if (stage === "fetch") return waiting.promise;
      return { ok: true, status: 201, json() { jsonStarted.resolve(); return waiting.promise; } };
    });
    await prepare(ui, source); const pending = ui.appeal();
    if (stage === "json") await jsonStarted.promise;
    ui.get("decision-session").value = newer.session_id; ui.get("decision-token").value = "new-read";
    await ui.open(); const text = ui.get("decision-record").textContent;
    waiting.resolve(stage === "fetch" ? response(201, result) : result); await pending;
    assert.equal(ui.get("decision-record").textContent, text);
    assert.equal(ui.get("decision-session").value, newer.session_id);
    assert.equal(ui.get("appeal-token").value, "");
  });
}

test("a newer configured creation invalidates an in-flight appeal acknowledgement", async () => {
  const source = meeting(), result = child(source), pendingReply = deferred(); let posts = 0;
  const created = { ...result, session_id: "configured-new", appeal_link: null,
    context: { ...result.context }, topic: "Another configured meeting" };
  delete created.context.appeal_binding;
  const ui = view(async (url, options) => {
    if (url.endsWith("/profiles")) return response(200, { profiles: [profile()] });
    if (!options.method) return response(200, source);
    posts++; return url.includes("/appeal?") ? pendingReply.promise : response(201, created);
  });
  await prepare(ui, source); const pending = ui.appeal();
  ui.get("configured-token").value = "new-create"; ui.get("configured-session").value = created.session_id;
  ui.get("configured-topic").value = created.topic; ui.get("configured-motion-id").value = created.context.motion_id;
  ui.get("configured-motion-revision").value = "1"; ui.get("configured-motion-text").value = created.motion_text;
  ui.get("configured-evidence-digest").value = created.context.evidence_digest;
  await ui.create(); assert.equal(posts, 2);
  const displayed = ui.get("decision-record").textContent;
  pendingReply.resolve(response(201, result)); await pending;
  assert.equal(ui.get("decision-record").textContent, displayed);
  assert.equal(ui.get("decision-session").value, created.session_id);
});

test("credentials and source evidence never use browser storage or executable sinks", async () => {
  const priorLocal = Object.getOwnPropertyDescriptor(globalThis, "localStorage");
  const priorSession = Object.getOwnPropertyDescriptor(globalThis, "sessionStorage");
  try {
    for (const key of ["localStorage", "sessionStorage"]) Object.defineProperty(globalThis, key,
      { configurable: true, get() { assert.fail("The appeal form must not access browser storage"); } });
    const source = withEvidence(), result = child(source), ui = view(async (url, options) => {
      if (url.endsWith("/profiles")) return response(200, { profiles: [profile()] });
      return response(options.method ? 201 : 200, options.method ? result : source);
    });
    await prepare(ui, source); await ui.appeal();
    assert.equal(ui.get("decision-record").textContent, decisionText(result));
    assert.equal(ui.get("appeal-token").value, ""); assert.equal(ui.get("configured-token").value, "");
  } finally {
    for (const [key, descriptor] of [["localStorage", priorLocal], ["sessionStorage", priorSession]]) {
      if (descriptor) Object.defineProperty(globalThis, key, descriptor); else delete globalThis[key];
    }
  }
});

test("actual appeal markup exposes the bounded fields and preserves hidden form styling", () => {
  const html = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/decisions.html"), "utf8");
  const css = fs.readFileSync(path.join(__dirname, "../../frontend/web_ui/style.css"), "utf8");
  const form = html.match(/<form\b[^>]*id="appeal-form"[\s\S]*?<\/form>/)?.[0];
  assert.ok(form);
  for (const id of ["appeal-token", "appeal-target", "appeal-create", "appeal-message", ...Object.values(INPUTS)])
    assert.ok(form.includes(`id="${id}"`), id);
  assert.match(form, /value="ESCALATION"/); assert.match(form, /value="PEER_REVIEW"/);
  assert.match(form, /source.*unchanged|unchanged.*source|does not overturn the source/i);
  assert.match(form, /fresh.*vot/i); assert.match(form, /LF|line endings/i);
  assert.doesNotMatch(form, /\son\w+\s*=/i);
  assert.doesNotMatch(form, /type="file"/i);
  assert.match(css, /#appeal-form\[hidden\][^{]*\{[^}]*display:\s*none/s);
});
