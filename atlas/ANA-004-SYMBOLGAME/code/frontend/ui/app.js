"use strict";
const $ = (id) => document.getElementById(id);
let session = null;

async function api(path, body) {
  const response = await fetch(path, body === undefined ? {} : {
    method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(body),
  });
  const data = await response.json();
  if (!response.ok) throw new Error(data.error || JSON.stringify(data.detail));
  return data;
}
function say(text, good) {
  $("message").textContent = text;
  $("message").className = good ? "good" : "bad";
}
function rows(table, list) {
  table.replaceChildren(...list.map((cells, i) => {
    const tr = document.createElement("tr");
    tr.append(...cells.map((c) => {
      const td = document.createElement(i ? "td" : "th");
      td.textContent = c;
      return td;
    }));
    return tr;
  }));
}
function render(view) {
  const s = view.state;
  $("status").textContent = s.status;
  $("defect").textContent = s.defect;
  $("minimum").textContent = s.certified_minimum ?? "none";
  rows($("state"), [["vertex", "value"], ...s.vertices.map((v, i) => [v, s.section[i]])]);
  rows($("events"), [["event", "defect", "evidence"], ...view.events.map((e) => [e.event_id, e.defect, e.evidence.kind])]);
  const last = view.events.at(-1);
  $("evidence").textContent = last ? JSON.stringify(last, null, 1) : "No events yet.";
}
function move() {
  const op = $("op").value;
  const text = $("argument").value.trim();
  const list = () => (text ? text.split(",").map((x) => x.trim()) : []);
  if (op === "cut") return { op, section: list() };
  if (op === "verify_dual") return { op, dual: list() };
  if (op === "retract") return { op, target_event_id: text };
  if (op === "assert") return { op, edge_index: 0, claim: text || "0" };
  return { op };
}
function guard(action) {
  return async () => {
    try { await action(); } catch (error) { say(String(error.message), false); }
  };
}
async function preview() {
  if (!session) throw new Error("Start a game first.");
  const result = await api(`/api/sessions/${session}/preview`, { move: move() });
  $("proposal").textContent = JSON.stringify(result.proposal ?? result.refusal, null, 1);
  return result;
}
$("preview").onclick = guard(async () => {
  const r = await preview();
  say(r.proposal ? "This move would be accepted." : `Would be refused: ${r.refusal.code}. ${r.refusal.detail}`, !!r.proposal);
});
$("submit").onclick = guard(async () => {
  const r = await preview();
  let proposal = r.proposal;
  if (!proposal) {
    // Submit it anyway so the refusal is made by the host and recorded in the log.
    const now = await api(`/api/sessions/${session}`);
    proposal = { schema: "sg.proposal/v1", proposer_id: "ui", problem_digest: now.state.problem_digest,
      parent_state_digest: now.state.state_digest, move: move(), claimed_post_state_digest: "none" };
  }
  const done = await api(`/api/sessions/${session}/proposals`, proposal);
  render(done);
  const v = done.verdict;
  say(v.accepted ? `Accepted: ${v.event_id}` : `Refused: ${v.refusal.code}. ${v.refusal.detail}`, v.accepted);
});
$("finish").onclick = guard(async () => {
  if (!session) throw new Error("Start a game first.");
  const found = await api(`/api/sessions/${session}/completion`);
  $("proposal").textContent = JSON.stringify(found, null, 1);
  let accepted = true;
  for (const proposal of found.proposals) {
    const done = await api(`/api/sessions/${session}/proposals`, proposal);
    render(done);
    accepted = accepted && done.verdict.accepted;
  }
  if (!accepted) say("The host refused a proposal from the search.", false);
  else if (found.outcome === "FOUND") say(`Accepted a certificate after ${found.steps} search steps.`, true);
  else say(`The search stopped at its limit of ${found.max_steps} steps. A certificate still exists.`, false);
});
$("load").onclick = guard(async () => {
  const made = await api("/api/sessions", JSON.parse($("problem").value));
  session = made.session_id;
  render(made);
  say("Game started.", true);
});
$("showPrompt").onclick = guard(async () => {
  if (!session) throw new Error("Start a game first.");
  const p = await api(`/api/sessions/${session}/prompt`);
  $("prompt").textContent = `${p.text}\nsha256 ${p.text_sha256}`;
});
$("export").onclick = guard(async () => {
  if (!session) throw new Error("Start a game first.");
  $("record").value = JSON.stringify(await api(`/api/sessions/${session}/export`));
});
$("replay").onclick = guard(async () => {
  const before = session ? (await api(`/api/sessions/${session}`)).log_digest : null;
  const r = await api("/api/sessions/load", JSON.parse($("record").value));
  const refused = r.verdicts.filter((v) => !v.accepted).length;
  $("replayed").textContent = `replayed state ${r.state.state_digest}\n` +
    `same record as the current game: ${before === r.log_digest}\n` +
    `accepted ${r.verdicts.length - refused}, refused ${refused}`;
});
(async () => {
  const examples = await api("/api/examples");
  for (const name of Object.keys(examples)) $("examples").add(new Option(name, name));
  const pick = () => { $("problem").value = JSON.stringify(examples[$("examples").value], null, 1); };
  $("examples").onchange = pick;
  pick();
})();
