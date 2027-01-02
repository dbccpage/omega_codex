"use client";

import { useMemo, useState, useSyncExternalStore } from "react";
import run from "@/lib/demo/recorded_run.json";
import prompts from "@/lib/demo/prompts.json";

// The public demo. No sign-in, no engine call and no model call: every value on
// this page comes from a recorded run committed with the site (lib/demo). The
// guide is scripted text. The visitor's name comes only from ?guest= and is
// shown in the greeting; it is never stored or sent anywhere.

type Step = (typeof run.steps)[number];
type Arm = (typeof run.arms)[number];
type Prompt = (typeof prompts.prompts)[number];

const SEATS: Record<string, { name: string; job: string }> = {
  hella: { name: "Hella", job: "Hygiene scan of the plan. No model." },
  host_native_gates: { name: "Native gates", job: "22 primary gates, 10 intergates and 3 empirical checks, run by the Rust host." },
  azazello: { name: "Azazello", job: "Scope and limits: what the deliverable is, what the caps are." },
  natasha: { name: "Natasha", job: "Carries context forward fast; escalates when something is off." },
  yaroslava: { name: "Yaroslava", job: "Reviews the plan for precise, structured execution." },
  begemot: { name: "Begemot", job: "Generates proposals." },
  jeremy: { name: "Jeremy", job: "The builder: writes the answer file and anchors it to what the code does." },
  koroviev: { name: "Koroviev", job: "Structural critic." },
  annushka: { name: "Annushka", job: "Injects noise and friction to see what breaks." },
  polina: { name: "Polina", job: "Punctures weak claims." },
  woland: { name: "Woland", job: "Terminal gatekeeper: pass, refuse, or keep an open residual." },
  host_acceptance: { name: "Task checker", job: "The task's own acceptance check, run by the host, not by a model." },
  host_ddc_store: { name: "Change record", job: "Stores the run's change record." },
  bezdomny: { name: "Bezdomny", job: "The scribe: turns the run into a lesson for next time." },
  host_digestion: { name: "Digestion", job: "Digests the run report into the record." },
  host_ddc_complete: { name: "Close-out", job: "Closes the change record." },
};

const ARM_NAMES: Record<string, string> = {
  y1_opus55_direct_review_code_claims: "Opus 5.5, one direct call",
  y1_fable51_direct_review_code_claims: "Fable 5.1, one direct call",
  y1b_fable51_direct_review_code_claims: "Fable 5.1, one direct call (retry)",
  y1_woland_sonnet55_quorum3_blind_review_code_claims: "Woland swarm on Sonnet 5.5, blind quorum of 3",
  y1_woland_sonnet55_full_review_code_claims: "Woland swarm on Sonnet 5.5, full retinue",
  y2_preset_all_anthropic_review_code_claims: "Woland on Claude 3.7 Sonnet",
  y2_preset_all_anthropic_review_code_claims_r2: "Woland on Claude 3.7 Sonnet (retry)",
  y2_preset_cross_family_review_code_claims: "Woland, cross-family reviewers",
  y2_preset_cross_family_review_code_claims_r2: "Woland, cross-family reviewers (retry)",
  y2_preset_cheap_falsifiers_review_code_claims: "Woland, cheap falsifiers on Claude 3.5 Sonnet",
  y2_preset_cheap_falsifiers_review_code_claims_r2: "Woland, cheap falsifiers (retry)",
  y2_or_cheap_falsifiers_review_code_claims: "Woland via OpenRouter, cheap falsifiers",
  y2_or_cross_family_review_code_claims: "Woland via OpenRouter, cross-family",
};

const STOPS = [
  { id: "welcome", title: "Welcome" },
  { id: "question", title: "The question" },
  { id: "swarm", title: "Agent loop" },
  { id: "evals", title: "Evals" },
  { id: "trace", title: "Tracing" },
  { id: "context", title: "Context engineering" },
  { id: "answer", title: "The answer" },
  { id: "hood", title: "Under the hood" },
] as const;

function noSubscribe(): () => void {
  return () => {};
}

function cleanGuest(raw: string | null): string | null {
  if (!raw) return null;
  const name = raw.replace(/[^\p{L}\p{M} .'-]/gu, "").trim().slice(0, 40);
  return name.length > 0 ? name : null;
}

function guideText(stop: number, guest: string | null): string[] {
  const hi = guest ? `Welcome, ${guest}.` : "Welcome.";
  switch (stop) {
    case 0:
      return [
        `${hi} I'm the guide for this demo of the Omega Engine, the system Jeremy Carroll has been building since Scientific Games.`,
        "Its center is Woland, an agent harness: a swarm of seats that propose, attack, test and decide, with every step costed, receipted and replayable.",
        "Everything you'll see is a recorded run of the real engine. Nothing is mocked up, and nothing here calls a model while you watch. It is Jeremy's own system and is not yet serving paying users.",
      ];
    case 1:
      return [
        "Here is the task one of the recorded runs was given: a short Python function and nine claims about it. Some are true, some false, one can't be supported from what's given.",
        "Try it yourself before you look at what the swarm did. Tick the claims you would flag.",
      ];
    case 2:
      return [
        "This is the agent loop. Each row is one seat's turn, in order, with the model it ran on and what it cost.",
        "Notice that the seats that review don't get to declare the answer correct. Only the task's own checker, run by the host, decides that. The last two rows are failures the run recorded rather than hid.",
      ];
    case 3:
      return [
        "This is the eval: the same task given to single frontier-model calls and to several Woland configurations, scored against the answer key, with real rated cost and wall time.",
        "On a task this easy, one Opus call wins on cost and time. The swarm costs about 30 times more. Showing that plainly is the point: the harness measures what it adds instead of assuming it.",
      ];
    case 4:
      return [
        "This is tracing. The run left 28 events, each with a content digest, so the run can be replayed and audited.",
        "Press the button and your browser recomputes two of those digests from the recorded text. If they match, the text you are reading is the text the run used.",
      ];
    case 5:
      return [
        "This is context engineering. Before any model sees a prompt, the engine splits it into typed clauses, looks for known prompt defects, and wraps it in an envelope with declared constraints and a response contract.",
        "Pick a prompt. One of them is the Torch Lake bass question. The engine treats it with the same discipline as a contract clause.",
      ];
    case 6:
      return [
        "This is what an answer looks like here. It says what is known, what is not, what it cost against a declared budget, and what it refused.",
        "A system that says 'I don't know this, and here is what it would cost to find out' is the one you can put between people and a model.",
      ];
    default:
      return [
        "Under the hood: the calculation engine is Rust, the web front end is Python and Next.js, and proofs live in Lean 4.",
        guest ? `Thanks for taking the tour, ${guest}. Jeremy would be glad to walk you through the code.` : "Thanks for taking the tour. Jeremy would be glad to walk you through the code.",
      ];
  }
}

function usd(v: string | null | undefined): string {
  if (v === null || v === undefined || v === "") return "not recorded";
  const [whole, frac = ""] = v.split(".");
  const cents = (frac + "0000").slice(0, 4);
  return `$${whole}.${cents}`;
}

const MICRO = BigInt(1000000);
const SIXTY = BigInt(60);
const ZERO = BigInt(0);

// Whole seconds and micro-dollars as integers: the page does no floating-point arithmetic.
function seconds(v: number | null | undefined): string {
  if (v === null || v === undefined) return "not recorded";
  const whole = BigInt(String(v).split(".")[0] || "0");
  return whole < SIXTY ? `${whole} s` : `${whole / SIXTY} min`;
}

function microUsd(v: string | null | undefined): bigint {
  if (!v) return ZERO;
  const [whole, frac = ""] = v.split(".");
  return BigInt(whole || "0") * MICRO + BigInt((frac + "000000").slice(0, 6));
}

function fromMicro(m: bigint): string {
  const whole = m / MICRO;
  const frac = (m % MICRO).toString().padStart(6, "0");
  return `${whole}.${frac}`;
}

async function sha256Hex(text: string): Promise<string> {
  const bytes = new TextEncoder().encode(text);
  const digest = await crypto.subtle.digest("SHA-256", bytes);
  return Array.from(new Uint8Array(digest), (b) => b.toString(16).padStart(2, "0")).join("");
}

function short(hex: string | null | undefined, n = 12): string {
  return hex ? hex.replace(/^sha256:/, "").slice(0, n) : "none";
}

export default function DemoTour() {
  const [stop, setStop] = useState(0);
  // The query string never changes while the page is open, so there is nothing to subscribe to.
  const search = useSyncExternalStore(noSubscribe, () => window.location.search, () => "");
  const guest = useMemo(() => cleanGuest(new URLSearchParams(search).get("guest")), [search]);

  const lines = guideText(stop, guest);
  const last = STOPS.length - 1;

  return (
    <div className="an-page an-page--tool demo-page">
      <header className="demo-hero">
        <p className="an-label">Omega Engine · recorded demo</p>
        <h1>A machine that reasons, on the record.</h1>
        <p className="an-muted demo-lede">Woland is an agent harness: a swarm of seats that propose, attack, test and decide. Every step is costed, receipted and replayable. This tour replays one real run.</p>
      </header>

      <div className="demo-layout">
        <aside className="demo-guide" aria-label="Guide">
          <div className="demo-guide__who">
            <span className="demo-guide__mark" aria-hidden="true">W</span>
            <div>
              <strong>Guide</strong>
              <span className="an-muted demo-small">Scripted. No model is answering.</span>
            </div>
          </div>
          <div className="demo-guide__say" aria-live="polite">
            {lines.map((l, i) => (
              <p key={i}>{l}</p>
            ))}
          </div>
          <div className="demo-guide__nav">
            <button type="button" className="an-btn" onClick={() => setStop((s) => Math.max(0, s - 1))} disabled={stop === 0}>
              Back
            </button>
            <button type="button" className="an-btn an-btn--primary" onClick={() => setStop((s) => Math.min(last, s + 1))} disabled={stop === last}>
              {stop === 0 ? "Start the tour" : "Next"}
            </button>
          </div>
          <ol className="demo-stops">
            {STOPS.map((s, i) => (
              <li key={s.id}>
                <button type="button" className={i === stop ? "demo-stop demo-stop--on" : "demo-stop"} aria-current={i === stop ? "step" : undefined} onClick={() => setStop(i)}>
                  <span className="demo-stop__n">{i + 1}</span>
                  {s.title}
                </button>
              </li>
            ))}
          </ol>
        </aside>

        <section className="demo-stage" aria-label={STOPS[stop].title}>
          {stop === 0 && <Welcome />}
          {stop === 1 && <Question />}
          {stop === 2 && <Swarm />}
          {stop === 3 && <Evals />}
          {stop === 4 && <Trace />}
          {stop === 5 && <Context />}
          {stop === 6 && <Answer />}
          {stop === 7 && <Hood />}
        </section>
      </div>
    </div>
  );
}

function Welcome() {
  const rows = [
    ["Agent loop", "Woland's seats take turns: propose, attack, test, decide.", 3],
    ["Evals", "The same task across models and swarm settings, scored, with real cost.", 4],
    ["Tracing", "Every event carries a digest; your browser can check two of them.", 5],
    ["Context engineering", "Prompts are split, checked for defects and wrapped in a contract.", 6],
    ["Tool layer", "One Rust binary with named actions; refusals are typed values.", 8],
  ] as const;
  return (
    <div className="demo-stack">
      <h2 className="demo-h2">What this tour shows</h2>
      <p>A harness team owns five things. Each has a working part in this engine, and each has a stop on the tour.</p>
      <div className="wb-scroll">
        <table className="demo-table">
          <thead>
            <tr><th>The harness owns</th><th>What you will see</th><th>Stop</th></tr>
          </thead>
          <tbody>
            {rows.map(([a, b, n]) => (
              <tr key={a}><td><strong>{a}</strong></td><td>{b}</td><td className="an-tnum">{n}</td></tr>
            ))}
          </tbody>
        </table>
      </div>
      <p className="an-muted demo-small">Recorded runs only. The run on stops 2 to 5 was recorded on Jeremy&apos;s machine in October 2026; the prompt analyses on stop 6 were recorded from engine commit {short(prompts.recorded.engine_commit, 9)}.</p>
    </div>
  );
}

function splitTask(text: string): { intro: string; code: string; claims: { id: string; text: string }[] } {
  const code = /```python\n([\s\S]*?)```/.exec(text)?.[1] ?? "";
  const intro = text.split("```python")[0].trim();
  const claims = Array.from(text.matchAll(/- `(c\d+)`: (.+)/g), (m) => ({ id: m[1], text: m[2] }));
  return { intro, code, claims };
}

function Question() {
  const task = useMemo(() => splitTask(run.task_text), []);
  const [picked, setPicked] = useState<Record<string, boolean>>({});
  const [checked, setChecked] = useState(false);
  const wrong = new Set([...run.answer_key.false, ...run.answer_key.unsupported]);
  const mine = Object.keys(picked).filter((k) => picked[k]);
  const hits = mine.filter((k) => wrong.has(k)).length;
  const falseAlarms = mine.filter((k) => !wrong.has(k)).length;
  return (
    <div className="demo-stack">
      <h2 className="demo-h2">The question</h2>
      <p>{task.intro}</p>
      <pre className="demo-code">{task.code}</pre>
      <fieldset className="wb-fieldset">
        <legend className="an-label">Flag the claims that are false or not supported</legend>
        {task.claims.map((c) => (
          <label key={c.id} className="demo-claim">
            <input type="checkbox" id={`claim-${c.id}`} checked={Boolean(picked[c.id])} onChange={(e) => { setPicked({ ...picked, [c.id]: e.target.checked }); setChecked(false); }} />
            <span><span className="an-mono">{c.id}</span> {c.text}</span>
            {checked && <span className={wrong.has(c.id) ? "demo-tag demo-tag--bad" : "demo-tag demo-tag--ok"}>{run.answer_key.unsupported.includes(c.id) ? "not supported" : wrong.has(c.id) ? "false" : "true"}</span>}
          </label>
        ))}
      </fieldset>
      <div className="wb-actions">
        <button type="button" className="an-btn an-btn--primary" onClick={() => setChecked(true)}>Check my answer</button>
        {checked && <span role="status"><strong>{hits} of {wrong.size}</strong> wrong claims found, {falseAlarms} true {falseAlarms === 1 ? "claim" : "claims"} flagged.</span>}
      </div>
      <p className="an-muted demo-small">The answer key is the task&apos;s own: c2, c4, c6 and c7 are false, and c9 cannot be supported from the code alone.</p>
    </div>
  );
}

function Swarm() {
  const steps = run.steps as Step[];
  return (
    <div className="demo-stack">
      <h2 className="demo-h2">The agent loop, turn by turn</h2>
      <p>Run <span className="an-mono">{run.run_id.slice(0, 12)}</span>: {steps.length} turns. Budget {usd(run.budget.limit_usd)} and {run.budget.max_calls} calls, stopping at {run.budget.stop_percent}% of the budget.</p>
      <ol className="demo-turns">
        {steps.map((s, i) => {
          const seat = SEATS[s.seat] ?? { name: s.seat, job: "" };
          return (
            <li key={`${s.action_id}-${i}`} className={s.blocked ? "demo-turn demo-turn--bad" : "demo-turn"}>
              <div className="demo-turn__head">
                <strong>{seat.name}</strong>
                <span className="an-muted demo-small">{s.model ?? "host, no model"}</span>
                {s.rated_cost_usd && <span className="an-tnum demo-small">{usd(s.rated_cost_usd)}</span>}
                {s.blocked && <span className="demo-tag demo-tag--bad">failed</span>}
              </div>
              {seat.job && <p className="an-muted demo-small">{seat.job}</p>}
              {s.summary && <p>{s.summary}</p>}
            </li>
          );
        })}
      </ol>
      <p className="an-muted demo-small">Summaries are the seats&apos; own words, as recorded. Local file paths are removed.</p>
    </div>
  );
}

function Evals() {
  const seen = new Set<string>();
  const arms = (run.arms as Arm[]).filter((a) => {
    const key = `${a.label}|${a.rated_cost_usd}|${a.wall_seconds}`;
    if (seen.has(key)) return false;
    seen.add(key);
    return true;
  });
  const quorumAnswer = JSON.parse(run.answer_text) as { flagged_claims: string[] };
  return (
    <div className="demo-stack">
      <h2 className="demo-h2">The eval</h2>
      <p>The same task, nine claims with five to flag, given to single model calls and to Woland in several configurations. Cost is rated from the provider&apos;s published prices.</p>
      <div className="wb-scroll">
        <table className="demo-table">
          <thead>
            <tr><th>Configuration</th><th>Result</th><th className="an-tnum">Calls</th><th className="an-tnum">Cost</th><th className="an-tnum">Time</th></tr>
          </thead>
          <tbody>
            {arms.map((a, i) => {
              const quorum = a.label === "y1_woland_sonnet55_quorum3_blind_review_code_claims";
              const flagged = quorum ? quorumAnswer.flagged_claims.length : a.detected;
              const problems = a.problems && a.problems.length > 0 ? a.problems.join("; ") : "";
              const result = a.checker_exit === 0
                ? `${flagged ?? 5} of 5 found, ${a.false_alarms ?? 0} false alarms`
                : a.checker_exit === 1
                  ? `${a.detected} of 5 found${problems ? `: ${problems}` : ""}`
                  : problems || "no answer";
              return (
                <tr key={i} className={quorum ? "demo-row--focus" : undefined}>
                  <td>{ARM_NAMES[a.label] ?? a.label}</td>
                  <td><span className={a.checker_exit === 0 ? "demo-tag demo-tag--ok" : "demo-tag demo-tag--bad"}>{a.checker_exit === 0 ? "pass" : "fail"}</span> {result}</td>
                  <td className="an-tnum">{a.provider_calls}</td>
                  <td className="an-tnum">{usd(a.rated_cost_usd)}</td>
                  <td className="an-tnum">{seconds(a.wall_seconds)}</td>
                </tr>
              );
            })}
          </tbody>
        </table>
      </div>
      <p><strong>What this says.</strong> On an easy task one frontier call is right, fast and cheap, and the swarm adds cost without adding accuracy. The swarm&apos;s case has to be made on harder tasks, where single calls fail. This table is how that case gets made or refused.</p>
      <p className="an-muted demo-small">The highlighted row is the run shown on stop 3. Its accounting row has no score, so its result is read from the answer file it wrote. Failed attempts stay in the table: a missing answer, a budget stop, or a missed claim.</p>
    </div>
  );
}

function Trace() {
  const [state, setState] = useState<"idle" | "busy" | "done" | "failed">("idle");
  const [results, setResults] = useState<{ name: string; recorded: string; computed: string }[]>([]);
  async function verify() {
    setState("busy");
    try {
      const task = await sha256Hex(run.task_text);
      const answer = await sha256Hex(run.answer_text);
      setResults([
        { name: "Task text", recorded: run.task_sha256, computed: task },
        { name: "Answer file", recorded: run.answer_sha256, computed: answer },
      ]);
      setState("done");
    } catch {
      setState("failed");
    }
  }
  const kinds = run.trace.reduce<Record<string, number>>((acc, e) => ({ ...acc, [e.kind]: (acc[e.kind] ?? 0) + 1 }), {});
  return (
    <div className="demo-stack">
      <h2 className="demo-h2">The trace</h2>
      <p>The run&apos;s event log has {run.trace.length} events: {Object.entries(kinds).map(([k, n]) => `${n} ${k.replaceAll("_", " ")}`).join(", ")}.</p>
      <div className="wb-actions">
        <button type="button" className="an-btn an-btn--primary" onClick={verify} disabled={state === "busy"}>Recompute the digests in my browser</button>
      </div>
      {state === "failed" && <p className="wb-bad">Your browser could not compute SHA-256 here. The recorded digests are still listed below.</p>}
      {state === "done" && (
        <ul className="demo-checks" role="status">
          {results.map((r) => (
            <li key={r.name}>
              <span className={r.recorded === r.computed ? "demo-tag demo-tag--ok" : "demo-tag demo-tag--bad"}>{r.recorded === r.computed ? "match" : "differs"}</span>{" "}
              <strong>{r.name}</strong> <span className="an-mono demo-small">{short(r.computed, 16)}</span>
            </li>
          ))}
        </ul>
      )}
      <div className="wb-scroll">
        <table className="demo-table demo-table--mono">
          <thead><tr><th className="an-tnum">#</th><th>Event</th><th>Content digest</th></tr></thead>
          <tbody>
            {run.trace.map((e) => (
              <tr key={e.sequence}><td className="an-tnum">{e.sequence}</td><td>{e.kind.replaceAll("_", " ")}</td><td>{short(e.content_sha256)}</td></tr>
            ))}
          </tbody>
        </table>
      </div>
    </div>
  );
}

function Context() {
  const all = prompts.prompts as Prompt[];
  const [id, setId] = useState(all[0]?.id ?? "");
  const p = all.find((x) => x.id === id) ?? all[0];
  if (!p) return null;
  return (
    <div className="demo-stack">
      <h2 className="demo-h2">Context engineering</h2>
      <div className="wb-choice" role="radiogroup" aria-label="Sample prompt">
        {all.map((x) => (
          <button key={x.id} type="button" role="radio" aria-checked={x.id === p.id} className={x.id === p.id ? "an-btn an-btn--primary" : "an-btn"} onClick={() => setId(x.id)}>{x.label}</button>
        ))}
      </div>
      <blockquote className="wb-seed">{p.seed}</blockquote>
      <p className="an-muted demo-small">sha256 <span className="an-mono">{short(p.seed_sha256, 16)}</span>, {p.bytes} bytes. Engine status: {p.status}.</p>

      <h3 className="demo-h3">1. Typed clauses</h3>
      <ul className="demo-leaves">
        {p.leaves.map((l) => (
          <li key={l.id}><span className="demo-tag">{l.colour}</span> {l.text}</li>
        ))}
      </ul>

      <h3 className="demo-h3">2. Defects found ({p.witnesses.length}), residual {p.l1_residual}</h3>
      <ul className="demo-leaves">
        {p.witnesses.map((w) => (
          <li key={w.anti_pattern}><span className="an-mono demo-small">{w.anti_pattern}</span> {w.explanation}</li>
        ))}
      </ul>
      {p.operations.map((o) => (
        <p key={o.name} className="demo-small"><strong>Proposed fix:</strong> {o.proposal} <span className="an-muted">The engine proposes; it never rewrites your prompt.</span></p>
      ))}

      <h3 className="demo-h3">3. The envelope a model would receive</h3>
      <pre className="demo-code demo-code--wrap">{p.envelope.organized_text}</pre>
      <details>
        <summary>System instructions</summary>
        <pre className="demo-code demo-code--wrap">{p.envelope.system}</pre>
      </details>
      <p className="an-muted demo-small">Model: {p.model.status.replaceAll("_", " ").toLowerCase()} ({p.model.refusal.message}). Recorded with <span className="an-mono">{prompts.recorded.command}</span>.</p>
    </div>
  );
}

function Answer() {
  const spent = usd(fromMicro((run.steps as Step[]).reduce((sum, s) => sum + microUsd(s.rated_cost_usd), ZERO)));
  return (
    <div className="demo-stack">
      <h2 className="demo-h2">What an answer looks like</h2>
      <div className="demo-answers">
        <div className="demo-answer demo-answer--ok">
          <strong>Known</strong>
          <p>c2, c4, c6, c7 and c9 are flagged. The task&apos;s own checker accepted the answer file, exit status 0.</p>
        </div>
        <div className="demo-answer demo-answer--warn">
          <strong>Not known</strong>
          <p>Whether the swarm beats a single call on harder tasks. On this task it did not, and the eval says so. Two close-out steps failed after the answer was accepted, and they stay on the record.</p>
        </div>
        <div className="demo-answer demo-answer--price">
          <strong>Price</strong>
          <p>{spent} rated across the seats that called a model, against a declared budget of {usd(run.budget.limit_usd)} and {run.budget.max_calls} calls.</p>
        </div>
        <div className="demo-answer demo-answer--bad">
          <strong>Refused</strong>
          <p>An empty prompt is refused with a typed reason: <span className="an-mono">{prompts.refusal_example.output.refusal.code}</span>, &ldquo;{prompts.refusal_example.output.refusal.message}&rdquo;. Content refusals belong to the immune system, which is not wired into this public page yet.</p>
        </div>
      </div>
      <p className="an-muted demo-small">Model output has no authority here. A seat&apos;s reply is a proposal; only a host check can accept it.</p>
    </div>
  );
}

function Hood() {
  const parts = [
    ["Woland", "The agent harness and thinking engine: seats, scenes, 22 gates, budgets, dissent kept on the record."],
    ["Rust engine", "One binary built from about 60 crates: exact arithmetic, prompt pipeline, reasoning mathematics, immune system, certifiers."],
    ["Python front end", "A thin API layer in front of the engine, with controllers, use cases and adapters."],
    ["Lean 4", "Proofs that the contracts say what they claim."],
    ["Event log", "A hash-chained append log; every result names the inputs and the binary that produced it."],
  ] as const;
  return (
    <div className="demo-stack">
      <h2 className="demo-h2">Under the hood</h2>
      <h3 className="demo-h3">Two products on one engine</h3>
      <ul className="demo-leaves">
        <li><strong>Prompt health.</strong> Give it a prompt and get back its health, a fixed version to copy, or a ZIP with the templated prompt, the seed and every operand.</li>
        <li><strong>Budgeted solve.</strong> Give it a prompt and a budget, and it solves as far as the budget goes. What remains is the Anomalon residual, named by its cause: not enough compute, no known answer, or out of time.</li>
      </ul>
      <p className="demo-small">New prompts run first on free small models to mine their hallucinations and the operands that would have caught them, so the engine learns from failure before anyone pays for a large model.</p>
      <h3 className="demo-h3">The parts</h3>
      <dl className="an-dl wb-dl">
        {parts.map(([k, v]) => (
          <div key={k} className="wb-dl__row"><dt>{k}</dt><dd>{v}</dd></div>
        ))}
      </dl>
      <div className="wb-actions">
        <a className="an-btn an-btn--primary" href="/workbench">Try the recorded Prompt Workbench</a>
        <a className="an-btn" href="/about/">About Anomalon</a>
      </div>
    </div>
  );
}
