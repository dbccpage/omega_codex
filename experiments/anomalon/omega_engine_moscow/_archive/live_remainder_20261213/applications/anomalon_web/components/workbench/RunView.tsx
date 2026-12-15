"use client";

import { useState } from "react";
import type { ReactNode } from "react";
import { CodeBlock, Chip, Note, Tabs } from "./ui";
import QuantumView from "./QuantumView";
import RawFiles from "./RawFiles";
import type { PackageSource } from "./RawFiles";
import { diffParts, formatSpan, pretty, residualLabel, residualReading, shortHash, sliceBytes, text } from "@/lib/workbench/format";
import { checkSummaryScope, chipForEvaluator, chipForVerdict, summarizeChecks, terminalView } from "@/lib/workbench/summary";
import { fundingLine, microUsd } from "@/lib/workbench/funding";
import { exactText } from "@/lib/exact";
import type { CheckResponse, Operation, OpRecord, Receipt, Run, Unresolved } from "@/lib/workbench/types";

export const TABS = [
  { id: "prompt", label: "Prompt" },
  { id: "task", label: "Task" },
  { id: "operations", label: "Operations" },
  { id: "checks", label: "Checks" },
  { id: "receipt", label: "Receipt" },
  { id: "quantum", label: "Quantum" },
  { id: "raw", label: "Raw files" },
];

export type FixtureChoice = { id: string; label: string };

export type RunViewProps = {
  run: Run;
  seedText: string | null;
  check: CheckResponse | null;
  parent: Run | null;
  idBase: string;
  busy?: boolean;
  // Signed-in workbench only:
  onApply?: (op: Operation) => void;
  onCheckReply?: (reply: string) => void;
  onCheckFixture?: (id: string) => void;
  fixtures?: FixtureChoice[];
  // Recorded demo only: switch between the recorded checks (no engine call).
  recordedChoice?: { value: string | null; options: FixtureChoice[]; onSelect: (id: string) => void };
  pkg: PackageSource;
  // Lets a parent ask for a tab (for example "Checks" after a check ran).
  requestedTab?: { tab: string; nonce: number } | null;
};

function KV({ items }: { items: [string, ReactNode][] }) {
  return (
    <dl className="an-dl wb-dl">
      {items.map(([k, v]) => (
        <div key={k} className="wb-dl__row">
          <dt>{k}</dt>
          <dd>{v}</dd>
        </div>
      ))}
    </dl>
  );
}

function familyLabel(id: string | undefined): string {
  if (id === "procurement_compare.v1") return "procurement comparison";
  if (id === "generic.v1") return "generic prompt";
  return id ?? "unknown family";
}

function PromptTab({ run }: { run: Run }) {
  const p = run.prompts ?? {};
  const edited = run.edited_seed;
  return (
    <div className="wb-stack">
      <p className="an-muted">
        These are the prompts the host compiled from your text. Your original text is kept byte for byte; any edit shown here is a separate copy.
      </p>
      {p.portable ? <CodeBlock title="Portable prompt (one message for any chat product)" value={p.portable} copyLabel="portable prompt" /> : <p>No portable prompt was returned.</p>}
      {p.system && <CodeBlock title="System prompt" value={p.system} copyLabel="system prompt" />}
      {p.user && <CodeBlock title="User prompt" value={p.user} copyLabel="user prompt" />}
      {edited && (
        <section aria-label="Edited copy of your text" className="wb-stack">
          <h3>Edited copy of your text</h3>
          <Note tone="warn">
            This is a proposed edit applied to a copy. Your original text is unchanged (sha256 {shortHash(run.seed?.sha256)}…). The edited copy is sha256 {shortHash(edited.sha256)}….
          </Note>
          {Array.isArray(edited.diffs) && edited.diffs.length > 0 ? (
            <ul className="wb-diff">
              {edited.diffs.map((d, i) => {
                const part = diffParts(d);
                return (
                  <li key={i}>
                    {part.where && <span className="an-label">{part.where}</span>}
                    {part.before && <span className="wb-diff__del">{part.before}</span>}
                    {part.after && <span className="wb-diff__add">{part.after}</span>}
                  </li>
                );
              })}
            </ul>
          ) : (
            <p className="an-muted">The engine reported no line-level differences.</p>
          )}
          {edited.rule && <p className="an-muted wb-small">{text(edited.rule)}</p>}
          {edited.text && <CodeBlock title="Edited copy" value={edited.text} copyLabel="edited copy" />}
        </section>
      )}
      {run.binding && (
        <section aria-label="Binding" className="wb-stack">
          <h3>Binding</h3>
          <p className="an-muted">The host issues these values and compares a reply against them. The model is told to copy them back; it does not choose them.</p>
          <KV
            items={[
              ["Task id", <span className="an-mono" key="t">{text(run.binding.task_id)}</span>],
              ["Attempt id", <span className="an-mono" key="a">{text(run.binding.attempt_id)}</span>],
              ["Input digest", <span className="an-mono" key="d">{text(run.binding.input_digest)}</span>],
              ["Checker", <span className="an-mono" key="c">{text(run.binding.checker_id)}</span>],
            ]}
          />
        </section>
      )}
    </div>
  );
}

function TaskTab({ run, seedText }: { run: Run; seedText: string | null }) {
  const fam = run.family;
  const facts = fam?.facts ?? [];
  const unresolved = run.unresolved ?? [];
  return (
    <div className="wb-stack">
      <section aria-label="Chosen family" className="wb-stack">
        <p>
          <Chip tone="mute">{fam?.id ?? "no family"}</Chip>
        </p>
        <p>
          <strong>{fam?.reason ? text(fam.reason) : `Chosen: ${familyLabel(fam?.id)}.`}</strong>
        </p>
        <p className="an-muted">
          The host does not understand language. It offers task families, each a fixed compiler over fields it can extract, and says which one it chose. You can force the generic family on the left.
        </p>
      </section>
      <section aria-label="Facts the host read" className="wb-stack">
        <h3>Facts the host read from your text</h3>
        {facts.length === 0 ? (
          <p className="an-muted">No structured facts were extracted. The generic family treats your text as it is.</p>
        ) : (
          <div className="an-scroll">
            <table className="an-table">
              <thead>
                <tr>
                  <th scope="col">Fact</th>
                  <th scope="col" className="n">Value</th>
                  <th scope="col">Where in your text</th>
                </tr>
              </thead>
              <tbody>
                {facts.map((f, i) => {
                  const snippet = seedText ? sliceBytes(seedText, f.span) : null;
                  return (
                    <tr key={`${f.name}-${i}`}>
                      <td className="an-mono">{text(f.name)}</td>
                      <td className="n">{text(f.value)}</td>
                      <td>
                        {formatSpan(f.span)}
                        {snippet !== null && (
                          <>
                            {" "}
                            <q className="wb-quote">{snippet}</q>
                          </>
                        )}
                      </td>
                    </tr>
                  );
                })}
              </tbody>
            </table>
          </div>
        )}
      </section>
      <section aria-label="Unresolved information" className="wb-stack">
        <h3>Unresolved: what your text does not supply</h3>
        {unresolved.length === 0 ? (
          <p className="an-muted">The host declared no unresolved items for this text. That does not mean nothing is missing.</p>
        ) : (
          <ul className="wb-list">
            {unresolved.map((u: Unresolved) => (
              <li key={u.id}>
                <span className="an-mono">{u.id}</span> <Chip tone="warn">unknown</Chip>
                <div>{text(u.question ?? u.reason)}</div>
                {u.consequence && <div className="an-muted">If it stays unknown: {text(u.consequence)}</div>}
              </li>
            ))}
          </ul>
        )}
        <p className="an-muted">Unknown costs are never treated as zero. A reply has to acknowledge every item above.</p>
      </section>
    </div>
  );
}

function OpCard({ op }: { op: OpRecord }) {
  const hostChecked = op.evidence_status === "host_checked";
  return (
    <li className="wb-card">
      <div className="wb-card__head">
        <span className="an-mono wb-id">{op.id}</span>
        {op.status && <Chip tone="mute">{op.status}</Chip>}
        {op.evidence_status && <Chip tone={hostChecked ? "ok" : "warn"}>{hostChecked ? "host-checked" : op.evidence_status === "prompt_only" ? "prompt only: not host-checked" : op.evidence_status}</Chip>}
      </div>
      <p>{text(op.effect_text ?? op.purpose)}</p>
      <details>
        <summary>Types, prerequisites, failure modes and source</summary>
        <KV
          items={[
            ["Purpose", text(op.purpose) || "—"],
            ["Prerequisites", text(op.prerequisites) || "—"],
            ["Input", text(op.input_type) || "—"],
            ["Output", text(op.output_type) || "—"],
            ["Failure modes", text(op.failure_modes) || "—"],
            ["Checker", <span className="an-mono" key="c">{text(op.checker_id) || "none"}</span>],
            ["Source", text(op.source) || "—"],
            ["Authority effect", text(op.authority_effect) || "—"],
          ]}
        />
      </details>
    </li>
  );
}

function Comparison({ run, parent }: { run: Run; parent: Run }) {
  const delta = run.residual?.delta ?? null;
  const parentIds = new Set((parent.unresolved ?? []).map((u) => u.id));
  const ids = new Set((run.unresolved ?? []).map((u) => u.id));
  const added = (run.unresolved ?? []).filter((u) => !parentIds.has(u.id));
  const gone = (parent.unresolved ?? []).filter((u) => !ids.has(u.id));
  return (
    <section aria-label="Compared with the parent run" className="wb-stack">
      <h3>Compared with the parent run</h3>
      <p className="an-muted">
        This run is an edited copy of run <span className="an-mono">{shortHash(parent.run_id, 10)}</span>. The original was not changed.
      </p>
      {delta ? (
        <KV
          items={[
            ["Word-pattern residual", <span key="r"><strong className="an-tnum">{text(delta.before)} → {text(delta.after)}</strong> (before → after, change {text(delta.change)})</span>],
            ["New obligations the edit introduced", delta.introduced && delta.introduced.length ? delta.introduced.join(", ") : "none"],
            ["Patterns cleared", delta.cleared && delta.cleared.length ? delta.cleared.join(", ") : "none"],
            ["Patterns still present", delta.still_present && delta.still_present.length ? delta.still_present.join(", ") : "none"],
            ["New unresolved items", added.length ? added.map((u) => u.id).join(", ") : "none"],
            ["No longer listed", gone.length ? gone.map((u) => u.id).join(", ") : "none"],
          ]}
        />
      ) : (
        <p className="an-muted">The engine reported no before and after residual for this run.</p>
      )}
      <p className="an-muted">
        {delta?.reading ? text(delta.reading) : "A lower residual is a smaller count of word patterns, not proof of a better prompt: check the edit against what you meant, and check the new items above."}
      </p>
    </section>
  );
}

function OpsTab({ run, parent, onApply, busy }: { run: Run; parent: Run | null; onApply?: (op: Operation) => void; busy?: boolean }) {
  const ops = run.ops ?? [];
  const o = run.operads;
  const witnesses = o?.witnesses ?? [];
  const operations = o?.operations ?? [];
  return (
    <div className="wb-stack">
      {parent && <Comparison run={run} parent={parent} />}
      <section aria-label="Selected operations" className="wb-stack">
        <h3>Operations used for this task</h3>
        <p className="an-muted">Only the operations listed here are in the prepared prompt. Entries marked PROPOSED are not yet backed by an independent check.</p>
        {ops.length === 0 ? <p>No operations were selected.</p> : <ul className="wb-list wb-list--cards">{ops.map((op) => <OpCard key={op.id} op={op} />)}</ul>}
      </section>
      <section aria-label="Word-pattern findings" className="wb-stack">
        <h3>Anti-patterns found in your text, and their healthy operations</h3>
        <p>
          <strong>Residual {residualLabel(o?.l1_residual?.value)}.</strong> {residualReading(o?.l1_residual?.value)}
        </p>
        {o?.scope && <p className="an-muted">{o.scope}</p>}
        {witnesses.length === 0 ? (
          <p>These checks found no anti-pattern. That does not make the prompt sound.</p>
        ) : (
          <ul className="wb-list wb-list--cards">
            {witnesses.map((w) => {
              const fixes = operations.filter((x) => x.anti_pattern === w.anti_pattern);
              return (
                <li key={w.anti_pattern} className="wb-card">
                  <div className="wb-card__head">
                    <strong>{text(w.name).replaceAll("_", " ")}</strong>
                    <span className="an-mono wb-id">{w.anti_pattern}</span>
                    <Chip tone="warn">weight {exactText(w.weight)}</Chip>
                  </div>
                  <p>{text(w.explanation)}</p>
                  {w.matched && w.matched.length > 0 && <p className="an-mono wb-small">matched: {w.matched.map((m) => text(m)).join("; ")}</p>}
                  {fixes.map((f) => (
                    <div key={`${f.anti_pattern}-${f.healthy}-${f.at}`} className="wb-fix">
                      <p>
                        <strong>Healthy operation</strong> <span className="an-mono">{f.healthy}</span> {f.name && <>({text(f.name).replaceAll("_", " ")})</>}
                      </p>
                      <p>{text(f.proposal)}</p>
                      <p className="an-muted wb-small">
                        {text(f.signature)} at {text(f.at)}; graft check: {text(f.graft)}
                      </p>
                      {onApply && (
                        <button type="button" className="an-btn" disabled={busy} onClick={() => onApply(f)}>
                          Apply to a copy
                        </button>
                      )}
                    </div>
                  ))}
                </li>
              );
            })}
          </ul>
        )}
        {o?.duality && <p className="an-muted wb-small">{o.duality}</p>}
        {onApply && witnesses.length > 0 && (
          <p className="an-muted">“Apply to a copy” makes a new run with this run as its parent, re-runs the checks on the copy, and shows the residual before and after. Your original text is not changed.</p>
        )}
      </section>
    </div>
  );
}

function originLabel(check: CheckResponse): string {
  if (check.origin === "recorded_fixture") return `a recorded fixture${check.fixture ? ` (${check.fixture})` : ""}; no model produced it`;
  if (check.origin === "model") return "a live model reply (an untrusted proposal)";
  if (check.origin === "pasted" || check.origin === "user_pasted") return "a reply you pasted";
  return check.origin ? check.origin : "not stated by the engine";
}

function acknowledged(run: Run, check: CheckResponse): { id: string; ok: boolean }[] | null {
  const ans = check.typed_answer;
  if (!ans || typeof ans !== "object") return null;
  const list = (ans as Record<string, unknown>).unresolved;
  if (!Array.isArray(list)) return null;
  const got = new Set(list.map((x) => (x && typeof x === "object" ? text((x as Record<string, unknown>).id) : "")));
  return (run.unresolved ?? []).map((u) => ({ id: u.id, ok: got.has(u.id) }));
}

function ChecksTab(p: RunViewProps) {
  const { run, check } = p;
  const [reply, setReply] = useState("");
  const [fixture, setFixture] = useState(p.fixtures?.[0]?.id ?? "");
  const rows = check?.checks ?? [];
  const summary = summarizeChecks(rows);
  const term = terminalView(check?.terminal ?? run.terminal, check?.detail_code ?? run.detail_code, check ? summary : undefined);
  const acks = check ? acknowledged(run, check) : null;
  const ignored = Object.entries(check?.ignored_fields ?? {});
  const canCheck = !!p.onCheckReply || !!p.onCheckFixture;
  return (
    <div className="wb-stack">
      {p.recordedChoice && (
        <section aria-label="Recorded replies" className="wb-stack">
          <h3>Pick a recorded reply to look at</h3>
          <p className="an-muted">These replies were written in advance and checked by the engine offline. No model produced them.</p>
          <div className="wb-choice" role="group" aria-label="Recorded replies">
            {p.recordedChoice.options.map((o) => (
              <button
                key={o.id}
                type="button"
                className={`an-btn ${p.recordedChoice?.value === o.id ? "an-btn--primary" : ""}`}
                aria-pressed={p.recordedChoice?.value === o.id}
                onClick={() => p.recordedChoice?.onSelect(o.id)}
              >
                {o.label}
              </button>
            ))}
          </div>
        </section>
      )}
      {!check ? (
        <Note tone="warn">
          <strong>Not run: no reply has been checked yet.</strong> The prompt is prepared and can be exported. Nothing below has been verified.
        </Note>
      ) : (
        <section aria-label="Result of the host checks" className="wb-stack">
          <div className="an-summary wb-summary" role="status">
            <Chip tone={summary.tone}>{summary.tone === "ok" ? "all accepted" : summary.tone === "bad" ? "failed" : summary.tone === "warn" ? "incomplete" : "none"}</Chip>
            <b>{summary.text}</b>
          </div>
          {check.summary_text && <p className="wb-small">{text(check.summary_text)}</p>}
          <p className="an-muted wb-small">{checkSummaryScope(rows)} These checks establish only the properties named in their predicates.</p>
          <p>
            <Chip tone={term.tone}>{term.label}</Chip> {term.explanation}
            {check.terminal && (
              <span className="an-mono wb-small">
                {" "}
                [{check.terminal}
                {check.detail_code ? ` / ${check.detail_code}` : ""}]
              </span>
            )}
          </p>
          <p className="an-muted">Reply origin: {originLabel(check)}.</p>
        </section>
      )}

      {check && (
        <div className="an-scroll">
          <table className="an-table wb-checks">
            <caption className="an-sr">Host checks, who ran them and the result of each</caption>
            <thead>
              <tr>
                <th scope="col">Check</th>
                <th scope="col">Result</th>
                <th scope="col">Checked by</th>
                <th scope="col">What it tests</th>
                <th scope="col">Expected / observed</th>
              </tr>
            </thead>
            <tbody>
              {rows.map((c) => {
                const v = chipForVerdict(c.verdict);
                const e = chipForEvaluator(c.evaluator_kind);
                return (
                  <tr key={c.check_id}>
                    <th scope="row" className="an-mono">{text(c.check_id)}</th>
                    <td data-label="Result">
                      <Chip tone={v.tone}>{v.label}</Chip>
                    </td>
                    <td data-label="Checked by">
                      <Chip tone={e.tone}>{e.label}</Chip>
                    </td>
                    <td data-label="What it tests">
                      {text(c.predicate)}
                      {c.detail && <div className="an-muted">{text(c.detail)}</div>}
                    </td>
                    <td className="an-mono wb-small" data-label="Expected / observed">
                      {c.expected != null && <div>expected: {text(c.expected)}</div>}
                      {c.observed != null && <div>observed: {text(c.observed)}</div>}
                      {c.expected == null && c.observed == null && "—"}
                    </td>
                  </tr>
                );
              })}
            </tbody>
          </table>
        </div>
      )}

      {check && acks && acks.length > 0 && (
        <section aria-label="Unresolved items acknowledged by the reply" className="wb-stack">
          <h3>Unresolved items and the reply</h3>
          <ul className="wb-list">
            {acks.map((a) => (
              <li key={a.id}>
                <span className="an-mono">{a.id}</span> <Chip tone={a.ok ? "ok" : "bad"}>{a.ok ? "acknowledged in the reply" : "not acknowledged"}</Chip>
              </li>
            ))}
          </ul>
        </section>
      )}

      {check && check.typed_answer !== undefined && check.typed_answer !== null && (
        <CodeBlock title="Typed answer the host read" value={pretty(check.typed_answer)} copyLabel="typed answer" />
      )}
      {check && ignored.length > 0 && (
        <section aria-label="Reply fields the host set aside" className="wb-stack">
          <h3>Reply fields the host set aside unread</h3>
          <p className="an-muted">A reply cannot approve, verify or authorize itself. These fields were isolated and never read, so they changed nothing the host decides. A field that claims verification, approval or authorization is also reported as a rejected no_self_authority check.</p>
          <ul className="wb-list">
            {ignored.map(([path, value]) => (
              <li key={path} className="an-mono">{path}: {text(value)}</li>
            ))}
          </ul>
        </section>
      )}

      {run.unresolved && run.unresolved.length > 0 && !check && (
        <p className="an-muted">Unresolved items for this task are listed under Task. A reply has to acknowledge each of them.</p>
      )}

      {canCheck && (
        <section aria-label="Check a reply" className="wb-stack wb-checkform">
          <h3>Check a reply</h3>
          <p className="an-muted">The host checks a reply against this run only. A reply from another run, or with a changed task id or input digest, is rejected even if it reads correctly.</p>
          {p.onCheckReply && (
            <div className="an-field">
              <label htmlFor={`${p.idBase}-reply`}>Paste a model reply (JSON)</label>
              <textarea id={`${p.idBase}-reply`} className="an-textarea" rows={6} value={reply} onChange={(e) => setReply(e.target.value)} spellCheck={false} />
              <div>
                <button type="button" className="an-btn" disabled={p.busy || reply.trim() === ""} onClick={() => p.onCheckReply?.(reply)}>
                  Check pasted reply
                </button>
              </div>
            </div>
          )}
          {p.onCheckFixture && p.fixtures && p.fixtures.length > 0 && (
            <div className="an-field">
              <label htmlFor={`${p.idBase}-fixture`}>Or run a recorded fixture (no model involved)</label>
              <div className="wb-inline">
                <select id={`${p.idBase}-fixture`} className="an-select" value={fixture} onChange={(e) => setFixture(e.target.value)}>
                  {p.fixtures.map((f) => (
                    <option key={f.id} value={f.id}>
                      {f.label}
                    </option>
                  ))}
                </select>
                <button type="button" className="an-btn" disabled={p.busy || fixture === ""} onClick={() => p.onCheckFixture?.(fixture)}>
                  Check fixture
                </button>
              </div>
            </div>
          )}
        </section>
      )}
    </div>
  );
}

function ReceiptTab({ run, check }: { run: Run; check: CheckResponse | null }) {
  const r: Receipt | null | undefined = check?.receipt ?? run.receipt;
  if (!r) {
    return (
      <Note>
        No receipt yet. The engine writes one when a run is prepared or checked; this run has none to show. Only the host writes a receipt.
      </Note>
    );
  }
  const auth = r.authorization;
  const usage = r.usage;
  return (
    <div className="wb-stack">
      <p className="an-muted">The receipt records what the host did and decided. Only the host writes it; a reply cannot change it.</p>
      <KV
        items={[
          ["Mode", text(r.mode)],
          ["Proposal came from", `${text(r.proposal?.origin)}${r.proposal?.served_by ? ` (served by ${text(r.proposal.served_by)})` : ""}`],
          ["Authorization", `${text(auth?.decision)}${auth?.action ? ` for ${text(auth.action)}` : ""}${auth?.reason ? `: ${text(auth.reason)}` : ""}`],
          ["Checks", text((r.checks as { summary?: unknown } | undefined)?.summary) || "none run"],
          ...(r.funding ? ([["Funding", fundingLine(r.funding)]] as [string, string][]) : []),
          ...(r.funding?.settled_microusd != null ? ([["Cost kept against the daily cap", `${microUsd(r.funding.settled_microusd)} (reserved ${microUsd(r.funding.reserved_microusd)} before the call)`]] as [string, string][]) : []),
          ["Provider calls", `${text(usage?.provider_calls)} made, ${text(usage?.reserved_calls)} reserved, ${text(usage?.outcome_unknown_calls)} with unknown outcome`],
          ["Terminal", `${text(r.terminal) || "none yet"}${r.detail_code ? ` / ${text(r.detail_code)}` : ""}`],
          ["Authority effect", text(r.authority_effect)],
          ["Engine version", text(r.engine_version)],
          ["Parent run", r.parent_run ? <span className="an-mono" key="p">{text(r.parent_run)}</span> : "none"],
        ]}
      />
      <CodeBlock title="Receipt as returned" value={pretty(r)} copyLabel="receipt" />
    </div>
  );
}

export default function RunView(props: RunViewProps) {
  const [tab, setTab] = useState("prompt");
  const [seenNonce, setSeenNonce] = useState<number | null>(null);
  // A parent asking for a tab is applied once per request, during render.
  if (props.requestedTab && props.requestedTab.nonce !== seenNonce) {
    setSeenNonce(props.requestedTab.nonce);
    setTab(props.requestedTab.tab);
  }
  const { run } = props;
  let body: ReactNode;
  switch (tab) {
    case "task":
      body = <TaskTab run={run} seedText={props.seedText} />;
      break;
    case "operations":
      body = <OpsTab run={run} parent={props.parent} onApply={props.onApply} busy={props.busy} />;
      break;
    case "checks":
      body = <ChecksTab {...props} />;
      break;
    case "receipt":
      body = <ReceiptTab run={run} check={props.check} />;
      break;
    case "quantum":
      body = <QuantumView quantum={run.quantum} trajectory={run.trajectory} />;
      break;
    case "raw":
      body = <RawFiles run={run} check={props.check} pkg={props.pkg} />;
      break;
    default:
      body = <PromptTab run={run} />;
  }
  return (
    <Tabs tabs={TABS} active={tab} onChange={setTab} idBase={props.idBase}>
      {body}
    </Tabs>
  );
}
