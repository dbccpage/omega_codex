"use client";

import Link from "next/link";
import { useMemo, useState } from "react";
import { Chip, Note } from "./ui";
import RunView from "./RunView";
import type { PackageSource } from "./RawFiles";
import { shortHash, text } from "@/lib/workbench/format";
import { RECORDED_ZIP_PATH } from "@/lib/workbench/recorded";
import { summarizeChecks, terminalView } from "@/lib/workbench/summary";
import type { RecordedBundle } from "@/lib/workbench/types";

// The public recorded example. No sign-in and no engine call: it shows a bundle
// the engine produced offline earlier and committed with the site. Nothing here
// ran a model, and the page says so.

const LABELS: Record<string, string> = {
  recorded_correct: "Correct reply",
  recorded_wrong_total: "Wrong total for supplier B",
  recorded_wrong_deadline: "Wrong deadline flag for supplier A",
  recorded_self_approval: "Reply that approves itself",
};

// "bytes 53..57" from an engine span {start_byte, end_byte}; anything else shows nothing.
function spanText(span: unknown): string {
  if (!span || typeof span !== "object") return "";
  const s = span as { start_byte?: unknown; end_byte?: unknown };
  return typeof s.start_byte === "number" && typeof s.end_byte === "number" ? ` · bytes ${s.start_byte}..${s.end_byte}` : "";
}

export default function RecordedDemo({ bundle }: { bundle: RecordedBundle }) {
  const keys = Object.keys(bundle.checks);
  const first = bundle.default_fixture && keys.includes(bundle.default_fixture) ? bundle.default_fixture : (keys[0] ?? null);
  const [fixture, setFixture] = useState<string | null>(first);
  const raw = fixture ? (bundle.checks[fixture] ?? null) : null;
  // The receipt record_demo wrote for this fixture rides with its check.
  const check = raw ? { ...raw, receipt: raw.receipt ?? (fixture ? bundle.receipts?.[fixture] : undefined) ?? null } : null;
  const run = bundle.prepare;
  const zipPath = RECORDED_ZIP_PATH;

  const pkg: PackageSource = useMemo(
    () => ({
      manifest: bundle.package.manifest,
      load: async () => {
        const res = await fetch(zipPath, { cache: "no-store" });
        if (!res.ok) return null;
        return { manifest: bundle.package.manifest, bytes: new Uint8Array(await res.arrayBuffer()) };
      },
    }),
    [bundle, zipPath],
  );

  const summary = summarizeChecks(check?.checks);
  const term = terminalView(check?.terminal ?? run.terminal, check?.detail_code ?? run.detail_code, check ? summary : undefined);
  const rec = bundle.recorded;

  const facts = Array.isArray(run.family?.facts) ? run.family.facts : [];

  return (
    <div className="wb-page">
      <section className="an-hero">
        <div className="an-wrap an-hero__in an-hero__in--solo">
          <div className="an-hero__text">
            <span className="an-eyebrow">Prompt Workbench · recorded example</span>
            <h1>Turn a rough prompt into a structured plan you can inspect, run, and reuse.</h1>
            <p className="an-hero__lede">See what your request needs, what the model must produce, and which checks support the result.</p>
            <div className="an-hero__actions">
              <a className="an-btn an-btn--primary an-btn--lg" href={zipPath} download="supplier-recorded.zip">
                Download this recorded package (ZIP)
              </a>
              <Link className="an-btn an-btn--lg" href="/app/workbench">
                Sign in to run your own prompt
              </Link>
            </div>
            <p className="an-hero__note">Running your own prompt needs a free account. Offline preparation never calls a model; live execution uses your own key and is capped.</p>
          </div>
        </div>
      </section>

      <div className="an-page an-page--tool">
      <div className="an-strip wb-strip" role="note" aria-label="This is a recorded example">
        <Chip tone="mute">recorded example</Chip>
        <span>
          <strong>Recorded example:</strong> produced by the engine offline on <time dateTime={rec.recorded_at}>{rec.recorded_at}</time> from commit <span className="an-mono">{shortHash(rec.engine_commit, 9)}</span>; no model ran.
        </span>
      </div>
      <div className="an-split">
        <div className="an-split__in">
          <section className="wb-stack" aria-label="The request">
            <h2 className="wb-h2">The request</h2>
            <p className="an-muted">This is the example input, kept byte for byte. The host did not change it.</p>
            <blockquote className="wb-seed">{bundle.seed_text}</blockquote>
            <p className="an-muted wb-small">
              sha256 <span className="an-mono">{shortHash(run.seed?.sha256, 16)}…</span>, {text(run.seed?.bytes)} bytes
            </p>
          </section>

          <section className="wb-stack" aria-label="What was done">
            <h2 className="wb-h2">What the host did</h2>
            <p className="an-muted">It compiled a system prompt and a user prompt, listed what your text does not supply, and checked a reply it was given. It did not call a model.</p>
            {facts.length > 0 ? (
              <div className="an-receipt an-receipt--flat">
                <div className="an-receipt__head">
                  <span className="an-receipt__title">Facts read from your text</span>
                  <span className="an-receipt__meta">{text(run.family?.id)}</span>
                </div>
                <dl>
                  {facts.map((f, i) => (
                    <div className="an-receipt__row" key={`${f.name}-${i}`}>
                      <dt>{text(f.name)}</dt>
                      <dd>
                        {f.text !== undefined ? `“${text(f.text)}”` : text(f.value)}
                        {spanText(f.span)}
                      </dd>
                    </div>
                  ))}
                </dl>
                {run.family?.reason && <p className="an-receipt__meta wb-reason">{text(run.family.reason)}</p>}
              </div>
            ) : (
              <p>
                <strong>{run.family?.reason ? text(run.family.reason) : `Chosen: ${text(run.family?.id)}.`}</strong>
              </p>
            )}
          </section>
        </div>

        <div className="an-split__out">
          <section className="wb-stack" aria-label="Recorded result summary">
            <h2 className="wb-h2">Recorded result</h2>
            <div className="wb-chips">
              <Chip tone="mute">{text(run.family?.id)}</Chip>
              <Chip tone="mute">recorded fixture: no model called</Chip>
              <Chip tone={term.tone}>{term.label}</Chip>
            </div>
            {check ? (
              <p role="status">
                <strong>{summary.text}</strong> <span className="an-muted">This is what the host checks examined for the recorded reply “{LABELS[fixture ?? ""] ?? "selected"}”, not a judgment that the answer is right.</span>
              </p>
            ) : (
              <Note>No recorded check is included in this bundle.</Note>
            )}
          </section>

          <RunView
            run={run}
            seedText={bundle.seed_text}
            check={check}
            parent={null}
            idBase="wb-demo"
            recordedChoice={{ value: fixture, options: keys.map((k) => ({ id: k, label: LABELS[k] ?? k })), onSelect: setFixture }}
            pkg={pkg}
          />
        </div>
      </div>
      </div>
    </div>
  );
}
