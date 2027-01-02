"use client";

import { useId, useRef, useState } from "react";
import type { KeyboardEvent, ReactNode } from "react";
import type { Tone } from "@/lib/workbench/summary";

// Small presentational pieces shared by the recorded demo and the signed-in
// workbench. Every string is rendered as a React text node: no HTML from a seed,
// a model reply or the engine is ever interpreted.

export function Chip({ tone, children, title }: { tone: Tone; children: ReactNode; title?: string }) {
  return (
    <span className={`an-chip an-chip--${tone}`} title={title}>
      {children}
    </span>
  );
}

export function CopyButton({ value, label }: { value: string; label: string }) {
  const [state, setState] = useState<"idle" | "copied" | "failed">("idle");
  async function copy() {
    try {
      await navigator.clipboard.writeText(value);
      setState("copied");
    } catch {
      try {
        const ta = document.createElement("textarea");
        ta.value = value;
        ta.setAttribute("readonly", "");
        ta.style.position = "fixed";
        ta.style.opacity = "0";
        document.body.appendChild(ta);
        ta.select();
        const ok = document.execCommand("copy");
        document.body.removeChild(ta);
        setState(ok ? "copied" : "failed");
      } catch {
        setState("failed");
      }
    }
    setTimeout(() => setState("idle"), 2000);
  }
  return (
    <>
      <button type="button" className="an-btn wb-copy" onClick={copy} aria-label={`Copy ${label}`}>
        {state === "copied" ? "Copied" : state === "failed" ? "Copy failed" : "Copy"}
      </button>
      <span className="an-sr" role="status" aria-live="polite">
        {state === "copied" ? `${label} copied` : state === "failed" ? `Could not copy ${label}` : ""}
      </span>
    </>
  );
}

export function CodeBlock({ title, value, copyLabel }: { title?: string; value: string; copyLabel?: string }) {
  const id = useId();
  return (
    <div>
      {title && (
        <h4 className="wb-h4" id={id}>
          {title}
        </h4>
      )}
      <div className="an-code wb-code">
        <pre tabIndex={0} aria-labelledby={title ? id : undefined} className="wb-pre">
          {value}
        </pre>
        <CopyButton value={value} label={copyLabel ?? title ?? "text"} />
      </div>
    </div>
  );
}

export type TabDef = { id: string; label: string };

export function Tabs({
  tabs,
  active,
  onChange,
  children,
  idBase,
}: {
  tabs: TabDef[];
  active: string;
  onChange: (id: string) => void;
  children: ReactNode;
  idBase: string;
}) {
  const refs = useRef<Record<string, HTMLButtonElement | null>>({});
  function onKey(e: KeyboardEvent<HTMLDivElement>) {
    const i = tabs.findIndex((t) => t.id === active);
    let next = -1;
    if (e.key === "ArrowRight") next = (i + 1) % tabs.length;
    else if (e.key === "ArrowLeft") next = (i - 1 + tabs.length) % tabs.length;
    else if (e.key === "Home") next = 0;
    else if (e.key === "End") next = tabs.length - 1;
    if (next >= 0) {
      e.preventDefault();
      onChange(tabs[next].id);
      refs.current[tabs[next].id]?.focus();
    }
  }
  return (
    <div className="wb-tabs">
      <div role="tablist" aria-label="Result sections" className="wb-tablist" onKeyDown={onKey}>
        {tabs.map((t) => (
          <button
            key={t.id}
            ref={(el) => {
              refs.current[t.id] = el;
            }}
            role="tab"
            type="button"
            id={`${idBase}-tab-${t.id}`}
            aria-selected={t.id === active}
            aria-controls={`${idBase}-panel-${t.id}`}
            tabIndex={t.id === active ? 0 : -1}
            className="wb-tab"
            onClick={() => onChange(t.id)}
          >
            {t.label}
          </button>
        ))}
      </div>
      <div role="tabpanel" id={`${idBase}-panel-${active}`} aria-labelledby={`${idBase}-tab-${active}`} className="wb-panel" tabIndex={-1}>
        {children}
      </div>
    </div>
  );
}

export function Note({ children, tone = "accent" }: { children: ReactNode; tone?: "accent" | "warn" | "bad" }) {
  return <div className={`an-callout wb-note wb-note--${tone}`}>{children}</div>;
}

// The authority line every engine result carries (UX-03; decisions D7, D11).
// It shows what the engine reported, verbatim, and grants nothing: model
// output and engine answers are proposals with AuthorityEffect None, machine
// decisions keep the TEST_ONLY ceiling, and authorization stays with the
// owner's merge outside this site. A Woland label such as AUTHORIZED is a
// protocol id, shown as written with its nonclaim; it is not a permit.
export const AUTHORITY_CEILING = "TEST_ONLY";
export const WOLAND_LABEL_NONCLAIM =
  "Woland's label, shown as written. It names the swarm's evaluation result, not permission: it changes no accepted state, and authorization stays with the owner.";

export function AuthorityChip({ effect, wolandLabel }: { effect?: unknown; wolandLabel?: unknown }) {
  const reported = typeof effect === "string" ? effect : null;
  const label = typeof wolandLabel === "string" && wolandLabel !== "" ? wolandLabel : null;
  return (
    <span className="wb-chips" role="note" aria-label="Authority">
      <Chip tone={reported === "None" ? "mute" : "bad"} title="What the engine reported for this result">
        {reported === null ? "AuthorityEffect: not reported" : `AuthorityEffect: ${reported}`}
      </Chip>
      <Chip tone="mute" title="Machine decisions never exceed this ceiling (D7)">
        Ceiling: {AUTHORITY_CEILING}
      </Chip>
      {reported !== null && reported !== "None" && (
        <span className="wb-small wb-bad">The engine reported an authority effect other than None. This site grants nothing either way.</span>
      )}
      {label !== null && (
        <>
          <Chip tone="warn" title={WOLAND_LABEL_NONCLAIM}>
            {label}
          </Chip>
          <span className="wb-small">{WOLAND_LABEL_NONCLAIM}</span>
        </>
      )}
    </span>
  );
}
