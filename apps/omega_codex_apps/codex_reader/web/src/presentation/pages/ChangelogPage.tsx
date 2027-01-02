import { useEffect, useState } from "react";
import { Link } from "react-router-dom";
import type { ChangelogItem } from "../../domain/models";
import { useReader } from "../context/ReaderContext";

export function ChangelogPage() {
  const { useCases, setActiveClaimId } = useReader();
  const [entries, setEntries] = useState<readonly ChangelogItem[]>([]);
  const [query, setQuery] = useState("");

  useEffect(() => {
    setActiveClaimId(undefined);
    let alive = true;
    useCases.listChangelog().then((res) => {
      if (alive && res.ok) setEntries(res.value);
    });
    return () => {
      alive = false;
    };
  }, [useCases, setActiveClaimId]);

  const q = query.trim().toLowerCase();
  const filtered = q
    ? entries.filter(
        (e) =>
          e.heading.toLowerCase().includes(q) ||
          e.body.toLowerCase().includes(q) ||
          e.referencedIds.some((id) => id.toLowerCase().includes(q))
      )
    : entries;

  return (
    <div className="space-y-6">
      <div>
        <h1 className="font-display text-3xl font-semibold">Atlas Change Log</h1>
        <p className="mt-1 text-sm" style={{ color: "var(--muted)" }}>
          Parsed from <code className="font-mono-code">atlas/000-ATLAS-DAG/atlas_change_log.md</code> (
          {entries.length} recorded entries).
        </p>
      </div>

      <input
        type="search"
        value={query}
        onChange={(e) => setQuery(e.target.value)}
        placeholder="Filter changelog headings, claim IDs, or notes..."
        className="codex-input w-full max-w-md"
      />

      <div className="space-y-3">
        {filtered.slice(0, 60).map((entry) => (
          <div key={entry.ordinal} className="codex-card p-5">
            <div className="flex flex-wrap items-baseline justify-between gap-2">
              <h2 className="text-base font-semibold">{entry.heading}</h2>
              <span className="font-mono-code text-xs" style={{ color: "var(--muted)" }}>
                line {entry.lineStart}
              </span>
            </div>
            {entry.referencedIds.length > 0 && (
              <div className="mt-2 flex flex-wrap gap-1.5">
                {entry.referencedIds.slice(0, 12).map((cid) => (
                  <Link
                    key={cid}
                    to={`/claims/${encodeURIComponent(cid)}`}
                    className="rounded px-2 py-0.5 font-mono-code text-[11px] hover:underline"
                    style={{ backgroundColor: "var(--panel-subtle)", color: "var(--accent)" }}
                  >
                    {cid}
                  </Link>
                ))}
              </div>
            )}
            <p className="mt-2 whitespace-pre-wrap text-xs leading-relaxed" style={{ color: "var(--muted)" }}>
              {entry.body.slice(0, 700)}
              {entry.body.length > 700 ? "..." : ""}
            </p>
          </div>
        ))}
      </div>
    </div>
  );
}
