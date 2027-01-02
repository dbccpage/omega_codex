import { useEffect, useState } from "react";
import { Link } from "react-router-dom";
import ReactMarkdown from "react-markdown";
import remarkGfm from "remark-gfm";
import type { AtlasSectionItem } from "../../domain/models";
import { useReader } from "../context/ReaderContext";

export function AtlasPage() {
  const { useCases, setActiveClaimId } = useReader();
  const [query, setQuery] = useState("");
  const [sections, setSections] = useState<readonly AtlasSectionItem[]>([]);
  const [selected, setSelected] = useState<AtlasSectionItem | null>(null);

  useEffect(() => {
    setActiveClaimId(undefined);
    let alive = true;
    useCases.listAtlasSections(query).then((res) => {
      if (alive && res.ok) {
        setSections(res.value);
        if (!selected && res.value.length > 0) setSelected(res.value[0]);
      }
    });
    return () => {
      alive = false;
    };
  }, [useCases, query, setActiveClaimId]);

  return (
    <div className="space-y-6">
      <div>
        <h1 className="font-display text-3xl font-semibold">Consolidated Atlas Monograph</h1>
        <p className="mt-1 text-sm" style={{ color: "var(--muted)" }}>
          Section-indexed from <code className="font-mono-code">atlas/000-ATLAS-DAG/atlas.md</code> (92 chapters &
          sections). Source prose only; DAG statuses govern.
        </p>
      </div>

      <div className="grid grid-cols-1 gap-5 lg:grid-cols-3">
        <div className="codex-card flex max-h-[72vh] flex-col overflow-hidden">
          <div className="border-b p-3" style={{ borderColor: "var(--border)" }}>
            <input
              type="search"
              value={query}
              onChange={(e) => setQuery(e.target.value)}
              placeholder="Filter sections or claim IDs..."
              className="codex-input w-full text-xs"
            />
          </div>
          <div className="flex-1 overflow-y-auto divide-y" style={{ borderColor: "var(--border)" }}>
            {sections.map((sec) => {
              const isCur = selected?.ordinal === sec.ordinal;
              return (
                <button
                  key={sec.ordinal}
                  type="button"
                  onClick={() => setSelected(sec)}
                  className="block w-full px-4 py-3 text-left text-xs transition-colors"
                  style={{
                    backgroundColor: isCur ? "var(--accent-soft)" : "transparent",
                    color: isCur ? "var(--accent)" : "var(--ink)",
                  }}
                >
                  <div className="font-medium">{sec.heading}</div>
                  <div className="mt-0.5 font-mono-code text-[11px]" style={{ color: "var(--muted)" }}>
                    Lines {sec.lineStart}–{sec.lineEnd} · {sec.referencedIds.length} claim refs
                  </div>
                </button>
              );
            })}
          </div>
        </div>

        <div className="codex-card p-6 lg:col-span-2">
          {selected ? (
            <>
              <p className="font-mono-code text-xs" style={{ color: "var(--muted)" }}>
                atlas/000-ATLAS-DAG/atlas.md · lines {selected.lineStart}–{selected.lineEnd}
              </p>
              <h2 className="font-display mt-1 text-2xl font-semibold">{selected.heading}</h2>

              {selected.referencedIds.length > 0 && (
                <div className="mt-3 flex flex-wrap gap-1.5">
                  {selected.referencedIds.slice(0, 18).map((cid) => (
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

              <div className="mt-4 space-y-2 text-sm leading-relaxed [&>p]:mb-2 [&>ul]:list-disc [&>ul]:pl-5 [&>table]:w-full [&>table]:text-xs [&_th]:border [&_th]:p-2 [&_td]:border [&_td]:p-2">
                <ReactMarkdown remarkPlugins={[remarkGfm]}>{selected.body}</ReactMarkdown>
              </div>
              {selected.bodyTruncated && (
                <p className="mt-4 text-xs" style={{ color: "var(--status-owed)" }}>
                  Section body truncated for preview performance; inspect lines{" "}
                  {selected.lineStart}–{selected.lineEnd} in <code className="font-mono-code">atlas/000-ATLAS-DAG/atlas.md</code>.
                </p>
              )}
            </>
          ) : (
            <p className="text-sm" style={{ color: "var(--muted)" }}>
              Select a section to read.
            </p>
          )}
        </div>
      </div>
    </div>
  );
}
