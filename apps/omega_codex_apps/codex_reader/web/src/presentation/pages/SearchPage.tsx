import { useEffect, useState } from "react";
import { Link, useSearchParams } from "react-router-dom";
import type { SearchHit } from "../../domain/models";
import { useReader } from "../context/ReaderContext";
import { StatusBadge } from "../components/StatusBadge";

export function SearchPage() {
  const { useCases, setActiveClaimId } = useReader();
  const [params, setParams] = useSearchParams();
  const initialQ = params.get("q") ?? "";
  const [query, setQuery] = useState(initialQ);
  const [hits, setHits] = useState<readonly SearchHit[]>([]);
  const [loading, setLoading] = useState(false);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);

  useEffect(() => {
    setActiveClaimId(undefined);
    const q = params.get("q") ?? "";
    setQuery(q);
    if (!q.trim()) {
      setHits([]);
      return;
    }
    let alive = true;
    setLoading(true);
    setErrorMsg(null);
    useCases.searchClaims(q, 20).then((res) => {
      if (!alive) return;
      setLoading(false);
      if (!res.ok) {
        setErrorMsg(res.error.message);
        return;
      }
      setHits(res.value);
    });
    return () => {
      alive = false;
    };
  }, [params, useCases, setActiveClaimId]);

  function handleSubmit(e: React.FormEvent) {
    e.preventDefault();
    setParams(query.trim() ? { q: query.trim() } : {});
  }

  return (
    <div className="space-y-6">
      <div>
        <h1 className="font-display text-3xl font-semibold">Search Claims</h1>
        <p className="mt-1 text-sm" style={{ color: "var(--muted)" }}>
          Exact ID match sorts first, followed by full-text search over code, title, and statement
          (top 20 rows).
        </p>
      </div>

      <form onSubmit={handleSubmit} className="codex-card flex flex-wrap gap-2 p-4">
        <input
          type="search"
          value={query}
          onChange={(e) => setQuery(e.target.value)}
          placeholder="Try DER-52, OWE-05, glues_iff_class_zero, holonomy..."
          className="codex-input flex-1 min-w-[220px]"
          aria-label="Search claims"
        />
        <button type="submit" disabled={loading} className="codex-btn-primary text-sm">
          {loading ? "Searching..." : "Search"}
        </button>
      </form>

      {errorMsg && (
        <div className="codex-card p-4 text-sm" style={{ color: "var(--status-open)" }}>
          {errorMsg}
        </div>
      )}

      <div className="codex-card overflow-hidden">
        {hits.length === 0 ? (
          <div className="p-6 text-sm" style={{ color: "var(--muted)" }}>
            {params.get("q")
              ? `No matching claims found for "${params.get("q")}".`
              : "Enter a claim ID or phrase to search the snapshot."}
          </div>
        ) : (
          <table className="w-full border-collapse text-left text-sm">
            <thead
              className="sticky top-0 z-10 border-b text-xs uppercase"
              style={{
                backgroundColor: "var(--panel-subtle)",
                borderColor: "var(--border)",
                color: "var(--muted)",
              }}
            >
              <tr>
                <th className="px-4 py-3">ID</th>
                <th className="px-4 py-3">Match</th>
                <th className="px-4 py-3">Place</th>
                <th className="px-4 py-3">Status</th>
                <th className="px-4 py-3">Title</th>
              </tr>
            </thead>
            <tbody>
              {hits.map((h) => (
                <tr key={h.id} className="border-b" style={{ borderColor: "var(--border)" }}>
                  <td className="whitespace-nowrap px-4 py-3 font-mono-code text-xs font-semibold">
                    <Link
                      to={`/claims/${encodeURIComponent(h.id)}`}
                      className="hover:underline"
                      style={{ color: "var(--accent)" }}
                    >
                      {h.id}
                    </Link>
                  </td>
                  <td className="whitespace-nowrap px-4 py-3 font-mono-code text-xs" style={{ color: "var(--muted)" }}>
                    {h.matchKind}
                  </td>
                  <td className="whitespace-nowrap px-4 py-3 font-mono-code text-xs">{h.place}</td>
                  <td className="whitespace-nowrap px-4 py-3">
                    <StatusBadge category={h.statusCategory} detail={h.statusDetail} />
                  </td>
                  <td className="px-4 py-3 text-xs">{h.title}</td>
                </tr>
              ))}
            </tbody>
          </table>
        )}
      </div>
    </div>
  );
}
