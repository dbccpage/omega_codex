import { useEffect, useMemo, useState } from "react";
import { Link, useSearchParams } from "react-router-dom";
import { ChevronLeft, ChevronRight } from "lucide-react";
import type { TrackedFileItem } from "../../domain/models";
import { useReader } from "../context/ReaderContext";

const PAGE_SIZE = 40;

export function FilesPage() {
  const { useCases, setActiveClaimId } = useReader();
  const [params] = useSearchParams();
  const [owner, setOwner] = useState(params.get("owner") ?? "");
  const [kind, setKind] = useState("ALL");
  const [query, setQuery] = useState("");
  const [files, setFiles] = useState<readonly TrackedFileItem[]>([]);
  const [page, setPage] = useState(0);
  const [loading, setLoading] = useState(true);

  useEffect(() => {
    setActiveClaimId(undefined);
    let alive = true;
    setLoading(true);
    useCases.listFiles({ owner, kind, query }).then((res) => {
      if (!alive) return;
      setLoading(false);
      if (res.ok) {
        setFiles(res.value);
        setPage(0);
      }
    });
    return () => {
      alive = false;
    };
  }, [useCases, owner, kind, query, setActiveClaimId]);

  const totalPages = Math.max(1, Math.ceil(files.length / PAGE_SIZE));
  const paged = useMemo(() => files.slice(page * PAGE_SIZE, (page + 1) * PAGE_SIZE), [files, page]);

  return (
    <div className="space-y-6">
      <div>
        <h1 className="font-display text-3xl font-semibold">Tracked DAG Files</h1>
        <p className="mt-1 text-sm" style={{ color: "var(--muted)" }}>
          Replaces <code className="font-mono-code">atlas/000-ATLAS-DAG/derivation_files.html</code> &{" "}
          <code className="font-mono-code">derivation_files.tsv</code>. Search by current path,
          earlier relocated path, Git blob SHA, or owning claim ID.
        </p>
      </div>

      <div className="codex-card relative z-30 flex flex-wrap items-center gap-3 p-4">
        <input
          type="search"
          value={query}
          onChange={(e) => setQuery(e.target.value)}
          placeholder="Search path, blob SHA, or earlier path..."
          className="codex-input flex-1 min-w-[220px]"
        />
        <input
          type="text"
          value={owner}
          onChange={(e) => setOwner(e.target.value)}
          placeholder="Owner ID (e.g. DER-52)"
          className="codex-input w-44 font-mono-code text-xs"
        />
        <select
          value={kind}
          onChange={(e) => setKind(e.target.value)}
          className="codex-input text-xs"
          aria-label="Filter file kind"
        >
          <option value="ALL">All File Kinds</option>
          <option value="Markdown">Markdown</option>
          <option value="Evidence and data">Evidence and data</option>
          <option value="Source and other files">Source and other files</option>
        </select>
      </div>

      <div className="codex-card overflow-hidden">
        {loading ? (
          <div className="p-6 text-sm" style={{ color: "var(--muted)" }}>
            Loading file inventory...
          </div>
        ) : (
          <>
            <div className="overflow-x-auto">
              <table className="w-full border-collapse text-left text-xs">
                <thead
                  className="sticky top-0 z-10 border-b uppercase"
                  style={{
                    backgroundColor: "var(--panel-subtle)",
                    borderColor: "var(--border)",
                    color: "var(--muted)",
                  }}
                >
                  <tr>
                    <th className="px-4 py-3">Path</th>
                    <th className="px-4 py-3">Kind</th>
                    <th className="px-4 py-3">Bytes</th>
                    <th className="px-4 py-3">Owners</th>
                  </tr>
                </thead>
                <tbody>
                  {paged.map((f) => (
                    <tr key={f.path} className="border-b" style={{ borderColor: "var(--border)" }}>
                      <td className="px-4 py-2.5">
                        <Link
                          to={`/source?path=${encodeURIComponent(f.path)}`}
                          className="font-mono-code hover:underline"
                          style={{ color: "var(--accent)" }}
                        >
                          {f.path}
                        </Link>
                        <div className="mt-0.5 font-mono-code text-[11px]" style={{ color: "var(--muted)" }}>
                          blob {f.gitBlob.slice(0, 12)}
                          {f.sameBlobPaths > 1 ? ` · ${f.sameBlobPaths} copies` : ""}
                          {f.previousPaths.length > 0 ? ` · moved from ${f.previousPaths[0]}` : ""}
                        </div>
                      </td>
                      <td className="whitespace-nowrap px-4 py-2.5">{f.kind}</td>
                      <td className="whitespace-nowrap px-4 py-2.5 font-mono-code">
                        {f.bytes.toLocaleString()}
                      </td>
                      <td className="px-4 py-2.5">
                        <div className="flex flex-wrap gap-1">
                          {f.ownerIds.slice(0, 6).map((oid) => (
                            <Link
                              key={oid}
                              to={`/claims/${encodeURIComponent(oid)}`}
                              className="rounded px-1.5 py-0.5 font-mono-code text-[11px] hover:underline"
                              style={{ backgroundColor: "var(--panel-subtle)", color: "var(--accent)" }}
                            >
                              {oid}
                            </Link>
                          ))}
                          {f.ownerIds.length > 6 && (
                            <span style={{ color: "var(--muted)" }}>
                              +{f.ownerIds.length - 6} more
                            </span>
                          )}
                        </div>
                      </td>
                    </tr>
                  ))}
                </tbody>
              </table>
            </div>
            <div
              className="flex items-center justify-between border-t px-4 py-3 text-xs"
              style={{ borderColor: "var(--border)", color: "var(--muted)" }}
            >
              <span>{files.length.toLocaleString()} tracked DAG files</span>
              <div className="flex items-center gap-1">
                <button
                  type="button"
                  disabled={page === 0}
                  onClick={() => setPage((p) => p - 1)}
                  className="codex-btn-ghost p-1"
                  aria-label="Previous file page"
                >
                  <ChevronLeft className="h-4 w-4" />
                </button>
                <span className="px-2 font-mono-code">
                  {page + 1} / {totalPages}
                </span>
                <button
                  type="button"
                  disabled={page + 1 >= totalPages}
                  onClick={() => setPage((p) => p + 1)}
                  className="codex-btn-ghost p-1"
                  aria-label="Next file page"
                >
                  <ChevronRight className="h-4 w-4" />
                </button>
              </div>
            </div>
          </>
        )}
      </div>
    </div>
  );
}
