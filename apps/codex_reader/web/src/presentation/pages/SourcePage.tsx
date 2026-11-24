import { useEffect, useState } from "react";
import { useSearchParams } from "react-router-dom";
import { AlertCircle } from "lucide-react";
import type { SourceBlobView } from "../../domain/models";
import { useReader } from "../context/ReaderContext";

export function SourcePage() {
  const { useCases, setActiveClaimId } = useReader();
  const [params] = useSearchParams();
  const path = params.get("path") ?? "";
  const [blob, setBlob] = useState<SourceBlobView | null>(null);
  const [loading, setLoading] = useState(true);

  useEffect(() => {
    setActiveClaimId(undefined);
    if (!path) {
      setLoading(false);
      return;
    }
    let alive = true;
    setLoading(true);
    useCases.readSource(path).then((res) => {
      if (!alive) return;
      setLoading(false);
      if (res.ok) setBlob(res.value);
    });
    return () => {
      alive = false;
    };
  }, [path, useCases, setActiveClaimId]);

  if (!path) {
    return (
      <div className="codex-card p-6 text-sm" style={{ color: "var(--muted)" }}>
        Pass <code className="font-mono-code">?path=...</code> to inspect a cited source blob.
      </div>
    );
  }

  if (loading) {
    return <div className="h-64 animate-pulse rounded-xl" style={{ backgroundColor: "var(--panel-subtle)" }} />;
  }

  const displayText = blob?.content ?? blob?.headExcerpt ?? null;
  const lines = displayText ? displayText.split("\n") : [];

  return (
    <div className="space-y-4">
      <div className="codex-card p-5">
        <p className="text-xs uppercase tracking-wider" style={{ color: "var(--muted)" }}>
          Snapshot Source Viewer
        </p>
        <h1 className="mt-1 break-all font-mono-code text-lg font-semibold">{path}</h1>
        {blob && (
          <div className="mt-2 flex flex-wrap gap-3 font-mono-code text-xs" style={{ color: "var(--muted)" }}>
            <span>Revision: {blob.snapshotRevision.slice(0, 12)}</span>
            <span>Blob: {blob.gitBlob ?? "not indexed"}</span>
            <span>Size: {blob.byteSize.toLocaleString()} bytes</span>
            <span>Type: {blob.contentType}</span>
          </div>
        )}
      </div>

      {blob?.bodyOmitted && (
        <div
          className="flex items-start gap-2.5 rounded-xl border p-4 text-xs"
          style={{
            borderColor: "var(--status-owed)",
            backgroundColor: "var(--status-owed-bg)",
            color: "var(--ink)",
          }}
        >
          <AlertCircle className="mt-0.5 h-4 w-4 shrink-0" style={{ color: "var(--status-owed)" }} />
          <div>
            {blob.headExcerpt ? (
              <>
                <strong>Body omitted (exceeds 256 KB cap).</strong> Displaying bounded head excerpt
                (first {blob.headExcerptLines} lines). Inspect the full file in Git at{" "}
                <code className="font-mono-code">
                  git show {blob.snapshotRevision.slice(0, 12)}:{blob.path}
                </code>
                .
              </>
            ) : (
              <>
                <strong>File body not stored in reader blob cache.</strong> This path is either not
                cited by an evidence card or omitted from the local preview subset. View directly in
                Git at{" "}
                <code className="font-mono-code">
                  git show {blob.snapshotRevision.slice(0, 12)}:{blob.path}
                </code>
                .
              </>
            )}
          </div>
        </div>
      )}

      {lines.length > 0 && (
        <div className="codex-card overflow-x-auto p-4">
          <table className="w-full border-collapse font-mono-code text-xs leading-relaxed">
            <tbody>
              {lines.map((line, i) => (
                <tr key={i}>
                  <td
                    className="select-none pr-4 text-right align-top"
                    style={{ color: "var(--muted)", width: "3.5rem" }}
                  >
                    {i + 1}
                  </td>
                  <td className="whitespace-pre">{line}</td>
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      )}
    </div>
  );
}
