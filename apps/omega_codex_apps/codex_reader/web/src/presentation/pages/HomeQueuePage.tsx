import { useEffect, useMemo, useState } from "react";
import { Link, useNavigate } from "react-router-dom";
import {
  ChevronLeft,
  ChevronRight,
  ChevronsLeft,
  ChevronsRight,
  ExternalLink,
  X,
} from "lucide-react";
import type { OpenObligationItem, PlaceGroup } from "../../domain/models";
import { useReader } from "../context/ReaderContext";
import { StatusBadge } from "../components/StatusBadge";
import { QueuePlaceChart, RungCoverageChart } from "../charts/CodexCharts";

const PAGE_SIZE = 25;

export function HomeQueuePage() {
  const { useCases, manifest, theme, setActiveClaimId } = useReader();
  const navigate = useNavigate();

  const [placeGroup, setPlaceGroup] = useState<PlaceGroup | "ALL">("SPINE_RUNG");
  const [statusFilter, setStatusFilter] = useState<string>("ALL");
  const [searchTerm, setSearchTerm] = useState("");
  const [items, setItems] = useState<readonly OpenObligationItem[]>([]);
  const [selected, setSelected] = useState<OpenObligationItem | null>(null);
  const [page, setPage] = useState(0);
  const [loading, setLoading] = useState(true);
  const [errorMsg, setErrorMsg] = useState<string | null>(null);
  const [breakdown, setBreakdown] = useState<{
    byPlaceGroup: readonly { readonly placeGroup: string; readonly count: number }[];
    byRungBucket: readonly {
      readonly rung: string;
      readonly derived: number;
      readonly owed: number;
      readonly imagined: number;
    }[];
  }>({ byPlaceGroup: [], byRungBucket: [] });

  useEffect(() => {
    setActiveClaimId(undefined);
    let alive = true;
    useCases.getStatusBreakdown().then((res) => {
      if (alive && res.ok) {
        setBreakdown({
          byPlaceGroup: res.value.byPlaceGroup,
          byRungBucket: res.value.byRungBucket,
        });
      }
    });
    return () => {
      alive = false;
    };
  }, [useCases, setActiveClaimId]);

  useEffect(() => {
    let alive = true;
    setLoading(true);
    setErrorMsg(null);
    useCases
      .listOpenObligations({
        placeGroup,
        statusCategory: statusFilter,
        query: searchTerm,
      })
      .then((res) => {
        if (!alive) return;
        setLoading(false);
        if (!res.ok) {
          setErrorMsg(res.error.message);
          return;
        }
        setItems(res.value);
        setPage(0);
      });
    return () => {
      alive = false;
    };
  }, [useCases, placeGroup, statusFilter, searchTerm]);

  const totalPages = Math.max(1, Math.ceil(items.length / PAGE_SIZE));
  const paged = useMemo(
    () => items.slice(page * PAGE_SIZE, (page + 1) * PAGE_SIZE),
    [items, page]
  );

  return (
    <div className="space-y-6">
      <div className="flex flex-wrap items-end justify-between gap-4">
        <div>
          <h1 className="font-display text-3xl font-semibold tracking-tight">
            Open & Priced Obligations Queue
          </h1>
          <p className="mt-1 text-sm" style={{ color: "var(--muted)" }}>
            Recorded non-discharged <code className="font-mono-code">OWED</code> obligations on
            pinned revision{" "}
            <code className="font-mono-code">{manifest?.gitRevision.slice(0, 12) ?? "—"}</code>.
            Default view surfaces Spine Rungs first; switch tabs for Bands or B-INTAKE.
          </p>
        </div>
        <Link to="/read/R1" className="codex-btn-primary text-sm no-underline">
          Walk Spine R1
        </Link>
      </div>

      {/* KPI Row */}
      <div className="grid grid-cols-1 gap-4 sm:grid-cols-2 lg:grid-cols-4">
        {[
          {
            label: "Total DAG Claims",
            value: manifest ? manifest.nodeCount.toLocaleString() : "—",
            sub: `${manifest ? manifest.edgeCount.toLocaleString() : "—"} typed edges`,
          },
          {
            label: "Non-Discharged OWED",
            value: manifest ? manifest.openObligationCount.toLocaleString() : "—",
            sub: "Open, priced, host terms & unreplayed",
          },
          {
            label: "Tracked DAG Files",
            value: manifest ? manifest.fileCount.toLocaleString() : "—",
            sub: `${manifest?.blobUploadedCount.toLocaleString() ?? "—"} blobs ≤ 256 KB · ${manifest?.blobOmittedCount ?? 0} > 256 KB`,
          },
          {
            label: "Atlas Artifacts Absorbed",
            value: "24 / 24",
            sub: `${manifest?.readingStepCount ?? 0} steps · ${manifest?.tfqmCount.toLocaleString() ?? 0} TFQM · ${manifest?.wallAssetCount ?? 0} walls`,
          },
        ].map((kpi) => (
          <div key={kpi.label} className="codex-card p-5">
            <p className="text-xs font-medium uppercase tracking-wider" style={{ color: "var(--muted)" }}>
              {kpi.label}
            </p>
            <p className="mt-2 font-mono-code text-2xl font-semibold">{kpi.value}</p>
            <p className="mt-1 text-xs" style={{ color: "var(--muted)" }}>
              {kpi.sub}
            </p>
          </div>
        ))}
      </div>

      {/* Charts (strict 1 chart per row per building-data-apps) */}
      <div className="grid grid-cols-1 gap-5">
        {breakdown.byPlaceGroup.length > 0 && (
          <QueuePlaceChart
            data={breakdown.byPlaceGroup}
            theme={theme}
            onSelectGroup={(g) => setPlaceGroup(g as PlaceGroup)}
          />
        )}
        {breakdown.byRungBucket.length > 0 && (
          <RungCoverageChart
            data={breakdown.byRungBucket}
            theme={theme}
            onSelectRung={(r) => navigate(`/read/${r}`)}
          />
        )}
      </div>

      {/* Main content split: table + slide-over detail panel */}
      <div className="flex flex-col gap-5 lg:flex-row">
        <div
          className={`codex-card min-w-0 overflow-hidden transition-all duration-300 ${
            selected ? "lg:w-2/3" : "w-full"
          }`}
        >
          {/* Toolbar */}
          <div
            className="relative z-30 flex flex-wrap items-center justify-between gap-3 border-b p-4"
            style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
          >
            <div className="flex flex-wrap items-center gap-1.5">
              {(
                [
                  ["SPINE_RUNG", "Spine Rungs"],
                  ["BAND", "Bands"],
                  ["INTAKE", "B-INTAKE"],
                  ["UNPLACED", "Unplaced"],
                  ["ALL", "All Open"],
                ] as readonly [PlaceGroup | "ALL", string][]
              ).map(([key, label]) => {
                const active = placeGroup === key;
                return (
                  <button
                    key={key}
                    type="button"
                    onClick={() => setPlaceGroup(key)}
                    className="rounded-md px-2.5 py-1.5 text-xs font-medium transition-colors"
                    style={{
                      backgroundColor: active ? "var(--panel)" : "transparent",
                      color: active ? "var(--accent)" : "var(--muted)",
                      border: active ? "1px solid var(--border)" : "1px solid transparent",
                    }}
                  >
                    {label}
                  </button>
                );
              })}
            </div>

            <div className="flex flex-wrap items-center gap-2">
              <select
                value={statusFilter}
                onChange={(e) => setStatusFilter(e.target.value)}
                className="codex-input text-xs"
                aria-label="Filter by status category"
              >
                <option value="ALL">All OWED Categories</option>
                <option value="OPEN_OBLIGATION">Open Proof Obligation</option>
                <option value="PRICED_OBLIGATION">Priced / Unfreezing Choice</option>
                <option value="SUPPLIED_HOST_TERMS">Supplied Host Terms</option>
                <option value="ARCHIVED_UNREPLAYED">Archived Unreplayed Paper</option>
                <option value="UNRECONSTRUCTED_EMPIRICAL">Unreconstructed Empirical</option>
              </select>
              <input
                type="search"
                value={searchTerm}
                onChange={(e) => setSearchTerm(e.target.value)}
                placeholder="Filter visible queue..."
                className="codex-input w-48 text-xs"
                aria-label="Filter queue text"
              />
            </div>
          </div>

          {errorMsg && (
            <div className="p-4 text-sm" style={{ color: "var(--status-open)" }}>
              {errorMsg}
            </div>
          )}

          {loading ? (
            <div className="space-y-3 p-6">
              {[1, 2, 3, 4].map((n) => (
                <div
                  key={n}
                  className="h-10 animate-pulse rounded"
                  style={{ backgroundColor: "var(--panel-subtle)" }}
                />
              ))}
            </div>
          ) : paged.length === 0 ? (
            <div className="p-8 text-center text-sm" style={{ color: "var(--muted)" }}>
              No rows match this filter in the recorded open set for snapshot{" "}
              <code className="font-mono-code">{manifest?.gitRevision.slice(0, 12)}</code>.
            </div>
          ) : (
            <div className="overflow-x-auto">
              <table className="w-full border-collapse text-left text-sm">
                <thead
                  className="sticky top-0 z-10 border-b text-xs uppercase tracking-wider"
                  style={{
                    backgroundColor: "var(--panel-subtle)",
                    borderColor: "var(--border)",
                    color: "var(--muted)",
                  }}
                >
                  <tr>
                    <th className="px-4 py-3">ID</th>
                    <th className="px-4 py-3">Place</th>
                    <th className="px-4 py-3">Status</th>
                    <th className="px-4 py-3">Title & Statement</th>
                  </tr>
                </thead>
                <tbody>
                  {paged.map((row) => {
                    const isSel = selected?.dagId === row.dagId;
                    return (
                      <tr
                        key={row.dagId}
                        onClick={() => setSelected(row)}
                        className="cursor-pointer border-b transition-colors"
                        style={{
                          borderColor: "var(--border)",
                          backgroundColor: isSel ? "var(--accent-soft)" : "transparent",
                        }}
                      >
                        <td className="whitespace-nowrap px-4 py-3 font-mono-code text-xs font-semibold">
                          <Link
                            to={`/claims/${encodeURIComponent(row.dagId)}`}
                            onClick={(e) => e.stopPropagation()}
                            style={{ color: "var(--accent)" }}
                            className="hover:underline"
                          >
                            {row.dagId}
                          </Link>
                        </td>
                        <td className="whitespace-nowrap px-4 py-3 font-mono-code text-xs">
                          {row.place}
                        </td>
                        <td className="whitespace-nowrap px-4 py-3">
                          <StatusBadge category={row.statusCategory} detail={row.dagStatus} />
                        </td>
                        <td className="px-4 py-3">
                          <div className="font-medium">{row.title}</div>
                          <div
                            className="mt-0.5 line-clamp-1 text-xs"
                            style={{ color: "var(--muted)" }}
                          >
                            {row.statement}
                          </div>
                        </td>
                      </tr>
                    );
                  })}
                </tbody>
              </table>
            </div>
          )}

          {/* Icon-only pagination controls */}
          <div
            className="flex items-center justify-between border-t px-4 py-3 text-xs"
            style={{ borderColor: "var(--border)", color: "var(--muted)" }}
          >
            <span>
              Showing {items.length === 0 ? 0 : page * PAGE_SIZE + 1}–
              {Math.min((page + 1) * PAGE_SIZE, items.length)} of {items.length.toLocaleString()}{" "}
              matching rows
            </span>
            <div className="flex items-center gap-1">
              <button
                type="button"
                onClick={() => setPage(0)}
                disabled={page === 0}
                className="codex-btn-ghost p-1.5"
                aria-label="First page"
              >
                <ChevronsLeft className="h-4 w-4" />
              </button>
              <button
                type="button"
                onClick={() => setPage((p) => Math.max(0, p - 1))}
                disabled={page === 0}
                className="codex-btn-ghost p-1.5"
                aria-label="Previous page"
              >
                <ChevronLeft className="h-4 w-4" />
              </button>
              <span className="px-2 font-mono-code">
                {page + 1} / {totalPages}
              </span>
              <button
                type="button"
                onClick={() => setPage((p) => Math.min(totalPages - 1, p + 1))}
                disabled={page + 1 >= totalPages}
                className="codex-btn-ghost p-1.5"
                aria-label="Next page"
              >
                <ChevronRight className="h-4 w-4" />
              </button>
              <button
                type="button"
                onClick={() => setPage(totalPages - 1)}
                disabled={page + 1 >= totalPages}
                className="codex-btn-ghost p-1.5"
                aria-label="Last page"
              >
                <ChevronsRight className="h-4 w-4" />
              </button>
            </div>
          </div>
        </div>

        {/* Slide-over investigation side panel */}
        {selected && (
          <div className="codex-card h-fit min-w-0 break-words p-5 lg:w-1/3">
            <div className="mb-3 flex items-start justify-between gap-2">
              <div>
                <p className="font-mono-code text-xs" style={{ color: "var(--muted)" }}>
                  {selected.place} · {selected.placeGroup}
                </p>
                <h2 className="font-display text-xl font-semibold">{selected.dagId}</h2>
              </div>
              <button
                type="button"
                onClick={() => setSelected(null)}
                className="codex-btn-ghost p-1"
                aria-label="Close details panel"
              >
                <X className="h-4 w-4" />
              </button>
            </div>
            <div className="mb-3">
              <StatusBadge category={selected.statusCategory} detail={selected.dagStatus} />
            </div>
            <h3 className="text-sm font-semibold">{selected.title}</h3>
            <p
              className="mt-2 break-words rounded-lg border p-3 text-xs leading-relaxed [overflow-wrap:anywhere]"
              style={{
                borderColor: "var(--border)",
                backgroundColor: "var(--panel-subtle)",
              }}
            >
              {selected.statement}
            </p>
            {selected.sourceDocuments.length > 0 && (
              <div className="mt-3">
                <p className="mb-1 text-xs font-medium" style={{ color: "var(--muted)" }}>
                  Source Documents
                </p>
                <ul className="space-y-1 text-xs">
                  {selected.sourceDocuments.slice(0, 5).map((doc) => (
                    <li key={doc}>
                      <Link
                        to={`/source?path=${encodeURIComponent(doc)}`}
                        className="break-all font-mono-code hover:underline"
                        style={{ color: "var(--accent)" }}
                      >
                        {doc}
                      </Link>
                    </li>
                  ))}
                </ul>
              </div>
            )}
            <div className="mt-4 flex flex-wrap gap-2">
              <Link
                to={`/claims/${encodeURIComponent(selected.dagId)}`}
                className="codex-btn-ghost flex items-center gap-1.5 text-xs no-underline"
              >
                Open Claim Card <ExternalLink className="h-3.5 w-3.5" />
              </Link>
              <Link
                to={`/claims/${encodeURIComponent(selected.dagId)}/obligations`}
                className="codex-btn-ghost text-xs no-underline"
              >
                Check Obligations
              </Link>
            </div>
          </div>
        )}
      </div>
    </div>
  );
}
