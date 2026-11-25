import { useState } from "react";
import { Link, NavLink, Outlet, useNavigate } from "react-router-dom";
import { format } from "date-fns";
import {
  AlertTriangle,
  BookOpen,
  FileCode2,
  FilePlus2,
  FileText,
  GitCommitHorizontal,
  Globe2,
  History,
  Layers,
  ListChecks,
  LogOut,
  Map as MapIcon,
  MessageSquare,
  Moon,
  Search,
  ShieldCheck,
  Sun,
  SunDim,
} from "lucide-react";
import type { ThemeMode } from "../../domain/models";
import { useReader } from "../context/ReaderContext";
import { ChatPanel } from "../components/ChatPanel";

const NAV_ITEMS = [
  { to: "/", label: "Open Queue", icon: ListChecks, end: true },
  { to: "/explore", label: "Explore DAG", icon: Globe2 },
  { to: "/gaps", label: "Gap Finder", icon: AlertTriangle },
  { to: "/studio/paper", label: "Paper Studio", icon: FileText },
  { to: "/studio/ingest", label: "Ingest Studio", icon: FilePlus2 },
  { to: "/read", label: "Spine Rungs", icon: Layers },
  { to: "/wall", label: "Wall Posters", icon: MapIcon },
  { to: "/search", label: "Search", icon: Search },
  { to: "/files", label: "DAG Files", icon: FileCode2 },
  { to: "/atlas", label: "Atlas", icon: BookOpen },
  { to: "/tfqm", label: "TFQM", icon: GitCommitHorizontal },
  { to: "/changelog", label: "Change Log", icon: History },
  { to: "/provenance", label: "Provenance", icon: ShieldCheck },
];

export function AppShell() {
  const { useCases, theme, setTheme, session, setSession, manifest, chatOpen, setChatOpen } =
    useReader();
  const [quickQuery, setQuickQuery] = useState("");
  const navigate = useNavigate();

  function handleQuickSearch(e: React.FormEvent) {
    e.preventDefault();
    const q = quickQuery.trim();
    if (!q) return;
    navigate(`/search?q=${encodeURIComponent(q)}`);
  }

  async function handleSignOut() {
    await useCases.auth.signOut();
    setSession(null);
  }

  const formattedDate = manifest?.generatedAt
    ? format(new Date(manifest.generatedAt), "MMM dd, yyyy")
    : "";

  return (
    <div className="min-h-screen flex flex-col">
      <header
        className="sticky top-0 z-20 border-b backdrop-blur-sm"
        style={{ backgroundColor: "var(--panel)", borderColor: "var(--border)" }}
      >
        <div className="mx-auto flex max-w-[1760px] flex-wrap items-center justify-between gap-3 px-6 py-3">
          <div className="flex items-center gap-4">
            <Link to="/" className="flex items-baseline gap-2.5 no-underline">
              <span className="font-display text-xl font-semibold tracking-tight" style={{ color: "var(--ink)" }}>
                Omega Codex Reader
              </span>
              {manifest && (
                <span
                  className="rounded-md px-2 py-0.5 font-mono-code text-xs"
                  style={{ backgroundColor: "var(--panel-subtle)", color: "var(--muted)" }}
                  title={`Pinned Git revision ${manifest.gitRevision}`}
                >
                  {manifest.gitRevision.slice(0, 12)}
                </span>
              )}
            </Link>
            {formattedDate && (
              <span className="hidden text-xs xl:inline" style={{ color: "var(--muted)" }}>
                Edition {formattedDate}
              </span>
            )}
          </div>

          <div className="flex flex-wrap items-center gap-2.5">
            <form onSubmit={handleQuickSearch} className="flex items-center gap-1.5">
              <input
                type="search"
                value={quickQuery}
                onChange={(e) => setQuickQuery(e.target.value)}
                placeholder="Jump to DER-52, OWE-05, or search..."
                className="codex-input w-56 sm:w-64"
                aria-label="Quick search"
              />
            </form>

            {/* 3-way theme switcher: Light / Medium / Dark */}
            <div
              className="flex items-center rounded-lg border p-0.5"
              style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
              role="group"
              aria-label="Theme mode"
            >
              {(
                [
                  ["light", "Light", Sun],
                  ["medium", "Medium", SunDim],
                  ["dark", "Dark", Moon],
                ] as readonly [ThemeMode, string, typeof Sun][]
              ).map(([mode, label, Icon]) => {
                const active = theme === mode;
                return (
                  <button
                    key={mode}
                    type="button"
                    onClick={() => setTheme(mode)}
                    className="flex items-center gap-1 rounded-md px-2 py-1 text-xs font-medium transition-colors"
                    style={{
                      backgroundColor: active ? "var(--panel)" : "transparent",
                      color: active ? "var(--accent)" : "var(--muted)",
                    }}
                    aria-pressed={active}
                    title={`${label} theme`}
                  >
                    <Icon className="h-3.5 w-3.5" />
                    <span className="hidden sm:inline">{label}</span>
                  </button>
                );
              })}
            </div>

            <button
              type="button"
              onClick={() => setChatOpen(!chatOpen)}
              className="codex-btn-ghost flex items-center gap-1.5 text-xs"
              aria-expanded={chatOpen}
            >
              <MessageSquare className="h-3.5 w-3.5" style={{ color: "var(--accent)" }} />
              <span>Ask Codex</span>
            </button>

            {session && (
              <button
                type="button"
                onClick={handleSignOut}
                className="codex-btn-ghost flex items-center gap-1 text-xs"
                title={`Signed in as ${session.email} (${session.mode})`}
              >
                <LogOut className="h-3.5 w-3.5" />
                <span className="hidden md:inline">Sign out</span>
              </button>
            )}
          </div>
        </div>

        {/* Navigation strip */}
        <nav
          aria-label="Primary navigation"
          className="mx-auto flex max-w-[1760px] items-center gap-1 overflow-x-auto border-t px-6 py-1.5"
          style={{ borderColor: "var(--border)" }}
        >
          {NAV_ITEMS.map(({ to, label, icon: Icon, end }) => (
            <NavLink
              key={to}
              to={to}
              end={end}
              className={({ isActive }) =>
                `flex items-center gap-1.5 whitespace-nowrap rounded-md px-2.5 py-1.5 text-xs font-medium transition-colors ${
                  isActive ? "font-semibold" : ""
                }`
              }
              style={({ isActive }) => ({
                color: isActive ? "var(--accent)" : "var(--muted)",
                backgroundColor: isActive ? "var(--accent-soft)" : "transparent",
              })}
            >
              <Icon className="h-3.5 w-3.5" />
              {label}
            </NavLink>
          ))}
        </nav>
      </header>

      <main className="mx-auto w-full max-w-[1760px] flex-1 px-6 py-6">
        <Outlet />
      </main>

      <footer
        className="border-t px-6 py-3 text-xs"
        style={{ borderColor: "var(--border)", color: "var(--muted)" }}
      >
        <div className="mx-auto flex max-w-[1760px] flex-wrap items-center justify-between gap-2">
          <span>
            Read-only snapshot reader · Status text comes strictly from{" "}
            <code className="font-mono-code">dag/derivation_dag.json</code> · Never runs Lean or Cargo.
          </span>
          {manifest && (
            <span className="font-mono-code">
              SHA {manifest.gitRevision} · {manifest.nodeCount.toLocaleString()} claims ·{" "}
              {manifest.fileCount.toLocaleString()} DAG files
            </span>
          )}
        </div>
      </footer>

      <ChatPanel />
    </div>
  );
}
