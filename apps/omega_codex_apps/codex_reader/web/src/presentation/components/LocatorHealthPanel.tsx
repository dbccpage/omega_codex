import { Link } from "react-router-dom";
import type { ArtifactLocator, LocatorHealthStatus } from "../../domain/v2Models";
import { classifyLocatorHealth } from "../../domain/v2Policies";

const HEALTH_STYLE: Record<LocatorHealthStatus, { color: string; bg: string }> = {
  PRESENT: { color: "var(--status-derived)", bg: "var(--status-derived-bg)" },
  MISSING: { color: "var(--status-open)", bg: "var(--status-open-bg)" },
  HASH_MISMATCH: { color: "var(--status-open)", bg: "var(--status-open-bg)" },
  TRUNCATED: { color: "var(--status-owed)", bg: "var(--status-owed-bg)" },
  UNVERIFIED_EXTERNAL: { color: "var(--status-owed)", bg: "var(--status-owed-bg)" },
};

function describeLocator(loc: ArtifactLocator): string {
  switch (loc.kind) {
    case "local_disk":
      return `${loc.path}${loc.line_start ? `:${loc.line_start}` : ""}${loc.symbol ? ` (${loc.symbol})` : ""}`;
    case "git_blob":
      return `${loc.repo}@${loc.commit_sha.slice(0, 8)}:${loc.path}`;
    case "lean_decl":
      return `${loc.file} :: ${loc.module} [${loc.theorems.join(", ")}]`;
    case "rust_check":
      return `${loc.crate}::${loc.target}${loc.test_name ? `::${loc.test_name}` : ""}`;
    case "vector_store":
      return `${loc.provider}/${loc.store_id}/${loc.file_id}${loc.chunk_id ? `#${loc.chunk_id}` : ""}`;
    case "postgres_pgvector":
      return `${loc.dsn_alias}:${loc.schema}.${loc.table}[${loc.primary_key}]`;
    case "graph_db":
      return `${loc.engine}: ${loc.node_uri}`;
    case "object_storage":
      return `${loc.provider}://${loc.bucket}/${loc.storage_key}`;
    case "external_uri":
      return `${loc.scheme}:${loc.identifier} (${loc.uri})`;
  }
}

export function LocatorHealthPanel({
  locators,
  title = "Federated Artifact Locators",
}: {
  readonly locators: readonly ArtifactLocator[];
  readonly title?: string;
}) {
  return (
    <div className="space-y-2">
      <div className="flex items-center justify-between">
        <h3 className="text-xs font-semibold uppercase tracking-wider" style={{ color: "var(--muted)" }}>
          {title} ({locators.length})
        </h3>
      </div>

      {locators.length === 0 ? (
        <p className="text-xs" style={{ color: "var(--muted)" }}>
          No federated locators recorded.
        </p>
      ) : (
        <ul className="space-y-1.5 text-xs">
          {locators.map((loc, idx) => {
            const health = classifyLocatorHealth(loc);
            const colors = HEALTH_STYLE[health];
            const sourcePath =
              loc.kind === "local_disk" || loc.kind === "lean_decl"
                ? loc.kind === "local_disk"
                  ? loc.path
                  : loc.file
                : loc.kind === "git_blob"
                  ? loc.path
                  : loc.kind === "rust_check"
                    ? loc.file
                    : undefined;

            return (
              <li
                key={`${loc.kind}-${loc.role}-${idx}`}
                data-testid="locator-row"
                data-locator-kind={loc.kind}
                data-locator-health={health}
                className="flex flex-wrap items-center justify-between gap-2 rounded-lg border px-2.5 py-2"
                style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
              >
                <div className="min-w-0 flex-1 space-y-0.5">
                  <div className="flex flex-wrap items-center gap-1.5">
                    <span
                      className="rounded px-1.5 py-0.5 font-mono-code text-[10px] font-semibold"
                      style={{ backgroundColor: "var(--panel)", border: "1px solid var(--border)" }}
                    >
                      {loc.kind}
                    </span>
                    <span className="font-mono-code text-[11px]" style={{ color: "var(--muted)" }}>
                      {loc.role}
                    </span>
                  </div>
                  <div className="truncate font-mono-code text-[11px]">
                    {sourcePath ? (
                      <Link
                        to={`/source?path=${encodeURIComponent(sourcePath)}`}
                        className="hover:underline"
                        style={{ color: "var(--accent)" }}
                      >
                        {describeLocator(loc)}
                      </Link>
                    ) : loc.kind === "external_uri" ? (
                      <a
                        href={loc.uri}
                        target="_blank"
                        rel="noreferrer"
                        className="hover:underline"
                        style={{ color: "var(--accent)" }}
                      >
                        {describeLocator(loc)}
                      </a>
                    ) : (
                      <span>{describeLocator(loc)}</span>
                    )}
                  </div>
                </div>
                <span
                  className="rounded px-2 py-0.5 font-mono-code text-[10px] font-semibold"
                  style={{ color: colors.color, backgroundColor: colors.bg }}
                >
                  {health}
                </span>
              </li>
            );
          })}
        </ul>
      )}
    </div>
  );
}
