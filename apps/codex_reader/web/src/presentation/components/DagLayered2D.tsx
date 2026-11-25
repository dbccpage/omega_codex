import * as d3 from "d3";
import type { DagNodeV2, EdgeTransitionV2 } from "../../domain/v2Models";
import {
  CLUSTER_FOCUS_LABEL_CAP,
  SPINE_RUNGS,
  extractRungTier,
  isLargeGraphClusterMode,
  selectClusterRepresentativeNodes,
} from "../../domain/v2Policies";

const BUCKET_FILL: Record<string, string> = {
  DERIVED: "var(--status-derived-bg)",
  OWED: "var(--status-owed-bg)",
  IMAGINED: "var(--status-open-bg)",
};

const BUCKET_STROKE: Record<string, string> = {
  DERIVED: "var(--status-derived)",
  OWED: "var(--status-owed)",
  IMAGINED: "var(--status-open)",
};

export function DagLayered2D({
  nodes,
  edges,
  totalNodeCount,
  activeNodeId,
  selectedEdgeId,
  reducedMotion,
  onSelectNode,
  onSelectEdge,
}: {
  readonly nodes: readonly DagNodeV2[];
  readonly edges: readonly EdgeTransitionV2[];
  readonly totalNodeCount: number;
  readonly activeNodeId: string | null;
  readonly selectedEdgeId: string | null;
  readonly reducedMotion: boolean;
  readonly onSelectNode: (nodeId: string) => void;
  readonly onSelectEdge: (edgeId: string) => void;
}) {
  const clusterMode = isLargeGraphClusterMode(Math.max(totalNodeCount, nodes.length));
  const displayNodes = clusterMode
    ? selectClusterRepresentativeNodes(nodes, edges, activeNodeId ?? undefined, CLUSTER_FOCUS_LABEL_CAP)
    : nodes;

  const width = 980;
  const height = 430;
  const xScale = d3
    .scalePoint<string>()
    .domain([...SPINE_RUNGS])
    .range([76, width - 76]);

  const byRung = new Map<string, DagNodeV2[]>();
  for (const r of SPINE_RUNGS) byRung.set(r, []);
  for (const node of displayNodes) {
    const rung = extractRungTier(node.layer);
    const arr = byRung.get(rung) ?? [];
    arr.push(node);
    byRung.set(rung, arr);
  }

  const coords = new Map<string, { x: number; y: number }>();
  for (const rung of SPINE_RUNGS) {
    const list = byRung.get(rung) ?? [];
    const colX = xScale(rung) ?? 80;
    const count = Math.max(1, list.length);
    const spacing = Math.min(54, 320 / count);
    const startY = 72 + Math.max(0, (320 - (count - 1) * spacing) / 2);
    list.forEach((n, idx) => {
      coords.set(n.id, { x: colX, y: startY + idx * spacing });
    });
  }

  const visibleEdges = edges.filter((e) => coords.has(e.from_id) && coords.has(e.to_id)).slice(0, 260);

  return (
    <div
      className="space-y-2 rounded-xl border p-3"
      style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
      data-reduced-motion={reducedMotion ? "true" : "false"}
      data-auto-rotate="false"
      data-cluster-focus={clusterMode ? "true" : "false"}
    >
      <div className="flex flex-wrap items-center justify-between gap-2 text-xs">
        <span className="font-mono-code font-semibold" style={{ color: "var(--muted)" }}>
          2D Layered Spine Rung DAG (R1–R7)
        </span>
        {clusterMode && (
          <span
            data-testid="dag-cluster-focus"
            className="rounded px-2 py-0.5 font-mono-code text-[11px]"
            style={{ backgroundColor: "var(--accent-soft)", color: "var(--accent)" }}
          >
            Cluster Focus ({displayNodes.length} representative nodes of {Math.max(totalNodeCount, nodes.length)})
          </span>
        )}
      </div>

      {/* Rung summary strip */}
      <div data-testid="rung-summary" className="flex flex-wrap gap-1.5 text-[11px] font-mono-code">
        {SPINE_RUNGS.map((r) => {
          const totalInRung = nodes.filter((n) => extractRungTier(n.layer) === r).length;
          return (
            <span
              key={r}
              className="rounded border px-2 py-0.5"
              style={{ borderColor: "var(--border)", backgroundColor: "var(--panel)", color: "var(--muted)" }}
            >
              {r}: {totalInRung}
            </span>
          );
        })}
      </div>

      <div className="overflow-x-auto rounded-lg border" style={{ borderColor: "var(--border)", backgroundColor: "var(--panel)" }}>
        <svg
          viewBox={`0 0 ${width} ${height}`}
          role="img"
          aria-label="2D Layered R1 to R7 DAG Explorer"
          className="h-[410px] w-full min-w-[720px]"
        >
          <defs>
            <marker
              id="dag2d-arrow"
              viewBox="0 0 10 10"
              refX="9"
              refY="5"
              markerWidth="6"
              markerHeight="6"
              orient="auto-start-reverse"
            >
              <path d="M 0 1 L 10 5 L 0 9 z" fill="var(--accent)" />
            </marker>
          </defs>

          {/* Rung column headers R1..R7 */}
          {SPINE_RUNGS.map((rung) => {
            const cx = xScale(rung) ?? 80;
            return (
              <g key={rung}>
                <line
                  x1={cx}
                  y1={36}
                  x2={cx}
                  y2={height - 16}
                  stroke="var(--border)"
                  strokeDasharray="2 4"
                />
                <text
                  x={cx}
                  y={24}
                  textAnchor="middle"
                  fill="var(--muted)"
                  fontSize="12"
                  fontFamily="var(--font-mono)"
                  fontWeight="600"
                >
                  {rung}
                </text>
              </g>
            );
          })}

          {/* Edges */}
          {visibleEdges.map((edge) => {
            const p1 = coords.get(edge.from_id);
            const p2 = coords.get(edge.to_id);
            if (!p1 || !p2) return null;
            const isBridge = edge.kind === "motivates_bridge" || !edge.is_deductive;
            const isSelected = edge.edge_id === selectedEdgeId;
            const midX = (p1.x + p2.x) / 2;
            const curveY = p1.x === p2.x ? (p1.y + p2.y) / 2 - 28 : (p1.y + p2.y) / 2;
            const d = `M ${p1.x} ${p1.y} Q ${midX} ${curveY} ${p2.x} ${p2.y}`;

            return (
              <g
                key={edge.edge_id}
                onClick={() => onSelectEdge(edge.edge_id)}
                className="cursor-pointer"
              >
                <path
                  d={d}
                  fill="none"
                  stroke="transparent"
                  strokeWidth={16}
                />
                <path
                  d={d}
                  fill="none"
                  data-edge-kind={edge.kind}
                  stroke={isSelected ? "var(--ink)" : isBridge ? "var(--status-owed)" : "var(--accent)"}
                  strokeWidth={isSelected ? 3 : 2}
                  strokeDasharray={isBridge ? "6 4" : undefined}
                  className={
                    isBridge
                      ? "algebrica-bridge-edge"
                      : "algebrica-deductive-edge"
                  }
                  markerEnd="url(#dag2d-arrow)"
                />
                <title>{`${edge.edge_id} (${edge.kind})`}</title>
              </g>
            );
          })}

          {/* Nodes */}
          {displayNodes.map((node, idx) => {
            const pt = coords.get(node.id);
            if (!pt) return null;
            const isActive = node.id === activeNodeId;
            const showLabel = !clusterMode || idx < CLUSTER_FOCUS_LABEL_CAP;
            return (
              <g
                key={node.id}
                data-node-id={node.id}
                onClick={() => onSelectNode(node.id)}
                className="cursor-pointer"
                transform={`translate(${pt.x}, ${pt.y})`}
              >
                <rect
                  x={-44}
                  y={-15}
                  width={88}
                  height={30}
                  rx={7}
                  fill={isActive ? "var(--accent-soft)" : (BUCKET_FILL[node.bucket] ?? "var(--panel)")}
                  stroke={isActive ? "var(--accent)" : (BUCKET_STROKE[node.bucket] ?? "var(--border)")}
                  strokeWidth={isActive ? 2.5 : 1.5}
                />
                {showLabel && (
                  <text
                    data-testid="dag-node-label"
                    x={0}
                    y={4}
                    textAnchor="middle"
                    fill="var(--ink)"
                    fontSize="10"
                    fontFamily="var(--font-mono)"
                    fontWeight={isActive ? "700" : "500"}
                  >
                    {node.id}
                  </text>
                )}
                <title>{`${node.id}: ${node.title}`}</title>
              </g>
            );
          })}
        </svg>
      </div>
    </div>
  );
}
