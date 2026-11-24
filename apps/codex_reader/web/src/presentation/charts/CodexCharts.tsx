import ReactECharts from "echarts-for-react";
import type { ThemeMode } from "../../domain/models";

interface RungBarDatum {
  readonly rung: string;
  readonly derived: number;
  readonly owed: number;
  readonly imagined: number;
}

export function RungCoverageChart({
  data,
  theme,
  onSelectRung,
}: {
  readonly data: readonly RungBarDatum[];
  readonly theme: ThemeMode;
  readonly onSelectRung?: (rung: string) => void;
}) {
  const isDark = theme === "dark";
  const ink = isDark ? "#e5e7eb" : "#173a37";
  const muted = isDark ? "#94a3a8" : "#526466";
  const gridBorder = isDark ? "#242933" : "#dce3e0";

  const option = {
    backgroundColor: "transparent",
    color: [isDark ? "#34d399" : "#26745d", isDark ? "#fbbf24" : "#94651c", isDark ? "#94a3b8" : "#64748b"],
    tooltip: {
      trigger: "axis",
      axisPointer: { type: "shadow" },
      backgroundColor: isDark ? "rgba(17,19,24,0.96)" : "rgba(255,255,255,0.96)",
      borderColor: gridBorder,
      textStyle: { color: ink, fontFamily: "DM Sans, sans-serif", fontSize: 12 },
    },
    legend: {
      top: 0,
      right: 8,
      textStyle: { color: muted, fontFamily: "DM Sans, sans-serif", fontSize: 12 },
    },
    grid: { left: 48, right: 20, top: 36, bottom: 32 },
    xAxis: {
      type: "category",
      data: data.map((d) => d.rung),
      axisLabel: { color: ink, fontFamily: "JetBrains Mono, monospace" },
      axisLine: { lineStyle: { color: gridBorder } },
    },
    yAxis: {
      type: "value",
      axisLabel: { color: muted },
      splitLine: { lineStyle: { color: gridBorder, type: "dashed" } },
    },
    series: [
      { name: "DERIVED", type: "bar", stack: "bucket", data: data.map((d) => d.derived), barMaxWidth: 44 },
      { name: "OWED", type: "bar", stack: "bucket", data: data.map((d) => d.owed), barMaxWidth: 44 },
      { name: "IMAGINED", type: "bar", stack: "bucket", data: data.map((d) => d.imagined), barMaxWidth: 44 },
    ],
  };

  return (
    <div className="codex-card p-5">
      <div className="mb-3 flex flex-wrap items-center justify-between gap-2">
        <div>
          <h3 className="text-base font-semibold">Spine Rungs (R1–R7) by Bucket</h3>
          <p className="text-xs" style={{ color: "var(--muted)" }}>
            Click any rung bar to open its ordered reading path and priced micro-steps.
          </p>
        </div>
      </div>
      <ReactECharts
        option={option}
        style={{ height: 240, width: "100%" }}
        onEvents={
          onSelectRung
            ? {
                click: (params: { name?: string }) => {
                  if (params.name) onSelectRung(params.name);
                },
              }
            : undefined
        }
      />
    </div>
  );
}

export function QueuePlaceChart({
  data,
  theme,
  onSelectGroup,
}: {
  readonly data: readonly { readonly placeGroup: string; readonly count: number }[];
  readonly theme: ThemeMode;
  readonly onSelectGroup?: (group: string) => void;
}) {
  const isDark = theme === "dark";
  const ink = isDark ? "#e5e7eb" : "#173a37";
  const muted = isDark ? "#94a3a8" : "#526466";
  const gridBorder = isDark ? "#242933" : "#dce3e0";

  const labels: Record<string, string> = {
    SPINE_RUNG: "Spine Rungs (R1–R7)",
    BAND: "Thematic Bands (B-*)",
    INTAKE: "Intake Queue (B-INTAKE)",
    UNPLACED: "Unplaced",
  };

  const option = {
    backgroundColor: "transparent",
    color: [isDark ? "#22a6b3" : "#0d6e78"],
    tooltip: {
      trigger: "axis",
      axisPointer: { type: "shadow" },
      backgroundColor: isDark ? "rgba(17,19,24,0.96)" : "rgba(255,255,255,0.96)",
      borderColor: gridBorder,
      textStyle: { color: ink, fontFamily: "DM Sans, sans-serif", fontSize: 12 },
    },
    grid: { left: 170, right: 32, top: 14, bottom: 26 },
    xAxis: {
      type: "value",
      axisLabel: { color: muted },
      splitLine: { lineStyle: { color: gridBorder, type: "dashed" } },
    },
    yAxis: {
      type: "category",
      data: data.map((d) => labels[d.placeGroup] ?? d.placeGroup),
      axisLabel: { color: ink, fontSize: 12 },
      axisLine: { lineStyle: { color: gridBorder } },
    },
    series: [
      {
        name: "Non-discharged OWED",
        type: "bar",
        data: data.map((d) => ({ value: d.count, rawGroup: d.placeGroup })),
        barMaxWidth: 26,
        itemStyle: { borderRadius: [0, 6, 6, 0] },
      },
    ],
  };

  return (
    <div className="codex-card p-5">
      <div className="mb-2">
        <h3 className="text-base font-semibold">Open & Priced Obligations by Placement Tier</h3>
        <p className="text-xs" style={{ color: "var(--muted)" }}>
          Separates spine-rung debts from the 2,066 B-INTAKE obligations so the active spine stays visible. Click a bar to filter.
        </p>
      </div>
      <ReactECharts
        option={option}
        style={{ height: 210, width: "100%" }}
        onEvents={
          onSelectGroup
            ? {
                click: (params: { data?: { rawGroup?: string } }) => {
                  if (params.data?.rawGroup) onSelectGroup(params.data.rawGroup);
                },
              }
            : undefined
        }
      />
    </div>
  );
}
