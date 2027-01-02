import { useEffect, useState } from "react";
import { Download, ZoomIn, ZoomOut } from "lucide-react";
import type { WallAssetItem } from "../../domain/models";
import { useReader } from "../context/ReaderContext";

export function WallPage() {
  const { useCases, setActiveClaimId } = useReader();
  const [assets, setAssets] = useState<readonly WallAssetItem[]>([]);
  const [selectedKey, setSelectedKey] = useState<string>("overview_svg");
  const [zoom, setZoom] = useState<number>(1);

  useEffect(() => {
    setActiveClaimId(undefined);
    let alive = true;
    useCases.listWallAssets().then((res) => {
      if (alive && res.ok) {
        setAssets(res.value);
        const firstSvg = res.value.find((a) => a.mediaType === "image/svg+xml");
        if (firstSvg) setSelectedKey(firstSvg.assetKey);
      }
    });
    return () => {
      alive = false;
    };
  }, [useCases, setActiveClaimId]);

  const svgAssets = assets.filter((a) => a.mediaType === "image/svg+xml");
  const pdfAssets = assets.filter((a) => a.mediaType === "application/pdf");
  const activeSvg = svgAssets.find((a) => a.assetKey === selectedKey) ?? svgAssets[0];

  return (
    <div className="space-y-6">
      <div className="flex flex-wrap items-end justify-between gap-4">
        <div>
          <h1 className="font-display text-3xl font-semibold">Reconstruction Wall Posters</h1>
          <p className="mt-1 text-sm" style={{ color: "var(--muted)" }}>
            Absorbs all 7 loose SVG & PDF wall posters from <code className="font-mono-code">atlas/</code>{" "}
            into one interactive viewer and print download hub.
          </p>
        </div>

        <div className="flex flex-wrap items-center gap-2">
          {pdfAssets.map((pdf) => (
            <a
              key={pdf.assetKey}
              href={pdf.url}
              target="_blank"
              rel="noreferrer"
              className="codex-btn-ghost flex items-center gap-1.5 text-xs no-underline"
            >
              <Download className="h-3.5 w-3.5" />
              {pdf.title}
            </a>
          ))}
        </div>
      </div>

      <div className="codex-card overflow-hidden">
        <div
          className="flex flex-wrap items-center justify-between gap-3 border-b px-4 py-3"
          style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
        >
          <div className="flex flex-wrap gap-1.5">
            {svgAssets.map((a) => {
              const active = a.assetKey === activeSvg?.assetKey;
              return (
                <button
                  key={a.assetKey}
                  type="button"
                  onClick={() => {
                    setSelectedKey(a.assetKey);
                    setZoom(1);
                  }}
                  className="rounded-md px-2.5 py-1.5 text-xs font-medium"
                  style={{
                    backgroundColor: active ? "var(--panel)" : "transparent",
                    color: active ? "var(--accent)" : "var(--muted)",
                    border: active ? "1px solid var(--border)" : "1px solid transparent",
                  }}
                >
                  {a.title}
                </button>
              );
            })}
          </div>

          <div className="flex items-center gap-1.5">
            <button
              type="button"
              onClick={() => setZoom((z) => Math.max(0.5, Number((z - 0.25).toFixed(2))))}
              className="codex-btn-ghost p-1.5"
              aria-label="Zoom out"
            >
              <ZoomOut className="h-4 w-4" />
            </button>
            <span className="w-12 text-center font-mono-code text-xs">
              {Math.round(zoom * 100)}%
            </span>
            <button
              type="button"
              onClick={() => setZoom((z) => Math.min(3, Number((z + 0.25).toFixed(2))))}
              className="codex-btn-ghost p-1.5"
              aria-label="Zoom in"
            >
              <ZoomIn className="h-4 w-4" />
            </button>
          </div>
        </div>

        <div className="max-h-[70vh] overflow-auto bg-[#fbf8ef] p-4">
          {activeSvg ? (
            <img
              src={activeSvg.url}
              alt={activeSvg.title}
              style={{
                width: `${zoom * 100}%`,
                maxWidth: "none",
                height: "auto",
              }}
            />
          ) : (
            <p className="p-6 text-sm text-neutral-600">No wall posters loaded.</p>
          )}
        </div>
      </div>
    </div>
  );
}
