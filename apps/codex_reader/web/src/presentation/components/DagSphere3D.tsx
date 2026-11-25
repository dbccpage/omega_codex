import { useEffect, useRef, useState } from "react";
import * as THREE from "three";
import type { DagNodeV2, EdgeTransitionV2 } from "../../domain/v2Models";
import { extractRungTier, selectClusterRepresentativeNodes } from "../../domain/v2Policies";

declare global {
  interface Window {
    __DAG_EXPLORER_STATE__?: {
      reducedMotion: boolean;
      autoRotate: boolean;
      mode: string;
    };
  }
}

const BUCKET_COLORS: Record<string, number> = {
  DERIVED: 0x1f7a5a,
  OWED: 0xd97706,
  IMAGINED: 0xa53422,
};

function computeClusteredSpherePositions(
  nodes: readonly DagNodeV2[]
): Map<string, THREE.Vector3> {
  const positions = new Map<string, THREE.Vector3>();
  const n = Math.max(1, nodes.length);
  const goldenAngle = Math.PI * (3 - Math.sqrt(5));
  const sorted = [...nodes].sort((a, b) => {
    const ra = extractRungTier(a.layer);
    const rb = extractRungTier(b.layer);
    return ra.localeCompare(rb) || a.bucket.localeCompare(b.bucket) || a.id.localeCompare(b.id);
  });

  const radius = 3.2;
  sorted.forEach((node, i) => {
    const y = 1 - ((i + 0.5) / n) * 2;
    const r = Math.sqrt(Math.max(0, 1 - y * y));
    const theta = goldenAngle * i;
    positions.set(
      node.id,
      new THREE.Vector3(Math.cos(theta) * r * radius, y * radius, Math.sin(theta) * r * radius)
    );
  });
  return positions;
}

function buildSlerpArcPoints(a: THREE.Vector3, b: THREE.Vector3, segments = 20): THREE.Vector3[] {
  const va = a.clone().normalize();
  const vb = b.clone().normalize();
  const dot = THREE.MathUtils.clamp(va.dot(vb), -1, 1);
  const omega = Math.acos(dot);
  const radius = (a.length() + b.length()) * 0.5;
  const pts: THREE.Vector3[] = [];
  for (let i = 0; i <= segments; i++) {
    const t = i / segments;
    let dir: THREE.Vector3;
    if (omega < 0.001) {
      dir = va.clone().lerp(vb, t).normalize();
    } else {
      const sinOmega = Math.sin(omega);
      const s0 = Math.sin((1 - t) * omega) / sinOmega;
      const s1 = Math.sin(t * omega) / sinOmega;
      dir = va.clone().multiplyScalar(s0).add(vb.clone().multiplyScalar(s1)).normalize();
    }
    const lift = 1 + 0.14 * Math.sin(Math.PI * t);
    pts.push(dir.multiplyScalar(radius * lift));
  }
  return pts;
}

interface SphereNodeEntry {
  readonly nodeId: string;
  readonly bucket: string;
  readonly baseScale: number;
  readonly mesh: THREE.Mesh;
  readonly mat: THREE.MeshBasicMaterial;
}

interface SphereEdgeEntry {
  readonly edgeId: string;
  readonly fromId: string;
  readonly toId: string;
  readonly isBridge: boolean;
  readonly mat: THREE.LineBasicMaterial | THREE.LineDashedMaterial;
}

export function DagSphere3D({
  nodes,
  edges,
  activeNodeId,
  highlightedEdgeId = null,
  reducedMotion,
  autoRotate,
  onSelectNode,
  onWebglUnavailable,
}: {
  readonly nodes: readonly DagNodeV2[];
  readonly edges: readonly EdgeTransitionV2[];
  readonly activeNodeId: string | null;
  readonly highlightedEdgeId?: string | null;
  readonly reducedMotion: boolean;
  readonly autoRotate: boolean;
  readonly onSelectNode: (nodeId: string) => void;
  readonly onWebglUnavailable: () => void;
}) {
  const containerRef = useRef<HTMLDivElement | null>(null);
  const [hoverLabel, setHoverLabel] = useState<{
    id: string;
    title: string;
    x: number;
    y: number;
  } | null>(null);

  const onSelectRef = useRef(onSelectNode);
  onSelectRef.current = onSelectNode;
  const onWebglUnavailableRef = useRef(onWebglUnavailable);
  onWebglUnavailableRef.current = onWebglUnavailable;

  const activeNodeIdRef = useRef(activeNodeId);
  activeNodeIdRef.current = activeNodeId;
  const highlightedEdgeIdRef = useRef(highlightedEdgeId);
  highlightedEdgeIdRef.current = highlightedEdgeId;
  const edgesRef = useRef(edges);
  edgesRef.current = edges;

  const nodeEntriesRef = useRef<SphereNodeEntry[]>([]);
  const edgeEntriesRef = useRef<SphereEdgeEntry[]>([]);
  const applyHighlightRef = useRef<(() => void) | null>(null);

  useEffect(() => {
    window.__DAG_EXPLORER_STATE__ = {
      reducedMotion,
      autoRotate,
      mode: "3D",
    };
  }, [reducedMotion, autoRotate]);

  useEffect(() => {
    const container = containerRef.current;
    if (!container) return;

    // Test WebGL support safely before initializing Three.js renderer
    let glAvailable = false;
    try {
      const probe = document.createElement("canvas");
      glAvailable = Boolean(probe.getContext("webgl2") || probe.getContext("webgl"));
    } catch {
      glAvailable = false;
    }
    if (!glAvailable) {
      onWebglUnavailableRef.current();
      return;
    }

    let renderer: THREE.WebGLRenderer;
    try {
      renderer = new THREE.WebGLRenderer({ antialias: true, alpha: true });
    } catch {
      onWebglUnavailableRef.current();
      return;
    }

    const width = Math.max(320, container.clientWidth || 720);
    const height = Math.max(320, container.clientHeight || 420);
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
    renderer.setSize(width, height);
    renderer.domElement.style.display = "block";
    renderer.domElement.style.width = "100%";
    renderer.domElement.style.height = "100%";
    renderer.domElement.setAttribute("aria-label", "3D Clustered DAG Sphere");
    container.innerHTML = "";
    container.appendChild(renderer.domElement);

    const scene = new THREE.Scene();
    const camera = new THREE.PerspectiveCamera(45, width / height, 0.1, 100);
    camera.position.set(0, 0, 9.2);

    const group = new THREE.Group();
    scene.add(group);

    // Subtle wire latitude ring for spherical orientation
    const ringGeo = new THREE.RingGeometry(3.22, 3.24, 64);
    const ringMat = new THREE.MeshBasicMaterial({
      color: 0x0d6e78,
      opacity: 0.22,
      transparent: true,
      side: THREE.DoubleSide,
    });
    const eqRing = new THREE.Mesh(ringGeo, ringMat);
    eqRing.rotation.x = Math.PI / 2;
    group.add(eqRing);

    const visibleNodes = selectClusterRepresentativeNodes(
      nodes,
      edges,
      activeNodeIdRef.current ?? undefined,
      420
    );
    const visibleNodeSet = new Set(visibleNodes.map((n) => n.id));
    const positions = computeClusteredSpherePositions(visibleNodes);

    const degree = new Map<string, number>();
    for (const e of edges) {
      degree.set(e.from_id, (degree.get(e.from_id) ?? 0) + 1);
      degree.set(e.to_id, (degree.get(e.to_id) ?? 0) + 1);
    }

    const meshes: THREE.Mesh[] = [];
    const nodeEntries: SphereNodeEntry[] = [];
    const edgeEntries: SphereEdgeEntry[] = [];
    const geometries: THREE.BufferGeometry[] = [ringGeo];
    const materials: THREE.Material[] = [ringMat];

    const baseSphereGeo = new THREE.SphereGeometry(1, 16, 16);
    geometries.push(baseSphereGeo);

    for (const node of visibleNodes) {
      const pos = positions.get(node.id);
      if (!pos) continue;
      const deg = degree.get(node.id) ?? 0;
      const baseScale = Math.min(0.24, 0.095 + Math.sqrt(deg) * 0.032);

      const mat = new THREE.MeshBasicMaterial({
        color: BUCKET_COLORS[node.bucket] ?? 0x4b5563,
        transparent: true,
        opacity: 0.96,
      });
      materials.push(mat);

      const mesh = new THREE.Mesh(baseSphereGeo, mat);
      mesh.position.copy(pos);
      mesh.scale.setScalar(baseScale);
      mesh.userData = { nodeId: node.id, title: node.title };
      group.add(mesh);
      meshes.push(mesh);
      nodeEntries.push({
        nodeId: node.id,
        bucket: node.bucket,
        baseScale,
        mesh,
        mat,
      });
    }

    // Great-circle SLERP arcs (capped for smooth frame rate)
    const arcEdges = edges
      .filter((e) => visibleNodeSet.has(e.from_id) && visibleNodeSet.has(e.to_id))
      .slice(0, 320);

    for (const edge of arcEdges) {
      const pa = positions.get(edge.from_id);
      const pb = positions.get(edge.to_id);
      if (!pa || !pb) continue;
      const isBridge = edge.kind === "motivates_bridge" || !edge.is_deductive;

      const arcPts = buildSlerpArcPoints(pa, pb, 16);
      const lineGeo = new THREE.BufferGeometry().setFromPoints(arcPts);
      geometries.push(lineGeo);

      if (isBridge) {
        const lineMat = new THREE.LineDashedMaterial({
          color: 0xd97706,
          dashSize: 0.18,
          gapSize: 0.12,
          transparent: true,
          opacity: 0.72,
        });
        materials.push(lineMat);
        const line = new THREE.Line(lineGeo, lineMat);
        line.computeLineDistances();
        group.add(line);
        edgeEntries.push({
          edgeId: edge.edge_id,
          fromId: edge.from_id,
          toId: edge.to_id,
          isBridge: true,
          mat: lineMat,
        });
      } else {
        const lineMat = new THREE.LineBasicMaterial({
          color: 0x0d6e78,
          transparent: true,
          opacity: 0.72,
        });
        materials.push(lineMat);
        group.add(new THREE.Line(lineGeo, lineMat));
        edgeEntries.push({
          edgeId: edge.edge_id,
          fromId: edge.from_id,
          toId: edge.to_id,
          isBridge: false,
          mat: lineMat,
        });
      }
    }

    const renderFrame = () => {
      renderer.render(scene, camera);
    };

    const applyHighlight = () => {
      const currentActive = activeNodeIdRef.current;
      const currentEdge = highlightedEdgeIdRef.current;
      const oneHop = new Set<string>();
      if (currentActive) {
        oneHop.add(currentActive);
        for (const e of edgesRef.current) {
          if (e.from_id === currentActive) oneHop.add(e.to_id);
          if (e.to_id === currentActive) oneHop.add(e.from_id);
        }
      }

      for (const entry of nodeEntriesRef.current) {
        const isFocused = !currentActive || oneHop.has(entry.nodeId);
        const isSelected = entry.nodeId === currentActive;
        entry.mat.color.setHex(
          isSelected ? 0x22a6b3 : (BUCKET_COLORS[entry.bucket] ?? 0x4b5563)
        );
        entry.mat.opacity = isFocused ? 0.96 : 0.24;
        entry.mesh.scale.setScalar(isSelected ? entry.baseScale * 1.4 : entry.baseScale);
      }

      for (const entry of edgeEntriesRef.current) {
        const isHighlightedEdge = currentEdge !== null && entry.edgeId === currentEdge;
        const touchesActive =
          !currentActive || entry.fromId === currentActive || entry.toId === currentActive;
        entry.mat.color.setHex(
          isHighlightedEdge ? 0x22a6b3 : entry.isBridge ? 0xd97706 : 0x0d6e78
        );
        entry.mat.opacity = isHighlightedEdge
          ? 0.98
          : touchesActive
            ? 0.72
            : entry.isBridge
              ? 0.14
              : 0.12;
      }

      renderFrame();
    };

    nodeEntriesRef.current = nodeEntries;
    edgeEntriesRef.current = edgeEntries;
    applyHighlightRef.current = applyHighlight;

    const raycaster = new THREE.Raycaster();
    const pointer = new THREE.Vector2();
    let dragging = false;
    let movedDist = 0;
    let startX = 0;
    let startY = 0;

    const canvas = renderer.domElement;

    const onPointerDown = (ev: PointerEvent) => {
      dragging = true;
      movedDist = 0;
      startX = ev.clientX;
      startY = ev.clientY;
      try {
        canvas.setPointerCapture(ev.pointerId);
      } catch {
        // Ignore synthetic pointer events without active pointerId
      }
    };

    const onPointerMove = (ev: PointerEvent) => {
      const rect = canvas.getBoundingClientRect();
      if (dragging) {
        const dx = ev.clientX - startX;
        const dy = ev.clientY - startY;
        movedDist += Math.hypot(dx, dy);
        startX = ev.clientX;
        startY = ev.clientY;
        group.rotation.y += dx * 0.006;
        group.rotation.x = THREE.MathUtils.clamp(group.rotation.x + dy * 0.006, -1.2, 1.2);
        renderFrame();
        return;
      }

      pointer.x = ((ev.clientX - rect.left) / rect.width) * 2 - 1;
      pointer.y = -((ev.clientY - rect.top) / rect.height) * 2 + 1;
      raycaster.setFromCamera(pointer, camera);
      const hits = raycaster.intersectObjects(meshes, false);
      if (hits.length > 0) {
        const ud = hits[0].object.userData as { nodeId?: string; title?: string };
        if (ud.nodeId) {
          const clampedX = Math.max(12, Math.min(rect.width - 180, ev.clientX - rect.left + 12));
          const clampedY = Math.max(12, Math.min(rect.height - 48, ev.clientY - rect.top + 12));
          setHoverLabel({
            id: ud.nodeId,
            title: ud.title ?? ud.nodeId,
            x: clampedX,
            y: clampedY,
          });
          canvas.style.cursor = "pointer";
          return;
        }
      }
      setHoverLabel(null);
      canvas.style.cursor = "grab";
    };

    const onPointerUp = (ev: PointerEvent) => {
      if (dragging && movedDist < 5) {
        const rect = canvas.getBoundingClientRect();
        pointer.x = ((ev.clientX - rect.left) / rect.width) * 2 - 1;
        pointer.y = -((ev.clientY - rect.top) / rect.height) * 2 + 1;
        raycaster.setFromCamera(pointer, camera);
        const hits = raycaster.intersectObjects(meshes, false);
        if (hits.length > 0) {
          const nodeId = (hits[0].object.userData as { nodeId?: string }).nodeId;
          if (nodeId) onSelectRef.current(nodeId);
        }
      }
      dragging = false;
      try {
        canvas.releasePointerCapture(ev.pointerId);
      } catch {
        // Ignore
      }
    };

    const onResize = () => {
      if (!container) return;
      const w = Math.max(320, container.clientWidth);
      const h = Math.max(320, container.clientHeight);
      camera.aspect = w / h;
      camera.updateProjectionMatrix();
      renderer.setSize(w, h);
      renderFrame();
    };

    canvas.addEventListener("pointerdown", onPointerDown);
    canvas.addEventListener("pointermove", onPointerMove);
    canvas.addEventListener("pointerup", onPointerUp);
    window.addEventListener("resize", onResize);

    // Apply initial highlight & render initial static frame
    applyHighlight();

    // Only animate when reducedMotion is false AND autoRotate is enabled
    let rafId = 0;
    if (!reducedMotion && autoRotate) {
      const tick = () => {
        group.rotation.y += 0.0022;
        renderFrame();
        rafId = window.requestAnimationFrame(tick);
      };
      rafId = window.requestAnimationFrame(tick);
    }

    return () => {
      if (rafId) window.cancelAnimationFrame(rafId);
      canvas.removeEventListener("pointerdown", onPointerDown);
      canvas.removeEventListener("pointermove", onPointerMove);
      canvas.removeEventListener("pointerup", onPointerUp);
      window.removeEventListener("resize", onResize);
      nodeEntriesRef.current = [];
      edgeEntriesRef.current = [];
      applyHighlightRef.current = null;
      geometries.forEach((g) => g.dispose());
      materials.forEach((m) => m.dispose());
      renderer.dispose();
    };
  }, [nodes, edges, reducedMotion, autoRotate]);

  useEffect(() => {
    applyHighlightRef.current?.();
  }, [activeNodeId, highlightedEdgeId, edges]);

  return (
    <div
      className="relative h-[420px] w-full overflow-hidden rounded-xl border"
      style={{ borderColor: "var(--border)", backgroundColor: "var(--panel-subtle)" }}
      data-reduced-motion={reducedMotion ? "true" : "false"}
      data-auto-rotate={!reducedMotion && autoRotate ? "true" : "false"}
    >
      <div ref={containerRef} className="h-full w-full" />
      {hoverLabel && (
        <div
          className="pointer-events-none absolute z-10 max-w-[200px] rounded-md border px-2 py-1 text-xs shadow"
          style={{
            left: hoverLabel.x,
            top: hoverLabel.y,
            backgroundColor: "var(--panel)",
            borderColor: "var(--border)",
            color: "var(--ink)",
          }}
        >
          <div className="font-mono-code font-semibold" style={{ color: "var(--accent)" }}>
            {hoverLabel.id}
          </div>
          <div className="truncate text-[11px]" style={{ color: "var(--muted)" }}>
            {hoverLabel.title}
          </div>
        </div>
      )}
    </div>
  );
}
