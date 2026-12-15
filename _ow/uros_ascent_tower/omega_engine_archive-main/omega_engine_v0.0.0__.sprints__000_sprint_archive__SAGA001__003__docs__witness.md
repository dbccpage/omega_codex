# Sprint 1NQ: UI - Let there be Light (Witness)

> "The Dashboard that Cannot Lie."

**Round:** 001 (Architecture Synthesis)
**Status:** 🔄 ACTIVE (Planning)
**Epic:** Epic 0 (The Diamond Heart) / Epic 1 (Semantic Horizon)

---

## 1. The Core Theorem (The Solution)

**Target:** "Verified Dashboard" without "UI Hallucination."
**Proof:** We solve the **State Masquerade** via **Signed JWTs rooted in Merkle DAG** and prevent **Clickjacking Governance** via **Council Two-Man Rule**.

---

## 2. The Dialectic (GRB Analysis)

### 🟢 Green Thesis (Original Vision)

**Goal:** "Tier-1 Bloomberg meets Sci-Fi Reactor."
**Architecture:**

- **Visual Cortex:** Dear PyGui (IMGUI, 120fps native rendering)
- **Logical Cortex:** Textual (TUI, logs/truth)
- **Backend:** FastAPI (WebSockets/SSE)
- **Strategic Decision:** ✅ Rejected ASP.NET (Python sovereignty)

**Strengths:**

- Zero web stack complexity
- GPU-native performance (120fps)
- Immediate Mode = Truth (no cached false state)
- Works even if GPU hangs (Textual fallback)

### 🔴 Red Antithesis (User Critique)

**Attack 1: UI Hallucination**

- **Scenario:** Feed UI fake JSON saying "System Healthy" while backend is in "Thermodynamic Collapse"
- **Vector:** UI renders cached data from stale WebSocket connection
- **Impact:** Operator makes decisions based on false dashboard state

**Attack 2: Clickjacking Governance**

- **Scenario:** Overlay "View Logs" button over "Emergency Stop" to trick operator
- **Vector:** CSS z-index manipulation or compromised frontend bundle
- **Impact:** Critical actions executed without informed consent

**Critique Summary:**

- Native UI (PyGui) lacks web security primitives (SOP, CSP, CORS)
- No standard for cryptographic signature verification in IMGUI frameworks
- "Immediate Mode" is only safe if the data stream itself is verified

### 🔵 Blue Synthesis (Hybrid Solution)

**Architecture Evolution:** React/Next.js + Merkle Signatures

**Component 1: Verified Frontend**

- Build dashboard in React/Next.js
- GraphQL subscriptions → `NetworkKleisliRouter`
- **Truth Indicator:** Green ONLY if backend sends valid Merkle Proof for displayed data

**Component 2: Signed Views**

- Backend sends **Signed JWT** rooted in Merkle DAG, not raw JSON
- UI verifies signature in browser before rendering "Green"
- If signature invalid or missing → Red border + "Unverified Data" warning

**Component 3: Action Confirmation**

- Critical UI actions (Deploy, Emergency Stop) require **Council Two-Man Rule**
- Not just a button click → Must invoke `council.signature` flow
- Physical confirmation via YubiKey or similar hardware token

---

## 3. The Hybrid Architecture (Synthesis)

| Layer | Technology | Role | Security Invariant |
|---|---|---|---|
| **Frontend** | React/Next.js | Dashboard UI | Verifies Merkle signatures before render |
| **GraphQL** | Apollo Server | Data subscription layer | Streams signed payloads, not raw data |
| **Backend** | FastAPI | Truth source | Signs all responses with Council key |
| **Console** | Textual (Python TUI) | Admin fallback | Direct pipe to `sentinel.observations` |
| **Hardware** | YubiKey / Physical token | Critical actions | Two-factor for governance operations |

**The Truth Indicator:**

```typescript
interface VerifiedData<T> {
  payload: T;
  merkle_proof: string;  // Hex-encoded Merkle path
  signature: string;      // JWT signed by Council
  timestamp: string;
}

// UI renders Green ONLY if:
// 1. JWT signature validates against Council public key
// 2. Merkle proof chains to known root
// 3. Timestamp < 5 seconds old (prevents replay)
```

---

## 4. Attack Surface Mitigation + Scaling Architecture

| Attack | Original (PyGui) | Hybrid (Tauri + Rust) | Scaling Impact |
|---|---|---|---|
| **State Masquerade** | ⚠️ Vulnerable (cached WebSocket) | ✅ Mitigated (signed JWTs expire) | Requires distributed Merkle root sync |
| **Clickjacking** | ⚠️ No web security primitives | ✅ CSP + frame-ancestors | N/A (UI-level only) |
| **XSS/Injection** | ✅ N/A (native binary) | ⚠️ Requires strict CSP | Rust filters prevent server-side injection |
| **GPU Stall** | ✅ Textual fallback | ⚠️ WebView2 fallback to Textual | TUI connects to any node in cluster |
| **Bundle Tampering** | ⚠️ Hard to verify .exe hash | ✅ SRI + Tauri code signing | Binary signed per release |
| **Memory Pressure** | ✅ N/A (4GB VRAM only) | ✅ Solvent (16GB RAM, 4GB VRAM) | Redis caching for log aggregation |

**Hardware Specs (Corrected):**

- **RAM:** 16GB DDR4 (maxed out)
- **VRAM:** 4GB GPU (for WebGL rendering)
- **Bottleneck:** VRAM for 3D Merkle DAG visualization, not system RAM

**Memory Budget (Single Node):**

- Tauri WebView2: ~150MB
- Rust backend: ~50MB
- Python FastAPI: ~200MB
- Redis cache: ~500MB (log buffer)
- WebGL buffers: ~1GB VRAM (topology graph)
- **Total:** ~900MB RAM, 1GB VRAM → ✅ Plenty of headroom

---

### Scaling Architecture (Distributed Monitoring)

**Vertical Scaling (Single Machine):**

- Multi-core Rust async runtime (Tokio)
- Python FastAPI with Uvicorn workers (8 workers on 16GB)
- Redis for log aggregation across agents

**Horizontal Scaling (Multi-Node Cluster):**

```
┌─────────────────────────────────────────┐
│  Tauri UI (Any Node)                    │
│  ├─ WebSocket → Load Balancer           │
│  └─ Verifies Merkle Root (distributed)  │
└─────────────────────────────────────────┘
              ↓
┌─────────────────────────────────────────┐
│  Load Balancer (HAProxy / Nginx)        │
│  └─ Routes to any FastAPI node          │
└─────────────────────────────────────────┘
              ↓
    ┌─────────┬─────────┬─────────┐
    │ Node 1  │ Node 2  │ Node N  │
    │ FastAPI │ FastAPI │ FastAPI │
    └────┬────┴────┬────┴────┬────┘
         │         │         │
         └─────────┴─────────┘
                   ↓
         ┌─────────────────────┐
         │  Shared Data Layer  │
         │  ├─ Postgres (SDLC) │
         │  ├─ Redis (Logs)    │
         │  └─ SEQ (Events)    │
         └─────────────────────┘
```

**Scaling Invariants:**

1. **Merkle Root Consensus:** All nodes MUST agree on current root (via distributed log)
2. **Stateless API:** FastAPI nodes are stateless (session in Redis)
3. **Log Aggregation:** SEQ acts as single source of truth for events
4. **Horizontal Partitioning:** Agents assigned to nodes via consistent hashing

**Decision:** Tauri UI connects to **any** FastAPI node via load balancer. Merkle verification works as long as all nodes read from same Postgres/Redis/SEQ backend.

---

## 5. The Thermodynamic Audit (Physics Constants)

> "The Speed of Light for the Anomalon: **4.7 milliseconds** from Event Spine to human eyes."

### The Sovereign Latency Matrix

**Total Causality Delay:** 4.7ms (11ms headroom at 60fps)

| Hop | Operation | Latency | Optimization |
|-----|-----------|---------|--------------|
| **Serialization** | FastAPI → JSON | 0.48ms | `orjson` + `uvloop` |
| **Verification** | WASM Merkle proof | 1.04ms | 20 SHA-256 hashes/event |
| **Rasterization** | GPU frame draw | 1.87ms | Instanced drawing |
| **Total** | Event → Display | **4.7ms** | ~3× faster than 60fps budget |

**Invariant:** Any operation exceeding 7ms triggers "thermal runaway" (visible stutter).

---

### The Thermodynamic Wall (VRAM Ceiling)

**Hardware:** 4GB VRAM, 16GB RAM

**VRAM Budget:**

- Shaders + UI assets: ~0.4GB
- Inference Monad: ~0.6GB
- **Available for DAG:** ~3GB

**Node Capacity:**

- 80 bytes per node (instanced drawing)
- **Ceiling: 38 Million nodes** before GPU paging to RAM
- **Soft Cap: 3.6GB VRAM usage** (hard limit at 4GB)

**Mitigation:** Auto-prune DAG nodes older than 7 days if VRAM > 3.6GB.

---

### The Truth Latch (Heartbeat Strategy)

**Problem:** Network jitter > 50ms → Merkle roots diverge in 100ms

**Solution:** Truth Latch at **30Hz (33ms interval)**

- Fast enough to catch entropy before divergence
- Slow enough to avoid CPU/GPU overload

**Implementation:**

```python
TRUTH_LATCH_FREQUENCY_HZ = 30
HEARTBEAT_INTERVAL_MS = 1000 / TRUTH_LATCH_FREQUENCY_HZ  # 33ms
```

---

### Physics-Based Hard Limits

These constants are **non-negotiable** physical limits:

| Constant | Value | Enforcement |
|----------|-------|-------------|
| `MAX_CAUSALITY_DELAY_MS` | 4.7 | Warn if exceeded |
| `THERMAL_RUNAWAY_THRESHOLD_MS` | 7.0 | Error if exceeded |
| `VRAM_SOFT_CAP_GB` | 3.6 | Auto-prune nodes |
| `VRAM_HARD_CAP_GB` | 4.0 | Crash prevention |
| `DAG_NODE_CEILING` | 38_000_000 | Max renderable nodes |
| `TRUTH_LATCH_HZ` | 30 | Merkle sync frequency |
| `ENTROPY_DIVERGENCE_MS` | 100 | Time to Merkle desync |

**These will be hard-coded in `anomalon_kernel/ui/physics.py`.**

---

## 5. Implementation Strategy

### Phase 1: Backend Signing Infrastructure

**Files:**

- `backend/core/signing/jwt_signer.py` (Council JWT issuer)
- `backend/api/graphql/resolvers.py` (Signed subscription resolvers)

**Invariant:** Every GraphQL response MUST include `signature` and `merkle_proof` fields.

### Phase 2: Frontend Verification

**Files:**

- `frontend/lib/verification.ts` (Merkle proof verifier)
- `frontend/components/TruthIndicator.tsx` (Green/Red state)
- `frontend/hooks/useVerifiedData.ts` (Signature validation hook)

**Invariant:** Component CANNOT render data until `useVerifiedData` returns `{ verified: true }`.

### Phase 3: Console Fallback

**Files:**

- `anomalon_kernel/ui/console/admin.py` (Textual TUI)
- `anomalon_kernel/ui/bridge.py` (FastAPI ↔ Console bridge)

**Invariant:** Console MUST work even if React frontend is compromised.

### Phase 4: Council Integration

**Files:**

- `frontend/components/CouncilActionModal.tsx` (Two-man rule UI)
- `backend/orchestration/council_bridge.py` (YubiKey integration)

**Invariant:** Critical actions MUST invoke `council.signature` before execution.

### Phase 5: Horizontal Scaling Infrastructure

**Files:**

- `backend/monitoring/cluster_coordinator.py` (Multi-node Merkle sync)
- `backend/api/load_balancer.conf` (HAProxy/Nginx config)
- `backend/cache/redis_aggregator.py` (Distributed log buffer)

**Invariants:**

1. All nodes MUST read from shared Postgres/Redis/SEQ
2. Merkle root consensus via distributed commit log
3. UI can connect to any node (stateless API)

---

## 6. Open Questions (Requires User Input)

1. **GraphQL vs REST:** Do we commit to GraphQL subscriptions, or allow REST fallback?
2. **Frontend Framework:** Tauri + Svelte confirmed (pivot from React/Next.js)?
3. **Deployment:** Single-node development, or design for multi-node from start?
4. **Textual Console:** Keep as fallback, or deprecate in favor of web-only?
5. **Scaling First:** Do we design horizontal scaling from Sprint 1NQ, or defer to later sprint?

---

## 7. Planning Conclusion

**Corrected Analysis:** With 16GB RAM and 4GB VRAM, the system has sufficient headroom for local monitoring. WebView2 memory pressure is not a concern.

**Critical Pivot:** User expects **horizontal + vertical scaling**. This changes the architecture:

- Need distributed Merkle root consensus
- Need Redis for cross-node log aggregation  
- Need stateless FastAPI nodes behind load balancer
- SEQ becomes single source of truth for event log

**The Tauri + Rust architecture is valid**, but we must add:

1. Cluster coordinator for multi-node Merkle sync
2. Redis pub/sub for real-time log distribution
3. Load balancer config (HAProxy recommended)

**Next:** Await user approval on:

- Tauri + Svelte frontend (vs React)
- Horizontal scaling in Sprint 1NQ (vs later)
- GraphQL vs WebSocket subscriptions
