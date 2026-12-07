# RH Playpen — Integration Brief (shared math goals)

**AuthorityEffect:** None  
**Audience:** anyone working FOC / PO / GS / Prime / OESOS / encyclopedia / other research programmes who might otherwise re-open a private RH track  
**Location:** `omega_engine/research/playpen/riemann_hypothesis/`  
**Status date:** 2026-08-07 (post cycles 001–**040** reconciliation; loop **STOPPED**)  
**Fence:** Finite objects ≠ continuum RH. CLAIM-RH is **OPEN** and is never claimed from finite \(N\), numerics, or fitted operators.  
**Loop:** `RH_STOP` present. Agents do **not** select obligations, pivot, or spawn packets.

---

## 1. What this playpen is (and is not)

### Is

A **finite obstruction calculus** attack on classical RH via **Weil finite positivity**

\[
W_N(F)
=
\widehat F(0)+\widehat F(1)
-
\sum_{2\le n\le N}\frac{\Lambda(n)}{\sqrt n}\big(F(\log n)+F(-\log n)\big)
+
W_\infty(F)
\]

on compact-support positive-type test functions, with honest claim gates and machine-readable receipts.

Primary surfaces:

| File | Role |
|------|------|
| `RH_NIGHT_CHARTER.md` | Hard fences, cycle protocol, claim vocabulary |
| `RH_CLAIM_LEDGER.md` | Every claim + status |
| `RH_BRIDGE_OBLIGATIONS.md` | Q-bridge A/B obligation board |
| `RH_THEOREM_GRAPH.yaml` | Typed graph (replay vs lemma vs obstruction) |
| `RH_NEXT_PACKET.md` | **Exactly one** next obligation |
| `cycles/CYCLE_*.md` | One advance or falsification per cycle |
| `proof/` | Prose identities, majorants, killed routes |
| `experiments/` + `src/` | Reproducible Python (Auth = 0 diagnostics) |
| `tests/` | Kill tests against false certificate semantics |

### Is not

- A claim that RH is proved, almost proved, or “numerically settled.”
- A second home for FOC / PO / GS doctrine (those stay in published papers + encyclopedia).
- A place to invent Hilbert–Pólya operators, fitted self-adjoint magic, or continuum lifts without bridge obligations.
- Path-B sampled majorants sold as interval certificates (forbidden; kill-tested).

---

## 2. What we achieved so far (honest inventory)

Work ran as a night-loop on branch `exp/rh-omega-night` (PR #1975 capital). ~39 cycles. Below is the **integration-level** summary — not a second claim ledger.

### 2.1 Infrastructure (reusable beyond RH)

| Achievement | Why it matters outside this playpen |
|-------------|--------------------------------------|
| Finite \(W_N\) assembly (poles + primes + arch \(W_\infty\)) | Concrete Guinand–Weil arithmetic side for support-limited \(F\) |
| Closed-form cubic B-spline poles / \(F\) formulas (`POLE01`, `F01`) | **Exact analytic formulas + float evaluation** (not validated exact-arithmetic certificates) |
| Polarized Weyl Gram bound \(c_\star=(3d-1)/2\) for \(d=4\) | Elementary linear-algebra residual; reusable for Gram error accounting |
| Continuity modulus SL-01 for \(T\) in \(C^2\) | Continuum-shadow estimate; same shape as residual continuity arguments elsewhere |
| Explicit **kill tests** for false certification vocabulary | Pattern for other experimental maths (Path B honesty) |

### 2.2 Numerical / experimental ladder (Path B — conditional only)

All Simpson / origin / a-priori **PSD margins** that depend on

\[
M_4^{\mathrm{declared}} = 1.25 \times \max_{\text{sampled nodes}} |\Delta^4 f|
\]

are **conditional numerical replays**, not rigorous finite PSD certificates.

**Conditional numerical-replay schema (not a bound on \(G_{\mathrm{exact}}\)):**

```text
IF M4_declared >= true sup |f^(4)|
AND poles/F/arch/assembly/eigensign each have validated stage bounds,
THEN a total perturbation inequality for lambda_min(G_true) may be written.

Until those stage bounds exist: Path B is numerical_positivity_conditional_on_declared_m4
only — a true M4 closes the quadrature premise, not G_exact.
```

| Ladder | Status (honest) |
|--------|------------------|
| Recipe A float PSD through \(G_5,G_{16},G_{32},G_{64}\) | EXPERIMENTAL; residual-floor traps cleared at float level for several \(N,M\) |
| Simpson-assembled Gram ladder \(G_{16}\to G_{32}\to G_{64}\) | `SIMPSON_REPLAY_WITH_SAMPLED_M4_*` — Path B only |
| Origin-mode basis (repairs \(\psi_k(0)\equiv 0\) gap) | Defined + experimental margins through \(G_{64}\) — Path B only |
| Theorem-graph typing | Live nodes: `kind: numerical_replay`, `certificate_status: NOT_CERTIFIED`, IDs `REPLAY_*` not `CERT_*` |

**Path A (true enclosure of \(\|f^{(4)}\|_\infty\)) remains OPEN.** Without Path A, no finite Gram row may be sold as an unconditional certificate.

### 2.3 Bridge skeleton (continuum direction — still open)

Weil (classical): RH \(\Leftrightarrow\) \(T(F)\ge 0\) on admissible positive-type \(\mathcal{A}\).

Playpen bridge (skeleton only):

\[
(\mathrm{B1})\ \text{finite positivity on each }\mathcal{A}_N
\;\wedge\;
(\mathrm{B2})\ \text{density}
\;\wedge\;
(\mathrm{B3})\ \text{limit exchange}
\;\Longrightarrow\;
T\ge 0\text{ on }\mathcal{A}
\;\Longrightarrow\;
\mathbf{RH}.
\]

Progress:

| Piece | Status |
|-------|--------|
| Dual finite classes: \(\mathcal{A}_N^{\mathrm{slice}}\) (A3) vs \(\mathcal{A}_N^{\square}\) (Gram); square→slice OPEN | DEFINED / OPEN |
| On compact-support \(\mathcal{A}\), B2+B3 largely tautological (support exhaustion) | PROOF_CANDIDATE / definitional |
| SL-02 margin basis density in full \(\mathcal{G}_N\) | **FALSE** (\(\psi_k(0)\equiv 0\)) |
| SL-02 origin-mode density in full \(\mathcal{G}_N\) in \(C^2\) | **REFUTED_AS_STATED_IN_C2** (origin-jet lock; C40) |
| SL-03a positivity cone \(C^2\)-closed | PROOF_CANDIDATE |
| SL-03c \(C^2\)-square closure | **KILLED** (regularity drop; not used) |
| **B1 full** (\(W_N\ge 0\) on all of \(\mathcal{A}_N\) for every \(N\)) | OPEN / blocked |

### 2.4 Killed routes and hardness (capital that saves other people time)

Do **not** re-open these without reading the kill notes:

| Kill | Cycle / note | Meaning |
|------|--------------|---------|
| Margin-only cubic generators | C29 | Cannot densify full \(\mathcal{G}_N\); origin mode required |
| SL-03c as axiom | C34 | \(C^2\) limits of squares need not stay squares in \(C^2\) |
| Recipe A scale-up ⇒ B1a-∀M | C36 `KR-B1a` | Non-nesting + \(\lambda_{\min}\downarrow\), \(\kappa\uparrow\) in \(M\) |
| Even-lobe dyadic nested model | C37 `NESTED_DYADIC_FAIL` | ~1.9% residual; wrong nesting model |
| Mesh uniform spectral gap | C36–C38 | Even true even-cardinal nesting (`EVEN_SPLINE_NESTED_OK`) still has \(\lambda_{\min}\to 0\) under refinement |
| Mesh termwise methods ⇒ B1 for large support | C39 `KR-A3` | Method kill (Yoshida-scale hardness), not statement kill |
| Sampled \(M_4\) as supremum / `CERT_*` machine IDs | PR #1975 OMC | Path B honesty fence + kill tests |
| Origin Recipe A density in full \(\mathcal{G}_N\) in \(C^2\) | C40/40b | closed discrete \(R_N\); `CX_ORIGIN_JET_C2` (not “union⇒h→0”) |
| Free A3-L2 agent derivation packet | C40 | withdrawn; research-frontier ≠ one obligation |

### 2.5 Programme pivot + C040 stop

**A3 pivot (C38–C39):** mesh B1a-∀M is blocked by \(\lambda_{\min}\to 0\). Analytic fixed-\(N\) control is the live *mathematical* direction — but **not** as free agent research.

A3 identities recorded as PROOF_CANDIDATE:

- A3-1: \(T=W_N\) when \(\operatorname{supp} F\subset[-\log N,\log N]\)
- A3-2: B1@\(N\) \(\Leftrightarrow\) Weil positivity on support width \(2\log N\) **on \(\mathcal{A}_N^{\mathrm{slice}}\)**
- A3-poles: \(\widehat F(0)+\widehat F(1)=2\hat g(0)^2\ge 0\) for even \(g\)

**C040 governance:** loop STOPPED. Next packet is **A3-L2-N5-0 PROBLEM FREEZE ONLY**
(`spawn_next_packet: false`). No inequality proof until human reviews a frozen spec and
issues a later packet. “Dense spline subclass with SL-01 upgrade” is **unsupported**
while SL-02a-origin is refuted in \(C^2\).

**Strategic reading for Omega:** RH is a benchmark for **preventing illegitimate mathematical
promotion** across authority lifts (sampled ↛ sup; finite \(M\) ↛ ∀\(M\); models ↛ \(\mathcal{A}_N\);
fixed \(N\) ↛ ∀\(N\); numerics ↛ RH). Prime/OESOS **route** authorized obstruction packets only.

---

## 3. Future targets (ordered) and why

### Gate 0 — current operator packet (not autonomous math)

**A3-L2-N5-0 — PROBLEM FREEZE ONLY** (see `RH_NEXT_PACKET.md`)

Freeze carrier, Fourier convention, normalization slots, named \(\Psi_\pm\) split as
*definitions*, \(Q_5,U_5\) symbols, identity \(W_5=Q_5-U_5\) only; state NONNEGATIVITY vs
COERCIVITY as *desired future* (not authorized now); list classical imports; plan-only
control/counterexample strategies. Terminal: `SPECIFICATION_COMPLETE` or
`BLOCKED_ON_OPERATOR_RULING`. **No** \(\Psi_\pm\) creativity as proof, no \(Q\ge U\).

**Why first:** A3-L2 as “prove \(Q\ge U\) on \(\mathcal{A}_5^{\square}\)” *is* fixed-support
Weil positivity — a research programme, not one agent cycle. Freeze before attack.

### P0 — after human freeze review only

**A3-L2-N5-1+** — operator-issued inequality or majorant-failure packet with closed moves.

### P0 — parallel honesty track (bounded work allowed if operator issues it)

**Path A — true enclosure of \(\|f^{(4)}\|_\infty\)** (analytic or interval)  
**plus** control of pole/\(F\)/arch/assembly/eigensign arithmetic.

**Why:** \(M_4\) enclosure alone does **not** certificate Simpson ladders. Claim ledger
conditional-replay reading is stricter and correct.

### P0 — blocked until method change

**B1a-∀M** — \(W_N\ge 0\) on all origin spline spaces at fixed \(N\)

Blocked by KR-B1a unless a **uniform gap** or **different** (non-mesh-gap) argument appears. Prefer A3 analytic route over more \(M\)-scans.

### P1

| Target | Why |
|--------|-----|
| **SL-04** — lift sparse Gram evidence toward ∀\(N\) on \(\mathcal{A}_N\) | Only after fixed-\(N\) analytic control exists; otherwise multi-\(N\) is theatre |
| **QA-13b** — closed-form digamma \(M_2/M_4\) | Tightens Path A / arch majorants; secondary to A3-L2 |
| Formal Lean toy for A3-1 / support identity | Optional mechanization; does **not** replace Path A or B1 |

### Explicit non-targets (do not chase here)

- Continuum RH closure from finite ladders alone  
- Li coefficients / Nyman–Beurling as primary (only after an explicit **human operator** programme pivot **and** a frozen operator packet in `RH_NEXT_PACKET.md`; blocked-cycle count alone confers **no** agent authority)  
- Hilbert–Pólya spectral constructions without Q-bridge B obligations  
- Re-proving classical Weil / Guinand–Weil (cite, do not re-derive)  
- Private parallel playpens under other names for the same \(W_N\) objects  

---

## 4. How this combines with other Omega math goals

Use this section to **route work** instead of starting a second RH stack.

### 4.1 Shared layer map (integration, not ownership transfer)

| Omega layer / programme | What the RH playpen **consumes** | What it **emits** that others can use |
|-------------------------|----------------------------------|----------------------------------------|
| **FOC-000** (finite obstruction calculus) | Claim gates, residual honesty, Auth=0 diagnostics | Finite \(W_N\) as a **worked FOC instance** (obstruction packets, kill tests, EXPERIMENTAL vs PROOF_CANDIDATE) |
| **GS-000/001** (ground state / residual pricing) | \(\ell^1\) pricing discipline where GS prices it | Continuity moduli / majorant residuals in the same spirit as Φ₁-style accounting — **not** a GS rewrite |
| **PO-000+** (projection obstruction) | Discipline: no free continuum lift; support / class projections explicit | B1–B3 bridge as a **projection tower**: finite Gram → \(\mathcal{A}_N\) → \(\mathcal{A}\) → Weil \(T\) — each step an obstruction if missing |
| **Prime / OESOS** | Not proof engines (charter §1) | May *schedule* or *route* work; must not mint RH or certificate authority |
| **DDA** | Auth=0 residual geometry only | Optional tape of cycle outcomes; no terminal authority |
| **Encyclopedia / math spine** | Classical Weil, Bochner, spline density as external CLASSICAL citations | When a claim graduates past EXPERIMENTAL, open a proper ENC/paper route — **not** by silent promotion inside the playpen |
| **Lean 4** | Optional later for A3 elementary identities | Playpen proofs stay prose + Python until a named lake target is chartered |

### 4.2 What other agents should do

1. **Read this brief + `RH_NEXT_PACKET.md` before starting any RH-adjacent work.**
2. **Cite playpen cycle / claim IDs** (`CLAIM-E0xx`, `KR-B1a`, `A3-L2`) instead of re-deriving killed routes.
3. **Reuse** `src/exact_poles.py`, `src/exact_F.py`, archimedean \(W_\infty\) only with Path-B/Path-A fences intact.
4. **Do not** open a second directory that reimplements finite Weil Gram ladders.
5. **Do not** upgrade `EXPERIMENTAL` / `numerical_replay` to certificate language without Path A + written error arithmetic.
6. If work is really about FOC/PO doctrine rather than Weil \(W_N\), do it under the **published programme / encyclopedia**, and **link** here only for the Weil instance.

### 4.3 What the RH playpen will not absorb

- Full encyclopedia ENC minting  
- Product/runtime (anomalon_ai, omega_api)  
- Contract corpus / GTOC paper hygiene pipelines  
- Multi-model debates about RH marketing  

Those have their own homes. This playpen stays a **single-track mathematical experiment** with one next packet.

---

## 5. Single source of truth / navigation

```text
playpen root
├── RH_INTEGRATION_BRIEF.md   ← this file (cross-team alignment)
├── RH_NIGHT_CHARTER.md       ← fences + protocol
├── RH_NEXT_PACKET.md         ← one next obligation
├── RH_CLAIM_LEDGER.md        ← claim statuses
├── RH_BRIDGE_OBLIGATIONS.md  ← board
├── RH_THEOREM_GRAPH.yaml     ← machine graph (replay-typed Path B)
├── proof/                    ← math notes (incl. killed routes)
├── experiments/              ← runnable receipts
├── tests/                    ← false-certificate kill tests
└── cycles/                   ← cycle logs
```

**Next action for implementers:** if `RH_STOP` is present — **do nothing mathematical**.
Human only: review C040 reconciliation, then optionally authorize a freeze-write or a
bounded certification packet. Do not open a parallel private RH track.

---

## 6. One-paragraph executive summary

We built a disciplined finite-Weil playpen: closed-form poles/\(F\) (float-evaluated),
arch \(W_\infty\), experimental Gram ladders through \(N=64\) as Path-B conditional replays,
and a continuum bridge skeleton. Mesh B1 and origin Recipe A \(C^2\) density-as-stated are
**killed/refuted**. Loop is **STOPPED** at C040: agents may not select, pivot, or derive
A3-L2. Next authorized object is a **human-frozen A3-L2-N5-0 specification**, not an
inequality proof. CLAIM-RH stays OPEN. Other Omega streams should **align here** rather
than start private RH projects; treat RH as an **authority-lift benchmark** for the Engine.

**AuthorityEffect:** None
