# Anomalon Cosmos (`atlas/papers/000_anomalon_cosmos/`)

**AuthorityEffect:** None.  
**Status:** Draft Rebuild Outline & Level Index (`ANA-000-PREGEN`, `ANA-001-SN`, `ANA-002-MSSN` scaffolded; `ANA-001-SN` docs & paper ingested).  
**Legacy Baseline Reference (Read-Only Sources):** [`ANA-003-GEN/`](ANA-003-GEN/README.md) *(relocated from `atlas/papers/000_genesis/`)*, [`fm/lean/`](../../../fm/lean/), [`code/rust/`](../../../code/rust/ARCHITECTURE.md), [`dag/`](../../../dag/README.md), [`experiments/0_u0_u1_genesis_results/`](../../../experiments/0_u0_u1_genesis_results/README.md), and [`ANA-001-SN/lean4/SnArithmetic.lean`](ANA-001-SN/lean4/SnArithmetic.lean) *(integrated from `experiments/anomalon_cosmos/sn_arithmetic/`)*.

This folder is the single target home for compressing the Anomalon Cosmos core ladder—formerly split across `U0`, `U1`, `Pre-Genesis`, `S(n)`, `MSS-N`, Finite Obstruction Calculus, Authorization Incompleteness, and `WDP`—into one small, non-redundant hierarchy. Existing folders remain untouched read-only sources until each level is transferred and verified.

All claims and transitions in this rebuild hold strictly **on terms** (`Terms`, `holds_on`, `supplies_terms`, checked by `Receipt`). Nothing in this outline assigns final scope off the declared terms.

The ANA-001 arithmetic appendix studies what a signed prime sum can detect about the zeros of zeta and where the independent cancellation argument stops. [Signed prime sums at modulus one](ANA-001-SN/docs/signed_sum_audit.md)

---

## 1. Target Single-Folder Layout & Anti-Bloat Rules

### Target Directory Tree

```text
atlas/papers/000_anomalon_cosmos/
├── README.md                 # This master outline, intake map, and per-level template
├── ANA-000-PREGEN/           # Level 0: Ground, (X, D, Z), U0 -> First Admission -> U1
│   ├── paper.md
│   ├── paper_claim_ledger.md
│   ├── paper_change_log.md
│   ├── lean4/
│   ├── code/test/
│   ├── docs/
│   └── education/            # Relocated Pre-Genesis strand (formerly education/001_pregenesis/)
├── ANA-001-SN/               # Level 1: S(n) reports, counting, capacity, arithmetic extensions
│   ├── paper.md
│   ├── paper_claim_ledger.md
│   ├── paper_change_log.md
│   ├── lean4/
│   ├── code/test/
│   ├── docs/                 # ANA-001_Sn.md & ANA-001_Sn_Suite.zip
│   └── education/            # Relocated S(n) strand (formerly education/002_sn/)
├── ANA-002-MSSN/             # Level 2: MSS-N grammars, finite horizon, endogenous limits
│   ├── paper.md
│   ├── paper_claim_ledger.md
│   ├── paper_change_log.md
│   ├── lean4/
│   ├── code/test/
│   ├── docs/
│   └── education/            # Relocated MSS-N strand (formerly education/003_mssn/)
├── ANA-003-GEN/              # Level 3: Genesis unified atlas (relocated from atlas/papers/000_genesis/)
│   └── education/            # Relocated U1 Genesis strand (formerly education/004_u1_genesis/)
└── ANA-004_wdp/              # Level 4: Witnessed Difference Programme (tentative; depends on ANA-003)
```

### Hard Compression & Lean Rules

1. **Consistent Per-Level Layout (`paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`, `lean4/`, `code/test/`, `docs/`):** Keep each `ANA-NNN-*` folder compact; place source archives/guides in `docs/`, `Init`-only Lean modules in `lean4/`, deterministic verifiers in `code/` + `code/test/`, and zero scratch clutter.
2. **One Lean File per Level (`Init`-Only, Acyclic Imports):**
   - Pin `leanprover/lean4:v4.33.0`, compile with `-DwarningAsError=true`.
   - Zero `sorry`, zero `Classical.choice`, and zero custom `axiom` declarations (`propext` and `Quot.sound` only when needed).
   - `ANA_NNN.lean` may import only lower `ANA_00k` modules (`k < n`), ending the multi-pillar disjoint Lean sprawl under `fm/lean/`.
3. **Obstruction-Driven Minimality (Zero Textbook Padding):** Only include a mathematical structure (e.g., groups, rings, quotients, completions) when an explicit prior obstruction forces it. Standard textbook closure ladders (`Int`, `Z[i]`, `Q[i]`) live in [`ANA-001-SN/lean4/SnArithmetic.lean`](ANA-001-SN/lean4/SnArithmetic.lean) *(relocated from `experiments/anomalon_cosmos/sn_arithmetic/`)* unless a specific Anomalon obstruction pulls one piece into another level.
4. **Explicit Disposition on Every Imported Piece:** Every legacy claim, Lean lemma, Rust check, DAG node band, or experiment is tagged `KEEP`, `MERGE`, `KILL` (preserved as explicit refutation/countermodel), or `DEFER`.
5. **Single Owner per Concept:** Zero re-definition of `DiffObs`, `LawfulLift`, `S(n)`, or `Terms` across levels.

---

## 2. Anomalon Cosmos Ladder (`ANA-000` to `ANA-004` + Parking Lot)

| Level | Working Title | Core Formal Content (Target Minimum) | Key Killed Claims & Open Bridges Kept Separate | Status |
| --- | --- | --- | --- | --- |
| **`ANA-000`** ([`ANA-000-PREGEN`](ANA-000-PREGEN/paper.md)) | **Pre-Genesis** | Containerless ground `<>`; typed difference kernel `(X, D, Z)` (`ZeroEquivalence` / `DiffObs`) & quotient descent (`unary_descends_iff`); `U0` cut; non-transitive 3-point control (`G3`); `S2` ($C_2$-torsor) vs. pointed `D2`; 4-term first-admission forcing (`T_report`, `T_retain`, `T_distinct`, `T_renew`); `U1` `(D, F, I, U, Q)` with cost-2 unary minimum `(2, 1)`. | Keeps U0 phenomenology prose non-formal; keeps `OWE-05` (`<>` byte-to-occurrence binding) explicitly `OPEN`; keeps non-UIP univalence obstruction (`OWE-350`) open. | `SKELETON` |
| **`ANA-001`** ([`ANA-001-SN`](ANA-001-SN/paper.md)) | **`S(n)`** | Stage `glyphCount` & capacity (`HasCapacity`); hardened `LawfulLift` (`retract_off_image_none`, `preservesPrior`, `zeroCost_surj` anti-cheat); pigeonhole capacity lower bounds; discrete naming pressure $S(n)$; variable-length coding vs. fixed-glyph bounds; lookahead tie-breaks; packaged `S(n)` suite (`12+2` modules in [`ANA-001_Sn_Suite.zip`](ANA-001-SN/docs/ANA-001_Sn_Suite.zip)). | **Kills:** Postnikov tower identification (`snPi0 0 ≠ snPi0 1`, `TFQ-0520`), hardcoded `SnCarrier` mismatch against $1 + g + 3g^2$, diagonalization `+1` overclaim (`D14`), and global promotion of `SubsetSchedule` ($S(n+1) \le 2^{S(n)}$) outside its subset family (`D13`). | `DOCS_INGESTED` |
| **`ANA-002`** ([`ANA-002-MSSN`](ANA-002-MSSN/paper.md)) | **`MSS-N`** | Expressive Minimum Symbol System at budget `N`; strict `MSS-2 ≠ S(2)` separation; inert import firewall (`snImport`/`mssnImport` depth `D = 0`); finite-horizon Moore/tree stabilization (`SameReportTree ↔ obsTrajectory`); one-copy disturbance (`disturb_no_xor_recovery`); endogenous self-revision separating build/calibrate moves from invariant bounds. | Keeps `TFQ-0514` (`Item`-cost `(2, 1)` to EBNF glyph-count $g(m)$ bridge) explicitly tracked as `OPEN` until closed or dropped; keeps raw Rust `licensed_lift_gate` parity noted. | `SKELETON` |
| **`ANA-003`** | **`?` *(Open Slot)*** | **Design decision required before populating.** See Options A and B below. | Must settle whether `Finite Obstruction Calculus` and `Authorization Incompleteness` merge at `ANA-003` or split across `ANA-003` and `ANA-004`. | `OPEN_DECISION` |
| **`ANA-004`** | **`WDP` *(Tentative)*** | Witnessed Difference Programme interface: unified 4-pillar finite calculus (ordered-field finite FTC, simplicial $\partial^2 = 0$, constructive `Int` $H^1$/$\ell^1$ repair duality, `LocalGlobalSystem` / `WLEM` `fork5`), observer completion, `Claim/Terms/Receipt` splice ledgers (`splice_ok_iff`), and runtime gate bindings (`CODA`/`DDC`/`PFP`). | Keeps external grant signature placeholder (`layer8_fda.rs`), live provenance attestation (`OWE-11001`), and `R7`/`IMG-10` self-hosting boundaries explicitly `OPEN`. (Shifts to `ANA-005` if `ANA-003` Option B is chosen.) | `TENTATIVE` |
| **`ANA-005+`** | **Downstream Frontier *(Parking Lot)*** | Everything downstream of the core WDP spine stays quarantined from `ANA-000..004`: Finite-to-Continuum (`Z[i] → Q[i] → R_Cauchy → C`), Finite QM / Born / `MUB6`, Regge Gravity / Lattice Gauge, Computation / TM Clocks, Cognitive Warfare / PFP Pilots, and Riemann / Dirichlet Zeta controls. | Prevents physics analogies, continuum completions, or agent experiments from leaking back as fake foundations. | `DEFERRED` |

### Resolving `ANA-003` (`?`) — Two Candidate Compression Designs

1. **Option A — Compressed 5-Level Spine (Preserves `ANA-004 = WDP`):**
   - Set **`ANA-003 = Obstruction, Gluing & Authorization`**, merging two tightly coupled clusters that both govern multi-party consistency and refusal:
     - *Multi-observer gluing & signed Bell (`03_finite_obstruction`):* `BundleTerms`, `faithful_iff_noDrift`, 3-patch cyclic monodromy, signed negative-mass bounds (`W ≤ 2N` vs. `S ≤ 2`).
     - *Authorization & open-terms firewall (`04_authorization` + `Ch07`):* `split_fiber_blocks_total_authorization`, replay limits (`agent_replay_no_grant`), `Know / Accomplish / Certify` separation, and step-indexed open-terms execution.
   - **Trade-off:** Fits the 5-level `ANA-000..004` map directly (`ANA-004` stays `WDP`); denser per-level paper at `ANA-003`.
2. **Option B — Unmerged 6-Level Spine (Shifts `WDP` to `ANA-005`):**
   - Split cleanly into **`ANA-003 = Finite Obstruction Calculus & Signed Bell`** and **`ANA-004 = Authorization & Open Terms`**, moving **`WDP` to `ANA-005`**.
   - **Trade-off:** Cleaner separation of topological/gluing math from authority/replay security, at the cost of renumbering `WDP`.

---

## 3. Source-Estate Compression Intake Matrix

This table maps every active estate that will be compressed piece by piece into `atlas/papers/000_anomalon_cosmos/`:

| Source Estate | Exact Repo Path(s) | Primary Landing Target(s) | Intake Action |
| --- | --- | --- | --- |
| **Unified Atlas Draft (`ANA-003-GEN`, formerly `000_genesis`)** | [`ANA-003-GEN/`](ANA-003-GEN/README.md) (`Ch01`–`Ch08`, `paper.md`, `docs/refuted_and_open_register.md`) | `ANA-000`..`ANA-004` | Compress `8` Lean chapters (`251` theorems) + `34` files down to 1 lean module + 1 paper per level; retire redundant crosswalks once cut over. |
| **Root Lean Corpus (`fm/lean` & `education`)** | [`fm/lean/`](../../../fm/lean/), [`ANA-000-PREGEN/education/`](ANA-000-PREGEN/education/README.md) *(relocated from `education/001_pregenesis/`)*, [`ANA-001-SN/education/`](ANA-001-SN/education/README.md) *(relocated from `education/002_sn/`)*, [`ANA-002-MSSN/education/`](ANA-002-MSSN/education/README.md) *(relocated from `education/003_mssn/`)*, [`8_witnessed_difference_programme/`](../../../education/8_witnessed_difference_programme/) | `ANA-000`..`ANA-004`, `ANA-005+` | Pull only load-bearing definitions/theorems; bridge the 4 disjoint FOC pillars (`LocalCalculus`, `BoundaryCancellation`, `Obstruction`, `LocalGlobalObstructionSchema`) inside `ANA_004.lean`; drop wrapper/archive duplicates. |
| **Rust Engine (`code/rust/`)** | [`code/rust/core/`](../../../code/rust/core/), `genesis_tm`, `auth_incompleteness`, [`code/rust/wdp/`](../../../code/rust/wdp/), `checks/checks_g01..g10`, `three_role_gate` | `ANA-000`, `ANA-003`, `ANA-004` | Link sovereign Rust executables/checks inside `verify.py` / `receipt.json` where parity matters (`wire_primitives`, `auth_incompleteness`, `wdp`, `coda/layer1..8`), without duplicating prose. |
| **Derivation DAG (`dag/`)** | [`dag/derivation_dag.json`](../../../dag/README.md), [`dag/derivations/01_pregenesis/`](../../../dag/derivations/01_pregenesis/), [`02_genesis/`](../../../dag/derivations/02_genesis/), [`03_finite_obstruction/`](../../../dag/derivations/03_finite_obstruction/), [`04_authorization/`](../../../dag/derivations/04_authorization/), [`05_mssn_sn/`](../../../dag/derivations/05_mssn_sn/), [`06_wdp/`](../../../dag/derivations/06_wdp/), [`08_spine/`](../../../dag/derivations/08_spine/) | `ANA-000`..`ANA-004` (`07+` → `ANA-005+`) | Reconcile `DER-*` / `TFQ-*` / open `OWE-*` IDs into each level's intake table; preserve open obligations honestly rather than dropping them. |
| **Experiments & Harvested `S(N)`** | [`experiments/0_u0_u1_genesis_results/`](../../../experiments/0_u0_u1_genesis_results/FINDINGS_AND_ROADMAP.md), [`0_jeremys_insanity/`](../../../experiments/0_u0_u1_genesis_results/0_jeremys_insanity/README.md), [`ANA-001-SN/lean4/SnArithmetic.lean`](ANA-001-SN/lean4/SnArithmetic.lean) *(formerly `experiments/anomalon_cosmos/sn_arithmetic/`)* | `ANA-000`, `ANA-001`, `ANA-002`, `ANA-005+` | Move first-admission + `Ch03`/harvested `S(N)` controls (`LawfulLift`, lookahead ties, Postnikov/`SnCarrier` kills, `SubsetSchedule` fence) into `ANA-000`/`ANA-001`/`ANA-002`; keep `BalInt`/`Z[i]`/`Q[i]` algebraic ladder separated from `ANA-005+` continuum completion unless pulled by an explicit obstruction. |

---

## 4. Reusable Per-Level Paper Template (`ANA-NNN/paper.md`)

Copy this skeleton verbatim when creating each `ANA-NNN_<slug>/paper.md`:

```markdown
# ANA-NNN: <Level Title>

- **Level ID:** `ANA-NNN`
- **Status:** `DRAFT` (`<uncompiled | Lean Init-verified | receipt PASS>`)
- **Depends On:** `<ANA-00k modules / None>`
- **Holds On (Terms):** `<explicit Terms, comparison class, cost measure>`
- **Obstructed / Not Claimed:** `<explicit countermodels, killed claims, and OPEN obligations>`

---

## 1. Core Question & Forcing Obstruction

State in 1–2 paragraphs:
1. What earlier structure fails or remains underdetermined at `ANA-(N-1)`.
2. The exact obstruction witnessing that gap.
3. The minimum new terms/carrier admitted here (and why alternatives outside those terms stay separated).

## 2. Minimal Formal Core (`ANA_NNN.lean`)

List only load-bearing definitions and theorems (no helper clutter). Every lower bound states **(task, comparison class, cost measure)**.

| Item ID | Lean Symbol (`ANA_NNN.lean`) | Statement Summary (On Declared Terms) | Axiom Footprint (`#print axioms`) |
| --- | --- | --- | --- |
| `ANA-NNN-01` | `...` | `...` | `∅` / `[propext]` / `[Quot.sound]` |

## 3. Countermodels, Independence & Killed Claims

Every load-bearing assumption must have a falsifying finite witness showing what breaks when it is dropped or overclaimed.

| ID | Dropped Term / Killed Claim | Witness / Countermodel (`ANA_NNN.lean` / `verify.py`) | Status |
| --- | --- | --- | --- |
| `CM-NNN-01` | `...` | `...` | `REFUTED` / `INDEPENDENCE` |

## 4. Compression Intake Ledger (`KEEP / MERGE / KILL / DEFER`)

Track every compressed artifact from `000_genesis/`, `fm/lean/`, `code/rust/`, `dag/`, and `experiments/` so nothing gets lost or duplicated.

| Source Artifact (File / Module / DAG ID) | Disposition | Target Symbol / Section | Notes / Scope Fence |
| --- | --- | --- | --- |
| `...` | `KEEP` / `MERGE` / `KILL` / `DEFER` | `...` | `...` |

## 5. Typed Handoff Contract to `ANA-(N+1)` & Open Frontier

- **Exported interface:** Exact Lean structures/types imported by `ANA-(N+1)`.
- **Open obligations preserved here:** Exact `OWE-*` / frontier IDs still unresolved at this boundary.

## 6. Claim-Hygiene Summary

1. **What it supports:** `...`
2. **What it does not support:** `...`
3. **Narrowest defensible claim:** `...`
4. **Next test needed:** `...`
```

---

## 5. Rebuild Sequence (One Slice at a Time)

1. **Decide `ANA-003` (`?`):** Pick Option A (`Obstruction, Gluing & Authorization`, keeping `ANA-004 = WDP`) or Option B (split `FOC` and `Auth`, moving `WDP` to `ANA-005`).
2. **Unpack & close `ANA-001-SN/`:** Unpack or bind [`ANA-001_Sn_Suite.zip`](ANA-001-SN/docs/ANA-001_Sn_Suite.zip) into `lean4/` & `code/`, replay `verify.py`, and settle Question 1 (initial admission) + Question 2 (obstruction-to-repair transport).
3. **Populate `ANA-000-PREGEN/`:** Compress `Ch01`, `Ch02`, `FirstAdmission`, `01_pregenesis`, and `02_genesis` (with `OWE-05` & `U0`/`<>` boundaries preserved).
4. **Populate `ANA-002-MSSN/`:** Compress `MSS-N`, `MSS-2 ≠ S(2)`, finite horizon, one-copy disturbance, endogenous self-revision, and inert imports (`D = 0`).
5. **Populate `ANA-003` & `ANA-004` (`WDP`):** Land the resolved `ANA-003` module(s) and the unified `WDP` spine (`FOC` bridge + `Claim/Terms/Receipt` + Rust parity hooks), updating the status column in §2 after each local verification.

---

## 6. Claim-Hygiene Summary

1. **What it supports:** Scaffolded folder hierarchy (`ANA-000-PREGEN/`, `ANA-001-SN/`, `ANA-002-MSSN/` with `lean4/`, `code/`, `code/test/`, `docs/`, `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`) plus ingested `ANA-001` suite documentation (`ANA-001_Sn.md` and `ANA-001_Sn_Suite.zip`).
2. **What it does not support:** Local execution of compiled Lean/Python targets inside the newly created `lean4/` and `code/` folders (which await extraction/wiring), or resolution of `ANA-003` and `ANA-000..004` open bridges.
3. **Narrowest defensible claim:** Establishes an `AuthorityEffect: None` structural index, per-level folder skeleton, and ingested `ANA-001` documentation package under `atlas/papers/000_anomalon_cosmos/` without mutating source archives.
4. **Next test needed:** Resolve the `ANA-003` slot (`Option A` vs. `Option B`), extract or connect `ANA-001_Sn_Suite.zip` inside `ANA-001-SN/lean4/` and `code/`, and run local verification.
