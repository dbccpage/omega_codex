# Proposed Canonical Symbol and Naming Convention

AuthorityEffect: None.

<!-- markdownlint-configure-file { "MD013": false } -->

**Non-Breaking Adoption Policy ([`AGENTS.md`](../../AGENTS.md))**:
This document proposes a unified symbol and naming convention for **new prose, research notes, derivations, and future dedicated rename PRs**. Per [`AGENTS.md`](../../AGENTS.md), existing Lean declarations, Rust identifiers, and DAG IDs (including legacy identifiers such as `AdmitCore`, `AdmitImport`, `wire_primitives/admission.rs`, `U0`/`U1` in `Minimality.lean`, or `Sn`/`S(n)` in archived dossiers) **stay untouched** until their own explicit rename PR.

---

## 1. Active Naming Collisions Observed Across the Repository

1. **`S(n)` / `Sn` / `S_n` (Three Unrelated Meanings)**:
   - Author's original cumulative glyph count at lift event `n` ([`sn_mssn_witness_tower.md`](../../atlas/papers/000_genesis/docs/worked_examples_appendix.md));
   - Stage-indexed wire presentation grammar `S(0)..S(6)` with hardcoded tables in [`SnCarrierPfp.lean`](../../fm/lean/Tfqm/SnCarrierPfp.lean) and archived `SnCarrier.lean`;
   - Symmetric relation `S2` (`x ≠ y`) and symmetric groups `S3`, $S_n$ in [`U1/PrimDiff.lean`](../../fm/lean/U1/PrimDiff.lean) and [`ChalmersCoreBridge.lean`](../../fm/lean/ChalmersCoreBridge.lean).
2. **`U0` / `U1` (Two Meanings)**:
   - Unpointed single-orbit floor (`U0`) and oriented distinction (`U1`) in [`U0Beginning.lean`](../../fm/lean/U0/U0Beginning.lean) and [`U1/PrimDiff.lean`](../../fm/lean/U1/PrimDiff.lean);
   - The two syntactic cost-2 unary-mark regimes inside `S(3)` in [`Minimality.lean`](../../fm/lean/Minimality.lean) (collapsed by `isoU1U0`).
3. **`Genesis` / `Genesis Ongoing` (Repo Provenance vs. Mathematical Stage)**:
   - Historical derivational repositories `dbccpage/19L57G1` ("Genesis") and `dbccpage/H3V7N5QF` ("Genesis Ongoing") vs. the formal stages `Pre-Genesis` (`<>` ground) and `Genesis` (bipartite regime dynamics).
4. **Single-Letter Overloads (`D`, `Z`, `R`, `Q`)**:
   - `D`: difference kernel `D : X × X → R`, directed pair `D2`, lift depth `D`, covariant derivative $D_A$;
   - `Z`: zero predicate `Z : R → P`, integers $\mathbb{Z}$, dynamical/Dirichlet zeta function $Z(s)$;
   - `R`: readout codomain `R`, ordered field `R`, spine rungs `R1..R7`, remainder `R` in GRH;
   - `Q`: answer codomain `Q`, repair quotient $Q^1$, rational field $\mathbb{Q}$, exact rationals `Q_ex`.
5. **Cross-Layer Programme Blurring (`WDP`, `FOC`, `CODA`, `DDC`, `PFP`)**: Formal definitions, quantitative obstruction bounds, and runtime governance protocols are frequently referenced interchangeably without marking their epistemic layer.
6. **Legacy Terminology vs. Canonical `Terms`**: Per [`AGENTS.md`](../../AGENTS.md), **terms** (`Terms`, `holds_on`, `supplies_terms`, `Receipt`) replaces all legacy certainty/condition wording in new prose; existing code/file names (`AdmitCore`, `AdmitImport`, `wire_primitives/admission.rs`) appear strictly verbatim as code identifiers until their own rename PR.

---

## 2. Four-Tier Architecture Name Map

- **Umbrella — Omega Codex**: The complete reconstruction from floor distinctions through operational engines and applied domains.
- **Mathematical Programme — WDP (Witnessed Difference Programme)**: The core research programme deriving structure from witnessed differences and explicit `Terms`.
- **Tier 1 — Difference Kernel & Floor**:
  - **Difference Kernel** $\mathcal{K} = (X, V, \delta, Z)$: Carrier $X$, value/readout space $V$ (freeing $R$ for rings/rungs), difference map $\delta : X \times X \to V$, and zero predicate $Z : V \to \mathrm{Prop}$.
  - **Floor (`U0`, `U1`)**: `U0` = unpointed free orbit; `U1` = oriented binary distinction.
- **Tier 2 — Minimal Symbol System (`MSS`)**: Replaces ambiguous `S(n)` with four distinct, non-colliding symbols:
  - **Cumulative Glyph Count** at lift event $m$: $\mathsf{G}(m)$ (`glyph_count(m)`), replacing `S(n)` for $g_0 + \sum_{i=1}^m k_i$.
  - **Presentation Stage** $n$: $\mathsf{Stg}(n)$ (`stage_pres(n)`), replacing `S(0)..S(6)` in `SnCarrier` / wire grammars.
  - **Expressive Capability Level** $N$: $\mathsf{MSS}[N]$ (`mss_level(N)`), naming what is definable at lift index $N$.
  - **Symmetric Relation / Group**: $\mathrm{Sym}_2$ / $\mathfrak{S}_n$ (`SymRel2`, `SymGroup n`).
- **Tier 3 — Quantitative Calculus (`FOC`, Finite Obstruction Calculus)**: Reserved for the four quantitative pillars — `FOC-FTC` ([`FundamentalCalculus.lean`](../../fm/lean/FundamentalCalculus.lean)), `FOC-Simp` ([`BoundaryCancellation.lean`](../../fm/lean/BoundaryCancellation.lean)), `FOC-Cochain` ([`Obstruction.lean`](../../fm/lean/Math/WitnessedDifference/Obstruction.lean), [`CycleL1Minimum.lean`](../../fm/lean/Math/WitnessedDifference/CycleL1Minimum.lean)), and `FOC-LGS` ([`LocalGlobalObstructionSchema.lean`](../../fm/lean/WitnessedDifference/LocalGlobalObstructionSchema.lean)) — with applied comparison domains explicitly prefixed (`Regge`, `ArithZeta`, `MUB`, `FQM`).
- **Tier 4 — Operational Protocols & Runtime**: **CODA** (9-layer pipeline), **DDC** (Deterministic Difference/Decision Control), **PFP** (Proposal Fidelity Protocol), **Woland** (`Diagnostic`, `AuthorityEffect: None`), and **Blackrod** (`Enforcement`).
- **Historical Repo Provenance Only**: `SRC-19L57G1` ("Genesis") and `SRC-H3V7N5QF` ("Genesis Ongoing"), always paired with a Git revision when cited.

---

## 3. Canonical Symbol & Identifier Table

| Concept | Math / Prose Symbol | Code / ASCII Identifier | Legacy / Colliding Names (Frozen Until Rename PR) | Layer |
|---|---|---|---|---|
| **Carrier / State Set** | $X$ | `Carrier` / `X` | `α`, `Base G`, `Proposal` | Formal |
| **Difference Value / Readout Space** | $V$ | `Val` / `Readout` | `R`, `β`, `Report` | Formal |
| **Difference Map** | $\delta : X \times X \to V$ | `delta` | `D`, `δ` | Formal |
| **Zero Predicate** | $Z : V \to \mathrm{Prop}$ | `IsZero` / `Zero` | `Zero`, `Z` | Formal |
| **Observational Equivalence / Apartness** | $\sim_Z$, $\#_Z$ (`¬ Z(δ x y)`) | `ZeroRel`, `Apart` / `Nonzero` | `NonZeroPair`, `apart` | Formal |
| **Residual Quotient** | $X / {\sim_Z}$ | `ResQuot` | `ResidualQuotient`, `ObsQuotient` | Formal |
| **Difference Kernel** | $\mathcal{K} = (X, V, \delta, Z)$ | `DiffKernel` | `ZeroEquivalence.Kernel`, `DiffObs` | Formal |
| **Downstream Report & Protected Answer** | $q : X \to W$, $f : X \to Q_{\mathrm{ans}}$ | `report`, `target_ans` | `q`, `F`, `valid` | Formal |
| **Stage Section-Lift & Retraction** | $u_n : A \to B$, $r_n : B \to A \sqcup \{\bot_{\mathrm{nd}}\}$ | `section_lift`, `retract_down` | `u_N`, `r_N`, `retr` | Formal |
| **Off-Image Refusal Token** | $\bot_{\mathrm{nd}}$ | `NON_DESCENT` | `nonDescent` | Operational |
| **Unpointed Orbit / Oriented Floor** | $\mathsf{U}_0$, $\mathsf{U}_1$ | `U0_Floor`, `U1_Distinction` | `U0`, `U1` | Formal |
| **Directed Pair / Symmetric Relation** | $\mathrm{Dir}_2$, $\mathrm{Sym}_2$ | `DirRel2`, `SymRel2` | `D2`, `S2`, `S2Bool` | Formal |
| **Minimal Unary Regimes (`Minimality`)** | $\mathsf{Mark}_0$, $\mathsf{Mark}_1$ | `UnaryMark0`, `UnaryMark1` | `U0`, `U1` (in `Minimality.lean`) | Formal |
| **Symmetric Group of Degree `n`** | $\mathfrak{S}_n$ | `SymGroup n` | `S2`, `S3`, `Sn` | Formal |
| **Cumulative Glyph Count (`m`-th lift)** | $\mathsf{G}(m) = g_0 + \sum_{i=1}^m k_i$ | `glyph_count(m)` | `S(n)`, `g(m)` | Obstruction |
| **Presentation Stage Grammar Index** | $\mathsf{Stg}(n)$ | `stage_pres(n)` | `S(0)..S(6)`, `SnPresentation` | Operational |
| **MSS Capability Level** | $\mathsf{MSS}[N]$ | `mss_level(N)` | `MSS-N`, `MSS-0..100` | Operational |
| **Primary / Secondary Separation Cost** | $(\mu_1, \mu_2)$ | `mu1_item_cost`, `mu2_arity_sum` | `mu1Cost`, `aritySum` | Obstruction |
| **Cochain Coboundary & Simplicial Boundary** | $d_0, d_1$, $\partial_k$ | `d0`, `d1`, `bd_k` | `bdN`, `d0Mod2` | Obstruction |
| **Repair Quotient, Cohomology, Closure Charge** | $Q^1$, $H^1$, $\kappa : Q^1 \to \operatorname{im} d_1$ | `RepairQ1`, `CohomH1`, `kappa` | `Q1`, `H1`, `kappa` | Obstruction |
| **Weighted $\ell^1$ Repair & Coupling Constant** | $\Phi_1$, $\Gamma$, $c$ | `phi1_l1_cost`, `gamma_charge`, `op_bound_c` | `Φ`, `Γ`, `Phi_1`, `Gamma_2` | Obstruction |
| **Exact Rational Arithmetic Type** | $\mathbb{Q}_{\mathrm{ex}}$ | `ExactRat` / `BigRational` | `ExactRat` | Operational |
| **Regge Deficit Angle & Hinge Holonomy** | $\varepsilon_h$, $U_h$ | `regge_deficit`, `hinge_holonomy` | `deficit`, `U` | Obstruction |
| **Primitive-Cycle / Arithmetic Zeta** | $\mathcal{Z}_{\mathrm{cyc}}(s)$, $L(s, \chi)$ | `cycle_zeta`, `dirichlet_l` | `Z(s)` (avoid bare `Z` vs. `IsZero`) | Obstruction |
| **Agreement Terms & Supply Links** | `Terms`, `holds_on`, `supplies_terms` | `Terms`, `holds_on`, `supplies_terms` | `AdmitCore`, `AdmitImport`, `wire_primitives/admission.rs` | Witnessed |
| **Checked Verification Record & Refusal** | `Receipt`, `Refusal` | `Receipt`, `RefusalReason` | `Outcome`, `FirewallDecision` | Witnessed |
| **Codex Spine Rungs & DAG Nodes** | $\mathsf{R}_1..\mathsf{R}_7$, `DER-`/`OWE-`/`TFQ-`/`IMG-` | `R1..R7`, `DER_...`, `OWE_...` | `R1..R7` | Witnessed |
| **Historical Source Provenance Tags** | `SRC-19L57G1`, `SRC-H3V7N5QF` | `SRC_19L57G1`, `SRC_H3V7N5QF` | `"Genesis"`, `"Genesis Ongoing"` | Witnessed |

---

## 4. File, Module, and Theorem Naming Rules

1. **Four-Layer Separation in Filenames & Module Headers**: Every new document or module must declare `AuthorityEffect: None.` when non-authoritative and state whether its contents sit in **Formal Distinction**, **Structural Obstruction**, **Operational Specification**, or **Performed Witnessing**.
2. **Disambiguate Applied Domains by Prefix**: Keep abstract finite-calculus kernels separate from applied comparison models using explicit domain prefixes: `Foc*` / `foc_*` (core finite calculus), `Regge*` / `regge_*` (simplicial gravity comparisons), `ArithZeta*` / `grh_*` (Dirichlet/zeta comparisons), `Coda*` / `coda_*` (pipeline layers), and `Pfp*` / `pfp_*` (proposal protocol).
3. **Never Overload `U0`/`U1` or `S(n)` in New Code**: Use `UnaryMark0`/`UnaryMark1` for minimal unary separation classes, `SymRel2`/`SymGroup` for symmetries, `glyph_count` ($\mathsf{G}(m)$) for glyph totals, and `stage_pres` ($\mathsf{Stg}(n)$) for presentation grammar stages.
4. **Always State Task, Comparison Class, and Cost Measure on Minima**: Any theorem or section naming a minimum or lower bound (such as $\mu_1 \ge 2$ or $\Phi_1$) must suffix or document all three fields in its header (`Task`, `Class`, `Cost`).
5. **Preserve Legacy Symbols Until Dedicated Rename PRs**: Existing Lean files ([`AdmitImport.lean`](../../fm/lean/Tfqm/AdmitImport.lean), [`Minimality.lean`](../../fm/lean/Minimality.lean), [`SnCarrierPfp.lean`](../../fm/lean/Tfqm/SnCarrierPfp.lean)), Rust crates ([`wire_primitives/admission.rs`](../../code/rust/core/wire_primitives/admission.rs)), and DAG node/edge labels keep their existing names until explicitly migrated in their own reviewed slice.
