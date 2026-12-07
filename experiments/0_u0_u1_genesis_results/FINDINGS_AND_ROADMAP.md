# Genesis-to-WDP Findings, Next Development Steps, and Research Questions

AuthorityEffect: None.

<!-- markdownlint-configure-file { "MD013": false } -->

**Snapshot & Verification Discipline ([`AGENTS.md`](../../AGENTS.md), [`CONTRIBUTING.md`](../../CONTRIBUTING.md))**:
Every finding below is anchored to repository `HEAD = d5b7f308cdf10f889c389ff1f351779a9722848a` and explicitly tagged by its observed verification status in this VM. Formal distinction, structural obstruction, operational specification, and performed witnessing are kept separate throughout:

- **`[LEAN SOURCE-INSPECTED (UNCOMPILED IN VM)]`**: Directly read and keyword-scanned in [`fm/lean/`](../../fm/lean/) (`lean`/`lake` and `.lake/build` are absent in this VM). External historical build receipts ([`checkpoint_verification.json`](../../fm/lean/checkpoint_verification.json) at commits `d8b18978...`/`71bfd31d...` absent from local git, covering `191` modules including `18` cited here; [`checkpoint_axioms.txt`](../../fm/lean/verification/checkpoint_axioms.txt) covering `24` `OmegaCodex.Cosmos.*` prefixes) leave `34` other cited Lean modules outside that receipt.
- **`[RUST EXECUTED IN VM (rustc --test)]`**: Zero-external-dependency crates compiled and run directly (`core/wire_primitives`, `core/ooutwire_primitives`, `genesis_tm`, `core/constants`).
- **`[RUST SOURCE-INSPECTED ONLY]`**: Workspace crates with external dependencies whose source was inspected directly, but which cannot compile offline in this VM because `/opt/cargo/registry/cache` is empty (`cargo test --offline` fails at `num-bigint`, exit `101`).
- **`[PYTHON EXECUTED IN VM]`**: Scripts and tests run offline directly in this environment.
- **`[DAG STATUS]`**: Live node/edge/term counts from [`dag/derivation_dag.json`](../../dag/derivation_dag.json) and [`dag/derivations/08_spine/codex_spine.md`](../../dag/derivations/08_spine/codex_spine.md).
- **`[ANALOGUE / PROSE / BOUNDARY]`**: Historical intent, mathematical/philosophical names, `AuthorityEffect: None` prose, and explicit refutations or non-claims.

Per [`AGENTS.md`](../../AGENTS.md), **terms** means what must hold between the parties for a result to count (`Terms`, `holds_on`, `supplies_terms`, checked via `Receipt`). Legacy identifiers containing `"admit"` or `"admission"` appear strictly inside backticks as source names.

---

## 1. Historical Provenance & Core Question

Four historical threads from Jeremy H. Carroll's original reconstruction sit behind this collection:

1. **Historical `"Genesis"` (`dbccpage/19L57G1`) and `"Genesis Ongoing"` (`dbccpage/H3V7N5QF`) (`[ANALOGUE / PROSE / BOUNDARY]`)**: Early derivational repositories attempting to construct structure from inside finite comparisons without external containers or ungrounded outside observers (pinned in repository provenance at `19L57G1@217130a` in [`CLAIM_LEDGER.md`](../../dag/derivations/08_spine/CLAIM_LEDGER.md) and `H3V7N5QF@e38945d` in [`atlas/archive/000_genesis/004_genesis_ongoing/run_contract.md`](../../atlas/papers/000_genesis/docs/refuted_and_open_register.md)).
2. **Original `S(n)` and `MSS-N` Intent (`[ANALOGUE / PROSE / BOUNDARY]`)**: Conceived together to track the minimal symbol system needed to specify a system: `S(n)` as the total glyph count at event `n` where the system is forced to perform a lift (add new glyphs), and `MSS-N` as the expressive capability / definable structure at that same integer level `N` ([`sn_mssn_witness_tower.md`](../../atlas/papers/000_genesis/docs/worked_examples_appendix.md), [`03_glyph-growth/prompt.md`](03_glyph-growth/prompt.md)).
3. **Difference-Zero Core `D : X × X → R, Z : R → P, Z(D)` (`[LEAN SOURCE-INSPECTED (UNCOMPILED IN VM)]`)**: Pairs of observations carry a readout-valued difference `D(x, y)` and a zero predicate `Z` deciding when two states are indistinguishable under the comparison.
4. **Applied Calculi & Operational Convergence**: Ideas from discrete Regge geometry, Dirichlet/Riemann zeta bounds, cochain obstruction repair, and finite verification protocols grew together under **WDP** (Witnessed Difference Programme), **FOC** (Finite Obstruction Calculus), **CODA** (9-layer pipeline), **DDC** (Deterministic Difference/Decision Control), and **PFP** (Proposal Fidelity Protocol).

---

## 2. Findings

### 2.1 The Difference Kernel `D : X × X → R`, `Z : R → P`, `Z(D)` Is the Formal Heart of the Programme

What began as the informal sketch `D : X × X → R`, `Z : R → P`, `Z(D)` is mechanized almost verbatim as the base object across the Lean core (`[LEAN SOURCE-INSPECTED (UNCOMPILED IN VM)]`):

- **Typed Difference Kernel ([`ZeroEquivalence.lean`](../../fm/lean/ZeroEquivalence.lean))**: `OmegaCodex.ZeroEquivalence.Kernel α β` packages `δ : α → α → β`, `Zero : β → Prop`, and the three equivalence laws (`zero_refl`, `zero_symm`, `zero_trans`). It induces:
  - `ZeroRel K x y := K.Zero (K.δ x y)` (observational equivalence `∼_Z`);
  - `Nonzero K x y := ¬ ZeroRel K x y` (witnessed difference, proved irreflexive and symmetric, forcing `x ≠ y` in `nonzero_implies_ne`);
  - `ResidualQuotient K := Quotient (zeroSetoid K)`;
  - [`unary_descends_iff`](../../fm/lean/ZeroEquivalence.lean): a readout `φ : α → γ` factors uniquely through `Quotient S` (`UnaryDescends`) iff `∀ x y, S.r x y → φ x = φ y` (`UnaryCongruent`), with an explicit witness blocking factorization whenever `S.r x y` holds and `φ x ≠ φ y` (`unary_no_factor_of_witness`).
- **Observer Presentations & Witnessed Groupoids ([`U1/DiffInterface.lean`](../../fm/lean/U1/DiffInterface.lean), [`FamilyClosureNaturality.lean`](../../fm/lean/FamilyClosureNaturality.lean), [`PresentationIdentity.lean`](../../fm/lean/Math/WitnessedDifference/PresentationIdentity.lean))**: `DiffObs X R` carries the exact same `(delta, Zero, zero_refl, zero_symm, zero_trans)` signature (`DER-130`, tracing back to [`U1/Archive/N19L57G1/Derivation/DiffInterface.lean`](../../fm/lean/U1/Archive/N19L57G1/Derivation/DiffInterface.lean)). On top of `DiffObs`:
  - `PresIso` laws (`DER-700`, discharging `OWE-30` from `19L57G1@217130a`) satisfy associativity, units, and inverses;
  - `identify_iff_iso` and `reading_factors` (`DER-701`) establish truncated quotient univalence, while `xorObs_aut_not_from_host_eq` exhibits the exact obstruction to host-`=` univalence without a non-UIP univalent host (`OWE-350`);
  - `WPath A B := PresIso A.obs B.obs` (`DER-14300..14302`, [`codex_spine.md`](../../dag/derivations/08_spine/codex_spine.md)) lifts presentations to a witnessed 2-groupoid.
- **Established Mathematical & Philosophical Names (`[ANALOGUE / PROSE / BOUNDARY]`)**:
  - **Mathematics**: Readout-valued difference kernel / Setoid pre-quotient; **Setoid First Isomorphism Theorem** / universal property of quotients (`unary_descends_iff`, [`decoder_iff`](../../fm/lean/LocalCompatibility.lean)); **Myhill–Nerode behavioral congruence** (equivalence of indistinguishability classes relative to downstream tasks); **irreflexive apartness relation** on `Nonzero K` (Heyting constructive apartness).
  - **Philosophy**: **Leibnizian identity of indiscernibles (relative to observer `O`)** / **observational congruence** (`DER-332`): things indistinguishable under `Z(δ(x, y))` carry identical downstream behavior, without claiming metaphysical identity off the observed terms.

### 2.2 What `S(n)` and `MSS-N` Actually Are in Lean vs. Author Intent

Direct inspection of [`fm/lean/`](../../fm/lean/) reveals **two distinct formal constructions** under `S(n)`/`Sn`/`S2`/`S3` nomenclature, distinct from Carroll's intended glyph-count witness tower (`[LEAN SOURCE-INSPECTED (UNCOMPILED IN VM)]`):

1. **Sense (a) — Stage-Indexed Wire Presentations & Protected Transport (`S(0)..S(6)`)**:
   - **Section–Retraction & Old-Image Law**: Active [`SnCarrierPfp.lean`](../../fm/lean/Tfqm/SnCarrierPfp.lean) (restating archived [`SnSyntax.lean`](../../fm/lean/U1/Archive/Tfqm/Imported/PreGenesisToMssn/SnSyntax.lean), [`SnCarrier.lean`](../../fm/lean/U1/Archive/Tfqm/Imported/PreGenesisToMssn/SnCarrier.lean), [`SnTheorems.lean`](../../fm/lean/U1/Archive/Tfqm/Imported/PreGenesisToMssn/SnTheorems.lean), [`SnOffImage.lean`](../../fm/lean/Archive/Tfqm/Imported/SymmetricGroupPresentations/SnOffImage.lean), and solution wrapper [`PgwSnOffImageRefusalProposal.lean`](../../fm/lean/ProofChecks/Tfqm/Contract/Solution/PgwSnOffImageRefusalProposal.lean)) defines wire tokens `Pres G` and restricted domain `Base G`, proving `retr n (sectionLift n b) = .accepted b.toPres` (`old_image_base`), injectivity (`sectionLift_injective`), stage-strict `.nonDescent` refusal off-image, and failure of naive unrestricted lifts (`no_recovery_for_unrestricted_lift`, `refusal_token_round_trip_changes_input`).
   - **Protected Answer Transport**: [`ProtectedAnswerTransport.lean`](../../fm/lean/Tfqm/ProtectedAnswerTransport.lean) proves `AnswerTransport` recovers `F : A → Q` uniquely on `Set.range u` (`transport_unique_on_image`) while leaving off-image counterparts unconstrained (`transport_counterpart_card`: $|Q|^{|B|-|A|}$ distinct counterparts).
   - **`S(3)` Cost-2 Unary Mark Minimum**: *Task*: separate a collapsed pair over form-free, instance-free `R2L` ([`U1/DerivationBasic.lean`](../../fm/lean/U1/DerivationBasic.lean)); *comparison class*: 4-constructor `Item` deltas (`newDatum, newForm, newInst, newRuleAll`); *cost measure*: primary item count $\mu_1$ and secondary arity sum $\mu_2$. [`Minimality.lean`](../../fm/lean/Minimality.lean) (`cost1_insufficient_general`, `mu2_unique`) and [`WdpBatch8.lean`](../../fm/lean/WitnessedDifference/WdpBatch8.lean) (`first_separation_cost_two_floor`) prove $\mu_1 \ge 2$ and collapse the two $\mu_2 \le 1$ syntactic unary marks (`U0`, `U1`) into one `Iso` class (`isoU1U0`) within the infinite `markK` tie family.
   - **Author's Intended Witness Tower**: [`sn_mssn_witness_tower.md`](../../atlas/papers/000_genesis/docs/worked_examples_appendix.md) defines `MSS-N` as the whole Minimal Symbol System and $S(0), S(1), \dots$ as forced glyph enlargements $g(m) = g_0 + \sum_{i=1}^m k_i$ ($k_i \ge 1$). *Example minimum*: conveying 3 outcomes starting from 1 glyph `a` under the *comparison class* of fixed-length-1 single-glyph reports (`cost measure`: distinct glyph types) forces 2 new glyphs (`a, b, c` $\Rightarrow S(1)=3$), whereas allowing variable-length words (`a, aa, aaa`) with a length reader solves the same task at $S(0)$ with zero new glyphs.
2. **Sense (b) — Symmetric Relations, Groups ($S_2, S_3, S_n$), & Frame Actions**:
   - `S2` (`x ≠ y`, $\mathrm{Aut}(S_2) \cong C_2$ via `Bool.not`) vs rigid pointed `D2` ($\mathrm{Aut}(D_2) = \{\mathrm{id}\}$, initial in `PtdRel`) in [`U1/PrimDiff.lean`](../../fm/lean/U1/PrimDiff.lean), [`PrimitiveDifference.lean`](../../fm/lean/PrimitiveDifference.lean), [`Mub6L1SnTower.lean`](../../fm/lean/MUB/Mub6L1SnTower.lean), [`TorsorAndOperations.lean`](../../fm/lean/TorsorAndOperations.lean), and [`PointedInitiality.lean`](../../fm/lean/PointedInitiality.lean).
   - 6-element `S3` frame group ([`ChalmersCoreBridge.lean`](../../fm/lean/ChalmersCoreBridge.lean)), Schur–Weyl projectors ([`CoupledRelationalProjectors.lean`](../../fm/lean/CoupledRelationalProjectors.lean)), and planar operad boundary port groupoid `ProfileAction` ([`SymmetricGateQuotient.lean`](../../fm/lean/Math/CategoryTheory/SymmetricGateQuotient.lean)).
3. **Explicit Refutations & Non-Derivations (`[LEAN SOURCE-INSPECTED]` / `[REFUTED]`)**:
   - `SnCarrier` stage tables (`carrierCard` `(0,1,2,2,4,5,6)`, `activeObstructions`, `cumulativeHistory`) are hardcoded `rfl`/`decide` tables that contradict `|Base G| = 1 + g + 3g^2` ([`SnCarrierPfp.lean`](../../fm/lean/Tfqm/SnCarrierPfp.lean): `no_alphabet_matches_stages_one_two`, `baseCard_36 = 3925`).
   - [`AdmitImport.lean`](../../fm/lean/Tfqm/AdmitImport.lean) keeps `snImport` (`TFQ-0510`, two boxed laws) and `mssnImport` (`TFQ-0528`) as inert `.openStatus` metadata (`sn_import_does_not_derive_apart`, licensed lift depth `D = 0`).
   - [`WdpBatch8.lean`](../../fm/lean/WitnessedDifference/WdpBatch8.lean) (`postnikov_preserves_pi0_refutes_sn_tower`, `TFQ-0520`) **refutes** identifying `S(n)` with a single-space Postnikov tower (`snPi0 0 = 0 ≠ 1 = snPi0 1`).
   - [`education/003_mssn/levels/README.md`](../../education/003_mssn/levels/README.md) records `MSS-2 ≠ S(2)`.

| Lean / Repo Construct | Formal Scope (`[LEAN SOURCE-INSPECTED]`) | Math / Philosophy Analogue & Strict Boundary (`[ANALOGUE / PROSE / BOUNDARY]`) |
|---|---|---|
| `sectionLift`/`retr`, `old_image_base` | Left inverse on `Base G`; `.nonDescent` off-image | **Split monomorphism / partial section–retraction** ($r \circ u = \mathrm{id}_A$ extended to $B \to A \sqcup \{\bot\}$); explicitly **not** an equivalence or Galois adjunction (`old_image_not_monotone_adjunction`). |
| `AnswerTransport`, `transport_counterpart_card` | Bare function extension along $u : A \hookrightarrow B$ | **Discrete-type extension along an injection** ($|Q|^{|B|-|A|}$ freedom); **not** a non-trivial Kan extension (no category/functor universal property). |
| `ObsQuotient`, `ZeroEquivalence.unary_descends_iff` | Unique factoring iff kernel fibers agree | **Setoid First Isomorphism / Myhill–Nerode congruence** (`DER-39`, `DER-600`). |
| `S2`, `Aut(D2)=1`, `Aut(S2)=C2`, `WPath` | Rigid pointed edge vs $C_2$-torsor; `WPath := PresIso` | **$C_2$-torsor** & **Leibnizian observational congruence**; `WPath` univalence is definitional while host-`=` univalence fails without `IsSetPres` / `OWE-350`. |
| `W..F`, `UnrestrictedGluing` vs `fork5` | 17 constructive + 4 classical laws; `fork5` Kripke model | **Intuitionistic apartness** (Heyting) & **Weak Excluded Middle (`WLEM`, Jankov logic)**. |
| `snImport`, `mssnImport` | Inert `imports` ignored by `coreHolds` (`Iff.rfl`) | **Inert metadata isolation** (unlike Frege/Tarski definitional extensions). |
| `snPi0 0 ≠ snPi0 1` | Disproof of fixed-space Postnikov identification | **Postnikov tower** (explicitly **refuted**). |
| `<>`, `U0Beginning`, Peirce / Spencer-Brown | Inert ground token vs `Bool` witness | **Prose context only (`AuthorityEffect: None`)**; U0 phenomenology stays unformalized ([`WitnessedDifference/Boundaries.lean`](../../fm/lean/WitnessedDifference/Boundaries.lean)). |

### 2.3 Omega Codex Progression (`U0 -> U1 -> S(n) -> MSS-N -> Pre-Genesis -> Genesis -> WDP`)

First, note two structural facts: (i) `atlas/dag` does not exist in the repository—the canonical DAG lives in [`dag/derivation_dag.json`](../../dag/derivation_dag.json) (`4,802` nodes: `2,096 DERIVED`, `2,696 OWED`, `10 IMAGINED`; `11,231` edges; `120` `terms_catalog` keys) and [`codex_spine.md`](../../dag/derivations/08_spine/codex_spine.md); (ii) the prompt sequence merges four distinct repository orderings ([`fm/lean/lakefile.toml`](../../fm/lean/lakefile.toml), [`source_catalog.yaml`](source_catalog.yaml), [`education/README.md`](../../education/README.md), [`codex_spine.md`](../../dag/derivations/08_spine/codex_spine.md), plus `Minimality.lean`'s syntactic `U0`/`U1` overload).

| Transition | Verified Sources & Checks | Exact Status Classification |
|---|---|---|
| **`U0 -> U1`** | [`U0Beginning.lean`](../../fm/lean/U0/U0Beginning.lean), [`u0_decision_memory/`](u0_decision_memory/README.md) (`13` Verified / `4` write / `36` split pairs) $\to$ [`U1/PrimDiff.lean`](../../fm/lean/U1/PrimDiff.lean), [`U1/PrimitiveCore.lean`](../../fm/lean/U1/PrimitiveCore.lean); `[RUST EXECUTED]` `core/wire_primitives` (`254/254`), `core/ooutwire_primitives` (`254/254`). | **Formal derivation on supplied host terms** (`R1 Floor` / `R2 Distinction`: `OWE-01`/`203`/`02`). Two-ness (`Bool` / single free orbit) is explicitly supplied by the host. |
| **`U1 -> S(n)`** | Formal finite `S2` & `S(3)` (`Minimality.mu2_unique`) vs `[ARCHIVED]` `SnCarrier`/`SnOffImage`, `snImport` (`AdmitImport.lean`), `TFQ-0520`; `[PYTHON EXECUTED]` `check_sn.py` (`85/85`), `check_mirror_witnesses.py` (pass). | **Split**: formal finite derivations for `S2` and `S(3)` item minimality; **non-derivation / refutation** for `S(0)..S(6)` tower counts and Postnikov tower claims. |
| **`S(n) -> MSS-N`** | `mssnImport` (`AdmitImport.lean`), `MSS-2 ≠ S(2)` ([`education/003_mssn/levels/README.md`](../../education/003_mssn/levels/README.md)), `check_mssn.py` (`39/39`), `licensed_lift_gate.rs` (`[RUST SOURCE-INSPECTED ONLY]`). | **Non-derivation & post-hoc crosswalk (`.openStatus`)**: `sn_import_does_not_derive_apart`, licensed lift depth `D = 0`. |
| **`MSS-N -> Pre-Genesis`** | `PreGenOp` / `AdmitCore` (`<>` ground) vs `education/001` & `source_catalog.yaml`; `[PYTHON EXECUTED]` `check_pre_genesis.py` (`30/30`). | **Chronological / editorial inversion (NOT a derivation)**: `Pre-Genesis` precedes `S(n)` and `MSS-N`; `S(n)` and `MSS-N` are not `AdmitCore` constructors. |
| **`Pre-Genesis -> Genesis`** | Inert `<>` (`GenesisConstruction.lean`) $\to$ bipartite `Bool` reductions ([`BridgeObligationReductions.lean`](../../fm/lean/WitnessedDifference/BridgeObligationReductions.lean)) and finite Genesis (`DerivationBasic`, `WdpBatch7..11`); `[RUST EXECUTED]` `genesis_tm` (`18/18`). | **Supplied-terms occurrence (`OWE-05`) + conditional finite Genesis**: `<>` alone supplies zero carrier elements. The checker reconstructs the reciprocal pair from the supplied occasion and both performances. Binding that pair to this byte receipt remains open ([`owe05_occurrence.md`](dag/derivations/02_genesis_original_open/owe05_occurrence.md)). Once carrier/regime terms are supplied, finite Genesis holds while `OWE-04`/`07`/`13` stay owed/priced. |
| **`Genesis -> WDP`** | `DiffObs`/`ZeroRel` $\to$ cochains, $\ell^1$ repair, FTC, `LocalGlobalSystem`, `ClaimTerms`, `EngineReasoningGates` (`R4–R7`). | **Conditional formal derivation & architectural extension**: bridges `R1–R3` into `R4–R6`; `OWE-33` discharged; `OWE-28` priced at `WLEM`; `OWE-350` open; **`R7`/`IMG-10` Not met**. |

### 2.4 What the "Finite Calculus" Is — Plus Its Real Relations to Regge Calculus and Riemann / Dirichlet Zeta

In [`witnessed_difference_programme.md`](../../atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme.md) and [`level_21_open_horizon_claim_ledger.md`](../../education/8_witnessed_difference_programme/levels/level_21_open_horizon_claim_ledger.md), the **Finite Obstruction Calculus (FOC)** replaces continuum limits and floating-point heuristics with exact finite arithmetic and typed obstruction accounting.

#### Four Lean Pillars (Disjoint Import Graphs, Architectural Unification) (`[LEAN SOURCE-INSPECTED (UNCOMPILED IN VM)]`)

1. **Ordered-Field Finite FTC ([`LocalCalculus.lean`](../../fm/lean/LocalCalculus.lean) $\to$ [`FundamentalCalculus.lean`](../../fm/lean/FundamentalCalculus.lean))**: Proves $F(b) - F(a) = \sum_p \mathrm{linear}(g) + \sum_p \mathrm{remainder}(F, g)$ (`finite_ftc`, `increment_flat`) over any decidably ordered field without completeness, Archimedean property, or $\mathbb{R}$.
2. **Simplicial Boundary Cancellation $\partial^2 = 0$ ([`BoundaryCancellation.lean`](../../fm/lean/BoundaryCancellation.lean))**: Exact signed deletion pairing (`d2_zero_unrestricted`, `d2_zero_general`) plus explicit signless and repeated-vertex countermodels.
3. **Discrete Cochain Complex, Repair Quotient $Q^1$, & Weighted $\ell^1$ Duality**:
   - `d1 (d0 f) = 0` ([`Difference.lean`](../../fm/lean/WitnessedDifference/Difference.lean));
   - Zero-import constructive `Int` port [`Math/WitnessedDifference/Obstruction.lean`](../../fm/lean/Math/WitnessedDifference/Obstruction.lean) (zero `Classical.choice`, `Quot.ind`, cleared denominators) proving `kappa_exact_sequence` ($0 \to H^1 \to Q^1 \xrightarrow{\kappa} \operatorname{im} d_1 \to 0$) and `closure_ratio_signature` ($0 \le \Gamma h \wedge 0 < \Phi \wedge \Gamma h \le c \cdot \Phi$);
   - Weighted cycle minimum $\Phi_1 = w_{\min}|h|$ (task: minimal repair cost on a cycle; comparison class: `Int` cochain repairs; cost measure: weighted $\ell^1$, [`CycleL1Minimum.lean`](../../fm/lean/Math/WitnessedDifference/CycleL1Minimum.lean)), box-cocycle weak duality ([`GeneralCertificate.lean`](../../fm/lean/GeneralCertificate.lean)), and anisotropic/$\ell^\infty$/$\ell^2$ counter-inequalities ([`WdpBatch8.lean`](../../fm/lean/WitnessedDifference/WdpBatch8.lean)).
4. **Unified `LocalGlobalSystem` & `WLEM` Pricing ([`LocalGlobalObstructionSchema.lean`](../../fm/lean/WitnessedDifference/LocalGlobalObstructionSchema.lean))**: Constructively unifies report closure (`DER-13004`), $\mathbb{Z}/2$ Čech contextuality, and `S3` gauge holonomy (`OWE-33` discharged; `OWE-28` $\equiv$ `WLEM` via `fork5`).

These four pillars have **disjoint Lean import graphs**; no single Lean theorem imports all four. They are paired operationally with **fiber factorization** (`semiring_lumpability.rs`), zero-float Rust exact rationals ([`code/rust/lib.rs`](../../code/rust/lib.rs) `ExactRat` / `BigRational`), primal–dual verification ([`phi1.rs`](../../code/rust/functional/phi1.rs)), flat ($K = 0$) vs. curved ($K \neq 0$) LP routing ([`layer1_foc.rs`](../../code/rust/wdp/coda/layer1_foc.rs) — `[RUST SOURCE-INSPECTED ONLY]`), and explicit `Terms` tracking across `4,982` `supplies_terms` edges ([`dag/terms_ledger.md`](../../dag/terms_ledger.md)).

#### Relation to Regge Calculus ([`REGGE_WALK.md`](../../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/REGGE_WALK.md))

- **Genuine Structural Overlap**: Discrete Regge geometry exhibits the same mechanics: finite simplicial incidences ($\partial^2 = 0$), spanning-tree gauge erasure on triangles leaving cycle holonomy (`diag(1,1,-1,-1)` in 6-sector rational normal transport) and deficit angles (`π/3` in 2D, `2π - 5 acos(1/3)` in 3D, `2π - 5 acos(1/4)` in 4D), non-abelian Borel DFM curvature $K = bA + A \cup A$ with discrete Bianchi identity $D_A K = 0$, and $\ell^1$ closure cost on boundary fillings.
- **Explicit Boundaries (`[ANALOGUE / PROSE / BOUNDARY]`)**: Regge metrics, hinge areas, gluing conventions, and spin lifts are **supplied** inputs, not derived from `U0`/`S(n)` (`TFQ-1212` is an imported assumption in the DAG). Full 4D edge-derived hinge transport with $\mathrm{Spin}^+(1,3;\mathbb{Q}(i))$ spin-frame dressing preserving the discrete Dirac action remains **`OPEN`** (`TFQ-1137`, `DFM-REGGE-GRAVITY-FENCE`), as does any continuum convergence claim.

#### Relation to Riemann / Dirichlet Zeta ([`experiments/riemann_hypo/docs/grh-projection/README.md`](../riemann_hypo/docs/grh-projection/README.md), [`candidate-lemma.md`](../riemann_hypo/docs/grh-projection/candidate-lemma.md))

- **Genuine Structural Overlap**:
  1. *Character descent*: Reducing Dirichlet characters mod $12 \to 4$ obeys the exact `unary_descends_iff` fiber test, where multiplicative structure turns the single value $\chi(5)$ into the descent decider ([`MirrorWitnessTransport.lean`](../../education/002_sn/lean4/MirrorWitnessTransport.lean)).
  2. *Shared-witness covolume accounting*: In the compact Dirichlet GRH study, rearranging two bounds on a common witness ($d(H-A) \le V+I$, $V \le n(H-mR+B)$) reproduces the same missing-rank signature. Formalizing positivity on `GRH.SeesawEndgame.Terms` in Core Lean `v4.33.0` ([`SeesawEndgameCompression.lean`](../riemann_hypo/docs/grh-projection/paragraph_compression/SeesawEndgameCompression.lean)) eliminates a crude bound in `grh-compact` (`49,372 -> 49,367` in non-mutating scratch audit).
  3. *Primitive-cycle generating series*: Counting primitive cycles over finite alphabets yields formal dynamical zeta functions $Z(s)$ structurally analogous to Euler products.
- **Explicit Obstructions (Does NOT Derive RH / GRH)**:
  - **Off-line counterexample**: Removing 8 letters from a 16-letter alphabet produces an abstract system that **satisfies exact lift recovery `r(u(a)) = a` and cost-preserving reversal**, yet has $Z(s) = (1 - 8\cdot 16^{-s}) / (1 - 16\cdot 16^{-s})$ with a zero at **$s = 3/4$** off the critical line ([`astra-necklace-checks.json`](../riemann_hypo/docs/grh-projection/receipts/astra-necklace-checks.json)).
  - **Shear & full-rank obstructions**: Visible Gram determinants under unimodular shear suffer $5^{n+1}$ denominator blowup ([`QuotientShear.lean`](../../fm/lean/Math/NumberTheory/QuadraticForms/QuotientShear.lean)); full rank $n = d$ (Route 1B) is blocked by `isSpread_hyperplane_countermodel`; and the core arithmetic bridges (joint theta-lift determinant certificate, projector coverage $\alpha$, and varying-CM `ZeroFreeTwist` elimination) remain **`OPEN`**. `S(n)` and `Z(D)` capture the algebraic descent/cost pattern, not the analytic zeros of $\zeta(s)$ or $L(s, \chi)$.

### 2.5 Agentic AI Systems — Formal Mechanisms vs. Documented Failure Modes

On finite mathematical models, Omega Codex proves four safety-critical mechanisms (`[LEAN SOURCE-INSPECTED]` + `[RUST SOURCE-INSPECTED ONLY]`):

1. **Lossless Handoff & Anti-Confabulation**: [`EncounterPerformance.lean`](../../fm/lean/EncounterPerformance.lean) (`warrantsAt_iff`), [`EngineReasoningGates.lean`](../../fm/lean/WitnessedDifference/EngineReasoningGates.lean) (`evalDescentGate_iff_descends`), and [`AccountabilityInstances.lean`](../../fm/lean/WitnessedDifference/AccountabilityInstances.lean) (`no_promotion`) enforce fiber preservation across summary boundaries—illustrated concretely by [`u0_decision_memory`](u0_decision_memory/README.md) (`13/16` `"Verified"` runs masking `36` write-vs.-withhold conflicting pairs) and [`FiniteRecords.lean`](finite_record_controls/FiniteRecords.lean) (`[16, 24, 24]` 2-bit $\mathbb{F}_2$ census).
2. **Authority Firewall & Non-Promotion**: [`Authorization/AuthIncompleteness/Core.lean`](../../fm/lean/Authorization/AuthIncompleteness/Core.lean) (`split_fiber_blocks_total_authorization`) and [`ZeroObstructionWithoutFidelity.lean`](../../fm/lean/WitnessedDifference/ZeroObstructionWithoutFidelity.lean) (`admission_blind`, `zero_fill_loses_fidelity`) prove $\Phi_1 = 0$ alone never guarantees shared-edge fidelity; [`layer8_fda.rs`](../../code/rust/wdp/coda/layer8_fda.rs), [`three_role_gate/lib.rs`](../../code/rust/three_role_gate/lib.rs), and [`enforcement_governance_woland.rs`](../../code/rust/core/contracts/enforcement_governance_woland.rs) separate Woland diagnostics (`AuthorityEffect: None`) from Blackrod enforcement.
3. **Spliceable `Claim/Terms/Receipt` Ledgers & Echo-Chamber Defense**: [`ClaimTerms.lean`](../../fm/lean/Reasoning/ClaimTerms.lean) (`splice_ok_iff`), [`ObservationIdentity.lean`](../../fm/lean/ObservationIdentity.lean) (`witnessCount` origin deduplication), and [`EngineReasoningGates.lean`](../../fm/lean/WitnessedDifference/EngineReasoningGates.lean) (`adversarial_suite_zero_false_passes`: 0/6 false passes across 5 formal attack classes), alongside [`WolandAcceptanceSuccessor.lean`](../../fm/lean/WitnessedDifference/WolandAcceptanceSuccessor.lean), [`checks_g03/claim_terms.rs`](../../code/rust/checks/checks_g03/claim_terms.rs), and [`receipt_envelope.rs`](../../code/rust/core/kernel/receipt_envelope.rs).
4. **Anti-Wireheading & Finite Probe/Reset Budgets**: [`SelfUpdateAdoptionGate.lean`](../../fm/lean/WitnessedDifference/SelfUpdateAdoptionGate.lean) (`heldOutHash` binding + `diagNeg`), `WdpBatch7.closure_round_bound_allPairs` ($n(n-1)/2$), [`FiniteRecords.lean`](finite_record_controls/FiniteRecords.lean) (`reset_floor`), and [`authorization_incompleteness/paper.md`](authorization_incompleteness/paper.md) forcing explicit `unresolved`/`open` terminals under halting/Rice bounds.

**Mandatory Failure Modes, Trade-Offs & Unproven Empirical Efficacy (`[ANALOGUE / PROSE / BOUNDARY]`)**:

1. **Liveness Collapse & Unconditional Refusal**: Fail-closed checking without calibrated repair collapses pilot throughput: [`004_oepfp/README.md`](../../education/9_omega_engine_documentation/004_oepfp/README.md) records `13/378` accepted replies overall (`0/300` Nemotron, `0/40` on `PO035`, `22` Markdown-fence failures on Claude). Worse, [`layer8_fda.rs`](../../code/rust/wdp/coda/layer8_fda.rs) currently returns `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE` whenever any `ExternalAuthorityGrant` is passed, blocking automated promotion even at $\Phi_1 = 0, \Gamma_2 = 0$.
2. **Specification / `Terms` Completeness Burden**: `warrantsAt_iff`, `ClaimTerms.nodeOk`, and `AdoptUpdate` check consistency strictly relative to pre-declared `q`, `f`, `Terms`, and `heldOutHash`; omitted constraints or mis-specified terms still pass.
3. **Spoofed or Correlated Provenance (`OWE-11001`)**: `ObservationIdentity` and `three_role_gate` check text identifiers without cryptographic execution attestation or model-independence proofs (`OWE-11001` open in [`dag/derivations/12_reasoning/README.md`](../../dag/derivations/12_reasoning/README.md)).
4. **Combinatorial & Rational Scaling**: Finite table/context enumeration (`Fin n` / $2^n$) and exact `BigRational` LPs (`layer1_foc.rs`) require domain compression before scaling to open-ended high-dimensional agent states.
5. **No Controlled Live A/B Benchmark & Unwired Runtime (`OWE-11000`, `OWE-11002`, `R7`/`IMG-10`)**: Historical `coda_atlas` pilots were invalidated, live Woland emission/descent (`OWE-11000`/`11002`) and self-hosted Codex tooling (`R7`/`IMG-10`) remain **`OPEN`**, and Lean proofs do not establish Rust/Python equivalence or empirical LLM superiority.

---

## 3. Reasonable Next Development Steps

1. **`Dev-1` — Close the `S(2) -> S(3)` Item-Cost-to-Glyph-Count Bridge (`TFQ-0514`)**: Formalize a concrete spelling map in Lean translating 4-constructor `Item` deltas (`Minimality.lean`) into glyph counts $g(m)$ under [`sn.ebnf`](../../education/002_sn/grammar/sn.ebnf) / [`mssn.ebnf`](../../education/003_mssn/grammar/mssn.ebnf), replacing hardcoded `SnCarrier` and `sixCostTwoMinima` stubs with derived counts.
2. **`Dev-2` — Thin Lean Unification Adapter Across the Four FOC Pillars**: Add a lightweight, Lean-core-only adapter module (introducing zero custom `axiom` declarations) linking `ZeroEquivalence.Kernel` / `DiffObs` $\to$ `Obstruction` ($Q^1, H^1, \kappa$) $\to$ `LocalGlobalSystem` $\to$ 1D path `FundamentalCalculus` without rewriting existing pillar modules.
3. **`Dev-3` — Wire Safe Runtime Liveness & Grant Verification (`layer8_fda.rs`, `OWE-11000`, `OWE-11001`, `OWE-11002`)**:
   - Replace the `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE` placeholder in [`layer8_fda.rs`](../../code/rust/wdp/coda/layer8_fda.rs) with cryptographic signature + scope + freshness verification (staying fail-closed when absent/invalid);
   - Add bounded, schema-preserving formatting/syntax repair loops prior to the FDA firewall so pilot liveness recovers from `13/378` without relaxing semantic soundness;
   - Bind process/provider execution receipts to `ObservationIdentity` (`OWE-11001`) and wire live `ClaimTerms` + descent checks (`OWE-11000`, `OWE-11002`).
4. **`Dev-4` — Controlled Multi-Turn Agentic A/B Benchmark**: Run a pre-registered multi-turn evaluation comparing unconstrained agent handoffs vs. `WDP/CODA`-gated handoffs (tracking split-fiber errors caught, echo-chamber rejections, liveness/completion rate, and token cost per solved task).
5. **`Dev-5` — Reproducible Verification & Pending Prompt Completion**: Restore pinned Lean `v4.33.0` and an offline Cargo cache; publish a `HEAD`-pinned replacement for the off-HEAD [`checkpoint_verification.json`](../../fm/lean/checkpoint_verification.json); and retry the two weekly-limited `fugu` prompts (`07_mub-leaf`, `08_frozen-genesis`) after `2026-12-07 00:00 UTC` without altering existing `prompt.md` or earlier receipt bytes.
6. **`Dev-6` — Scoped Advance on `R7`/`IMG-10`, GRH (`N1–N7`), and Regge (`TFQ-1137`)**: Implement a second Codex rewrite-rule judgment (e.g., `ClaimTerms` splice checking) inside `checkerRules` alongside `DER-14901`, while executing the self-contained GRH open DAG ([`FREE_MODEL_PROMPT_DAG.md`](../riemann_hypo/docs/grh-projection/paragraph_compression/FREE_MODEL_PROMPT_DAG.md)) and `TFQ-1137` Regge spin-frame fence separately on explicit `Terms`.

---

## 4. Next Research Questions

1. **`RQ-1` — Universality & Minimal Extensions of `(X, V, δ, Z)`**: Given a bare difference kernel `Kernel`, what is the minimal additional algebraic structure (grading, 2-cells, additive weights) needed before $\ell^1$ repair duality, non-abelian holonomy, and `WLEM` gluing separations emerge inevitably?
2. **`RQ-2` — Glyph Growth `g(m)` vs. Item Cost `μ_1` vs. Prefix Coding (`DER-501`/`502`)**: Under what exact reader/delimiter conditions does variable-length coding (`a, aa, aaa`) eliminate forced glyph lifts, and what operational bound forces $k_i \ge 1$?
3. **`RQ-3` — Minimal Bridge for `Pre-Genesis -> Genesis` (`OWE-05`)**: What is the weakest explicit set of supplied `Terms` bridging inert `<>` to bipartite `Bool` / `DiffObs` without silently importing host `Bool` (`OWE-01`)?
4. **`RQ-4` — Arithmetic Zeta Boundary**: Given the off-line counterexample $Z(s) = (1 - 8\cdot 16^{-s}) / (1 - 16\cdot 16^{-s})$ (zero at $s = 3/4$ despite exact recovery `r(u(a)) = a`), what quantitative arithmetic term distinguishes true Dirichlet $L$-functions and theta-lift minors from abstract recoverable cycle systems?
5. **`RQ-5` — Discrete Regge / Bianchi Closure (`TFQ-1137`)**: What minimal metric + gluing terms make ordered dual 3-cell Bianchi words close cleanly and preserve the discrete Dirac action under $\mathrm{Spin}^+(1,3;\mathbb{Q}(i))$ frame dressing?
6. **`RQ-6` — Safety–Liveness Frontier in Agentic Pipelines**: How does total token cost and task completion rate scale as a function of repair-loop budget and `Terms` granularity across heterogeneous model families?
7. **`RQ-7` — Host Univalence (`OWE-350`) & Minimal Self-Checking (`R7`/`IMG-10`)**: Which finite-presentation invariants strictly require non-UIP Cubical Agda host identity beyond witnessed `WPath`, and what is the minimal rewrite-rule complexity of a self-checking Codex interpreter?

---

## 5. VM Verification Snapshot (`HEAD = d5b7f308cdf10f889c389ff1f351779a9722848a`)

| Check | Outcome | Notes |
|---|---|---|
| `python3 -B experiments/0_u0_u1_genesis_results/verify.py` | `22 completed, 2 limited` (exit `1`) | Expected nonzero exit due to `fugu` HTTP 429 on `07_mub-leaf` and `08_frozen-genesis`. |
| `test_verify.py` (`unittest`) | `3/3 OK` (exit `0`) | Offline verifier regression checks pass. |
| Rust zero-dep crates (`rustc --test`) | `254/254`, `254/254`, `18/18`, `4/4` (exit `0`) | `core/wire_primitives`, `core/ooutwire_primitives`, `genesis_tm`, `core/constants`; external-dep crates uncompiled (`/opt/cargo/registry/cache` empty). |
| Education grammar & witness scripts | `30/30`, `85/85`, `pass`, `39/39` (exit `0`) | `check_pre_genesis.py`, `check_sn.py`, `check_mirror_witnesses.py`, `check_mssn.py`. |
| Education `pytest` (`001`+`002`, `003`) | `215 passed, 2 failed`; `003` collection error | Missing optional environment packages `PyYAML` and `numpy`. |
| Lean keyword scan (`2,291` active + cited `.lean` files) | `0` custom `axiom`, `1,492` `sorry`, `14` `opaque` | `sorry` confined exclusively to `MUB/Challenge*` (`86`) and `ProofChecks/Tfqm/Contract/Challenge/*` (`1,406`); `lean`/`lake` absent in VM. |
| Live DAG ([`dag/derivation_dag.json`](../../dag/derivation_dag.json)) | `4,802` nodes, `11,231` edges, `120` terms | `2,096 DERIVED`, `2,696 OWED`, `10 IMAGINED`; `94 OPEN` / `26 retired` terms. |
