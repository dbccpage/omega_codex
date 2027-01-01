# ANA-000-ALEPH — Consolidated Foundational Mathematics

**AuthorityEffect:** None (`certified_implies_authorized: false`).
**Canonical program:** `atlas/ANA-000-ALEPH/` (shared Lean library ownership in `fm/lean/`; production Rust ownership in `src/aleph/`, `src/alephir/`, and `src/normal_forms/`; retired staging directories `atlas/ANA-000-ALEPH/{lean4,code}/` eliminated 2026-12-27).
**Verified toolchain:** `leanprover/lean4:v4.35.0` (`lake --dir fm/lean build AlephCore aleph-lean-check AlephIR`, 122 jobs, exit 0; zero `sorry`, zero `admit`, zero new custom axioms; zero `Classical.choice` across all 69 new theorems in `Aleph.Core.0.2..0.10`) · Rust `rustc 1.99.0` (`src/aleph` 108/108, `src/alephir` 58/58, `src/normal_forms` 5/5).
**Companion canonical files:** [foundational_dag.md](foundational_dag.md) · [paper_claim_ledger.md](paper_claim_ledger.md) · [paper_rust_reference_map.yaml](paper_rust_reference_map.yaml) · [paper_lean_reference_map.yaml](paper_lean_reference_map.yaml) · [migration_ledger.md](migration_ledger.md) · [operads_and_antibodies.md](operads_and_antibodies.md) · [paper_change_log.md](paper_change_log.md).

## Consolidated Synthesis (2026-12-25)

### 1. Abstract

This manuscript consolidates three overlapping foundational streams—`atlas/ANA-000-ALEPH`, `experiments/006_below_above_outside_lean`, and the finite foundational nucleus of `atlas/ANA-004-WDP`—into one acyclic, Lean-checked mathematical program without duplicating shared definitions owned by `fm/lean/`. On declared host **terms** (`Terms`, `holds_on`), the established nucleus comprises: (i) an incomparable root antichain (`PreMark`, `MinusOne`, `AlephCore.Fence`), (ii) one unified functional obstruction kernel (`O`, `Factors`, `Joint`, `ZeroEquivalence.Kernel`, `ThetaFam`), (iii) the Two Rules obstruction algebra (`RR-10` constructive `Acc` termination plus `AB33`/`AB34`/`AB36` separations), (iv) `Lift`/`Forget` underdetermination and operadic boundaries (`UAWD003`, `SpkUawdSnippet`, `RR-5`, `RR-6`, `RR-8`, `A29`, `A30`), (v) `Aleph` capacity/erasure and `AlephIR` demand-sensitive normalization, and (vi) explicit Below/Above/Outside-Lean boundaries. What remains unestablished—most sharply, a bearer-free Anhypostatic Calculus and a non-Boolean bridge from `MinusOne` confrontation to functional obstruction—is fenced explicitly as an open research frontier.

### 2. Foundational Research Question & Scope

The program tests how much relational, obstruction-theoretic, and compositional mathematics can be built without granting unpriced independent constituents. Every result distinguishes five axes: **Theorems** (Lean-checked consequences of declared premises), **Definitions** (named interfaces), **Host-level representations** (priced Lean `Type`, `Prop`, `Eq`, `Quot.sound`, `Classical.choice`), **Interpretations** (prose readings outside Lean), and **Open research hypotheses** (including the Anhypostatic frontier).

### 3. Host Mathematics and Represented Mathematics

Lean core is a priced metalanguage, not an ontological bottom (`NO BOTTOM IN LEAN`). Even empty and one-token definitions consume host universes, types, propositions, equality, elimination, and quantification. Constructive zero-axiom results, `[propext, Quot.sound]` quotient results, and `[Classical.choice]` classical results are reported separately in `paper_claim_ledger.md` and `#print axioms` logs. Mathlib is excluded from `fm/lean/Aleph`, `fm/lean/Aleph/Core`, and `fm/lean/AlephIR` (enforced by `fm/lean/Aleph/check_import_boundary.py`; historical `atlas/ANA-000-ALEPH/lean4/AlephCore/` retired 2026-12-27).

### 4. Primitive Terms and Their Limitations (Root Antichain)

The provisional linear chain fails at its roots. Three incomparable starting modules stand on the host floor (see [foundational_dag.md](foundational_dag.md)):
- **`PreMark`** (`fm/lean/Aleph/0.0.0.0.0.PreMark.lean`) → `Mark` (`Unit`) vs `EmptyCarrier` (`Empty`).
- **`MinusOne`** (`fm/lean/Aleph/0.0.0.0.0.MinusOne.lean`, `fm/lean/Aleph/0.0.0.0.0.MinusAlephCore.lean`, plus extracted viable non-duplicate core in `fm/lean/Aleph/Core/HistoricalMinusOne.lean`) — confrontation tokens, roles, polarity, gluing (Tiers 0–3).
- **`AlephCore.Fence`** (`fm/lean/Aleph/Core/1.0.Core.lean`, migrated from historical `lean4/AlephCore/1.0.Core.lean`, retired 2026-12-27) — 12-encoding refusal boundary (`exposure_at_least`, `nothing_follows`).

No edge derives `PreMark` from `MinusOne` or `AlephCore.Fence` from `MinusOne`; those remain explicit missing edges.

### 5. Difference, Relation, and Core Boundary

Primitive distinction (`Irrefl`) does not supply symmetric or cotransitive apartness (`AlephCore.FoundationalEquivalences.irrefl_not_symm_witness`), nor is every witnessed irreflexive relation realizable as an obstruction relation (`directedEdge_not_O`). `AlephCore.Fence` refuses twelve standard encodings of "AlephCore" as a number, singleton, totality, substance, state, or relation.

### 6. Witnesses, Reports, and Obstruction

On a supplied report `pi : X → R` and demand `need : X → Q`, `O pi need a b := pi a = pi b ∧ need a ≠ need b` blocks every total decoder (`O_blocks_factors`). `AlephCore.Kernel.O`, `Aleph.Obstruction.O`, and `Aleph.MinusOne.KernelO` are definitionally identical (`AlephCore.FoundationalEquivalences.one_O_iff_aleph_O`). On Boolean validity demands, `FiberConstant` equals `AuthorizationIncompleteness.Adequate` (`fiberConstant_iff_authAdequate`). Realized-fiber quotient descent differs from total `Factors` on the empty source (`empty_source_fiber_constant_not_factors`) unless `report` is surjective or the codomain is inhabited.

### 7. The Two Rules and Obstruction Algebra

The Two Rules (*1. Remove obstruction; 2. Otherwise, build structure*) are audited strictly in `fm/lean/Aleph/Core/0.3.TwoRulesObstructionAlgebra.lean` and `0.4.RepairMinimality.lean` (split from historical `lean4/AlephCore/010_TwoRulesObstructionAlgebra.lean`, retired 2026-12-27):

| Status Dimension | Verdict | Exact Lean Anchor |
|---|---|---|
| Assumes vs detects vs represents vs derives obstruction | Separated | `Cert` / `O` / `findObstructionList` / `O_blocks_factors` |
| Removes obstruction vs replaces demand | Strictly separated (`AB34`) | `demand_change_ne_obstruction_removal` (axiom-free) |
| Warrant vs authorization | Strictly separated (`AB33`) | `warrant_does_not_entail_authority` (axiom-free) |
| Termination of bounded two-rule steps (`RR-10`) | Constructive `Acc` | `lexAcc`, `moveDecreases`, `moveTerminates` (axiom-free) |
| Exhaustion of repair space | Open proof obligation per model | Failed search ≠ `¬ ∃ repair` (`termination_not_progress`) |
| Preservation, progress, confluence, repair-order independence | Mutually independent | `extension_can_destroy_protected_demand`, `fork_not_confluent`, `progress_not_termination`, `repair_order_not_confluent`, `confluent_allows_nonminimal_step` |
| 6-way repair minimality (`AB36`) | Strict downward chain; reverses refuted | `no_least_repair`, `pq_locally_irreducible_not_card_min`, `pqr_locally_irreducible_not_inclusion_minimal` |

### 8. Witnessed Difference Programme (WDP) — Integrated Mathematical Nucleus

WDP is not a parallel foundational system. Its finite obstruction core coincides definitionally with `AlephCore.Kernel.O` and `AlephCore.Dual.Observer X A ≃ OmegaCodex.ZeroEquivalence.Kernel X A` (`observer_zeroRel_iff_kernel_zeroRel`). Its genuinely distinct additions—linear cochain/cycle period (`IR-2 > IR-1` in `Aleph.«0.4.0.0.0.CyclePeriod»`), `FiniteLiftObstruction`, discrete `ℓ¹` dual certificates, and finite process composition—live canonically in `fm/lean/`. Seven previously orphaned zero-Mathlib WDP Lean modules (`FiniteStateEffectReadout`, `DistinctImageCompletion`, `QuantumImports`, `CARResponseWitness`, `TrotterCharPoly`, `WdpSyntax`, `WdpParser`) were migrated to `fm/lean/Math/WitnessedDifference/` and verified on Lean `v4.35.0`, fixing the live broken import in `FiniteProcessComposition`. Twelve Mathlib-dependent analytic/physical WDP companions remain fenced in `atlas/ANA-004-WDP/` with explicit pointer to this canonical program.

### 9. Presentation-Relative Mathematics

`Aleph.Dynamics.Future` equals `AlephIR.KernelCongruence.ThetaFam` for a single demand over unary word contexts `CtxOf (unaryGen step)` (`AlephCore.FoundationalEquivalences.dynamics_future_iff_thetaFam`, axiom-free). Fixing the context class `CtxOf` is essential: allowing all functions collapses `ThetaFam` to equality (`thetaFam_univ_collapse`). On a 3-element carrier, a binary context separates states indistinguishable under all unary iterations (`binary_breaks_unary_on_three`, `RR-8`).

### 10. Local Adequacy and Globalization Obstruction

Local satisfiability does not entail untagged joint satisfiability (`left_local`, `right_local`, `untagged_joint_impossible`, `tagged_joint_exists` in `AlephCore.«030_HostCommitmentsAndBoundary»`), matching the estate's cycle/holonomy obstructions (`c09_four_vertex_tree_no_global_section`, `c10_k4_three_color_closed_walk_no_global`, `bell_local_green_global_red`).

### 11. Lift and Forget (Before `Aleph`)

`Lift` and `Forget` are definable before `Aleph` as host-relative tests (`AlephCore.Dual.Words`, `AlephCore.«020_LiftForgetAndOperadBoundaries»`). Key established limits:
- Finite underdetermination & minimal residual `|R| ≥ 2` (`finite_underdetermination`, `minimal_residual_repair`, `UAWD003`).
- Pairwise non-isomorphic lift/forget models (`mSep_not_iso_mCol`, `mSep_not_iso_mSwap`, `mCol_not_iso_mSwap`) and no upper safe transitive equivalence (`no_upper_safe_eq`).
- Unary pairing obstruction: `Pairable` on a unary signature with `F ∘ L = id` collapses `α` to a subsingleton (`pairable_subsingleton`, `RR-5`), with `(TotalCut, AssocCut, ExchangeCut, ContextL)` mutually independent (`cut_laws_independent`).
- Non-multiplicative residual capacity (`residual_comp`, `residual_capacity_non_multiplicative`, `RR-6`).
- Operadic boundaries: any 1-color operad with a binary op under total substitution inhabits every arity `k + 1 ≥ 1` and admits no finite cover (`A29_one_color_binary_operad_infinite_arities`, `A29_no_finite_cover`); non-composable colored operads admit non-isomorphic binary hom-sets (`A30_non_iso_binary_hom_sets`).
- `RN-010`: `no_complete_lift_in_countermodel` refutes unconditional receipt-equivalence iff complete lift.

### 12. Aleph, 13. Aleph IR & Normal Forms, 14. Executable Computation

Parts II–XI below carry the full verified `Aleph` (`Capacity`, `Erasure`, `Algebra`, `Chains`, `LiftSchedules`), `AlephIR` (`IR1`–`IR4`, `SymbolGame` partial refusal, `IrLedgerCore`, `KernelCongruence`), `NormalForms` (`FaithfulNormalization`, `RR-7`–`RR-9`), and independent-memory (`TS-01`, `TS-03`) developments. Executable computation is strictly separated from classical noncomputable existence (`total_factorization`): `findObstructionList` (`fm/lean/Aleph/Core/0.8.ExecutableObstructionSearch.lean`), `RawTerm` / `evalRaw` (`fm/lean/Aleph/Core/0.5.LiftForgetUnderdetermination.lean`), `aleph-demand-check` (`fm/lean/AlephIR/DemandCheck.lean`), `aleph-lean-check` (`fm/lean/Aleph/Core/AlephCheckMain.lean`), `src/aleph/` (`A1`–`A2` structured `AlephError` & fail-closed wire serialization + pure-Rust `exact_rational`, `stage024`, `exact_linear_algebra`, `cochain_obstruction`, `finite_algebra`, `quantum_state_transfer`, `simplicial_gauge_gravity`, `chapter_controls`, `grammar_codec`, `observation_construction`, `sn_kernel`, `genesis_controls`, `sheaf_hott_regge_controls`, `finite_models`), `src/alephir/` (`F1`–`F4` clean architecture + `generalize`/`detect`/`compress` + `distinctions_parity`), and `src/normal_forms/src/cochain/hodge_zfnf.rs` execute deterministically on explicit finite inputs.

### 15. Below, Above, and Outside Lean

- **Below Lean (priced host):** `Type`, `Prop`, `Eq`, inductives, recursion, `Quot.sound`, `propext`, `Classical.choice`. No bottom exists inside Lean.
- **Above Lean (executable/certified artifacts):** `findObstructionList` (sound & complete on finite lists), `RawTerm`, `aleph-demand-check`, `WdpSyntax`/`WdpParser`, `CARResponseWitness`, `TrotterCharPoly`.
- **Outside Lean (unestablished by syntax alone):** `vacuous_premise_soundness_gap` (`False → C` checks with zero axioms), `interpretation_underdetermination` (identical syntax, distinct models), premise justification, and empirical/physical correspondence.

### 16. Deduplication Matrix (Categories A–G) & Scoped Countermodels

| Category | Pairs | Status / Witness |
|---|---|---|
| **A (Definitional)** | `AlephCore.Kernel.{O,Factors,Joint}` ≡ `Aleph.{Obstruction,Refinement}.*`; `FiberConstant` ≡ `AuthIncompleteness.Adequate` (`Bool`); `AlephIR.{FiniteLiftObstruction,MarkedPartition}` ≡ `fm/lean/Aleph/*` | Compiled (`Iff.rfl` / `rfl`); `AlephIR` duplicates **retired** |
| **B (Provably equiv.)** | `AlephCore.Dual.Observer` ≃ `ZeroEquivalence.Kernel`; `ReportDecoder` ⇐ `AlephCore.Kernel`; `Dynamics.Future` ↔ `ThetaFam` (unary `CtxOf`) | Compiled in `AlephCore.«000_FoundationalEquivalences»` |
| **C (Conditional)** | `FiberConstant` ↔ `Factors` (needs `report` surjective or `Nonempty Q` + choice); `MinusOne` ↔ `KernelO` (`Bool` bridge only) | Separated by `empty_source_fiber_constant_not_factors` |
| **D (Strictly stronger)** | `IR-2` > `IR-1`; multi-port > unary (`RR-8`); `Least` > `InclusionMinimal` > `LocallyIrreducible` > `Sufficient` (`AB36`); `Joint` > `Local` | Compiled in `AlephCore.{010,020,030}` |
| **E/F (Distinct / Incompatible)** | Obstruction witness ≠ removal; removal ≠ demand change (`AB34`); warrant ≠ authority (`AB33`); refusal ≠ negation (`AB32`); `Irrefl` ≠ apartness; `no_local_pr_box` scoped strictly to deterministic local `Bool → Bool` | Compiled in `AlephCore.{000,010,020,030}` |

### 17. The Anhypostatic Frontier (`AC-0`..`AC-3`; Rounds 1–6 Investigation)

Retained in `experiments/006_below_above_outside_lean/anhypostatic_calculus/{v000.md,...,v006.md}` and **fenced strictly apart from established claims**. The seven transcripts (Rounds 1–6; Round 5 exists as two parallel, differently-prompted investigations, `v004.md` and `v005.md`) form a completed preliminary investigation, not yet a derivation resolving the root antichain in [foundational_dag.md](foundational_dag.md). Full claim-by-claim crosswalk: [anhyp_crosswalk.md](anhyp_crosswalk.md).

| Document | Principal Contribution | Verdict |
|---|---|---|
| `v000.md` (Round 1) | Absolute foundational boundary; no uniquely determined calculus from an unspecified beginning | Retain boundary results |
| `v001.md` (Round 2) | First term, obstruction removal, warrant vs authority, incomparable repairs | Retain mathematical results |
| `v002.md` (Round 3) | Representation, recognition, participation, co-arising, two-world cosmology problem | Retain as research motivation |
| `v003.md` (Round 4) | Contrastive transfer without bearer identity; `<AB><CD>` alignment obstruction; joint establishment | Retain conditional results |
| `v004.md` (Round 5a, DeepSeek) | `AC-0`..`AC-3` non-linear dependency audit; Round 4 invariance question answered: an invariant binary verdict under full independent slot renaming is constant, so it cannot validate an endpoint-specific bridge | Retain scoped results |
| `v005.md` (Round 5b, Fugu) | Tyranny of representation: semantic claims are convention-relative; host-level classification of invariant Boolean consequences (constant on `~C`-classes) | Retain scoped results |
| `v006.md` (Round 6) | Co-arising: bridge-indexed complementarity (CM1), all-bridge collapse, scalar gap `G` refuted as complete invariant, co-arising target D not yet expressible | Retain scoped results |

- **Central restriction:** `Demand for a distinction ≠ Evidence of a distinction`.
- **Four separated research targets (linear dependency not assumed):** `AC-0` (what warrants representation?), `AC-1` (what warrants recognition?), `AC-2` (what warrants correspondence? — conditional progress here), and `AC-3` (what warrants persistence?). `v003.md`'s Symbol Game experiment imports a parser, delimiters (`< >`), slots, glyph recognition, and rewriting rules; it tests behavior inside a supplied representation, not `AC-0` or `AC-1`.
- **Finite alignment obstruction (`AC-2`, generalizing `<AB><CD>`):** Given two finite contexts each containing $n$ distinguishable but symmetrically presented constituents with all bijective alignments initially admissible, there are $n!$ possible alignments. Any report that deterministically identifies the exact alignment must distinguish at least $n!$ possibilities, giving minimum binary encoding capacity $B_{\min} = \lceil \log_2(n!) \rceil$ bits ($n = 2 \to 1$, $3 \to 3$, $4 \to 5$, $5 \to 7$, $10 \to 22$). This is an application of the existing projection obstruction kernel (`AlephCore.Kernel.O` / `Aleph.Obstruction.O`): correspondence cost can exceed either local presentation's description cost. It establishes a requirement on cross-context discrimination, **not** physical persistence or a persistent checker.
- **Compiled controls (`AlephCore.«030_HostCommitmentsAndBoundary»`):** `single_use_unit_warrant_unique` (refutes Round 1's claim that 2 inscriptions are necessary for a single-use warrant), `ind_ne_id_witness` / `not_ind_implies_ne_witness` (`ND`/`WND`/`IND`/`ID` separation), `untagged_joint_impossible` / `tagged_joint_exists` (`E8`), `refusal_ne_negation` (`AB32`), `oneshot_non_assoc_witness` / `oneshot_no_left_identity` (`AB41`).
- **Deduplicated antibodies:** `AC-AB01`–`AC-AB10` are crosswalked against `FAB-01`–`FAB-17` in [operads_and_antibodies.md](operads_and_antibodies.md).
- **Not established:** a bearer-free calculus, persistent re-identification without persistence terms, joint establishment without an admitted evaluator/packaging, or an earned operadic law over one-shot judgments.

- **Round 5a (`v004.md`) dependency audit:** with scoped sub-terms (`0a` demanded cut, `0b` stand-in license, `0c` reification; `1a` local matching, `1b` criterion-level matching; `2c` capacity, `2v` validation; `3` persistent bearer), the linear story representation → recognition → correspondence → persistence is **not forced**: `AC-0` stands without `AC-1`/`AC-2`/`AC-3`; `AC-1` requires only the thin `0a` cut, not `0b`/`0c`; `2c` requires neither warranted `AC-1` nor `AC-3`; `AC-3` requires `AC-1` plus a non-splitting commitment, not `AC-2`. The Round 4 question posed in §19.1 is answered within the standing finite model: independent renaming acts transitively on alignments, so an invariant binary verdict is constant over all alignments and validates no endpoint-specific bridge; a one-shot external rule can select a certificate but claims no range invariance.
- **Round 5b (`v005.md`) representation results (finite host experiment, prose-checked):** the same inscriptions `AB`/`AC` support opposite localized-alteration verdicts under literal glyph recognition vs. one-class recognition collapse, so no semantic claim follows from raw spelling with the recognition convention open. A position-wise equality pattern survives exactly the injective, position-preserving recodings. **Host-level classification theorem:** a Boolean consequence `F` realizable through every convention in a class `C` (same `F` on the same raw strings) exists iff `F` is constant on the classes of the chain-closure relation `~C` (two strings linked when some convention recognizes them alike); a nonconstant invariant consequence exists iff `~C` has ≥ 2 classes. Under a collapse-rich class only constants survive; under an all-injective class every `F` survives. Shared glyph identity is eliminable given an explicit crosswalk; comparison is not.
- **Round 6 (`v006.md`) co-arising results (finite host class, prose-checked, no tool run):** complementarity is bridge-relative — CM1's two locally inadequate 3-role/two-valued reports jointly recover `f=(0,1,0)` under Bridge A and not under Bridge B over identical local evidence; local inadequacy does not determine complementarity, and compatibility does not imply it. **All-bridge collapse:** joint recovery under *every* bijection holds iff the function already factors through the local report (scope note: the countermodel direction uses the second report's non-injectivity, as in CM1). Joint recoverability ≠ joint establishment (no admission rule is supplied by factorization). The scalar joint–common gap `G` is **refuted** as a complete invariant (CM3: equal `G=2`, join profiles `(3,1)` vs `(2,2)`). Reciprocal constraint propagation (CM4) consumes a shared variable; co-arising in the sense of generating the local distinction conditions themselves (target D) is **not yet meaningfully expressible** in the Round 6 apparatus. Naming verdict unchanged: `NAME FIXED BUT CALCULUS NOT EARNED`.
- **Still not established:** a bearer-free calculus; any of the Round 5/6 results as Lean theorems (all are prose finite checks, none compiled in `AlephCore/`); an earned operadic law (Round 6 explicitly derives none: pairing is packaging, not composition).

### 18. Established Results & Axiom Footprint (`v4.35.0` & Rust `rustc 1.99.0`)

`lake --dir fm/lean build AlephCore aleph-lean-check AlephIR` (`122` jobs, exit `0`) and `fm/lean` WDP modules elaborate cleanly under `leanprover/lean4:v4.35.0` with zero `sorryAx`, zero `admit`, and zero new custom axioms (`py -3 fm/lean/Aleph/check_import_boundary.py` exit `0`). Of the 69 new theorems in `Aleph.Core.0.2..0.10`, 54 depend on zero axioms, 12 on `[propext]`, 3 on `[propext, Quot.sound]`, and **0 on `Classical.choice`**. `HistoricalMinusOne.lean` extracts the viable non-duplicate axiom-free declarations from `Historical/MinusOneToToe.lean` lines 1–2233 (`HIST-M1-VIABLE`), while lines 2234–5544 are explicitly recorded `HISTORICAL_UNCOMPILABLE` in `paper_claim_ledger.md` and `paper_lean_reference_map.yaml`. In Rust (`cargo test --offline`), `src/aleph` passes `108/108`, `src/alephir` passes `58/58`, and `src/normal_forms` (`cochain_switching_hodge_tests`) passes `5/5`, bound via `paper_rust_reference_map.yaml`. Exact listings appear in `paper_claim_ledger.md` Parts XII–XIII.

### 19. Unresolved Obligations & Smallest Next Exact Questions

1. **Anhypostatic frontier (Rounds 5–6 landed; `AC-0`/`AC-1`/`AC-2` boundary):** the Round 5 question formerly stated here is answered in §17 (invariant verdicts under full independent renaming are constant). The smallest remaining exact question is Round 6's: *can a reciprocal constraint between two independently presented local descriptions be expressed without declaring a shared variable, a domain of possible bridges, or a global realization — and if so, can it yield a bridge-invariant joint consequence that does not already factor through either local report?* Round 6's verdict: not as an interpreted nontrivial constraint while excluding all three; the smallest missing admission is a rule giving the constraint joint semantic force, plus a specified class of allowed local relabelings if invariance is claimed. Open sub-question from Round 5a: under the reduced renaming group from one distinguished endpoint per side (two orbits on alignments), does validating one endpoint-specific bridge require only criterion-level `AC-1`, or also an `AC-3`-type non-splitting marker?
2. **Non-Boolean `MinusOne` → `Obstruction.O` bridge:** *Does general non-Boolean confrontation reduce to `Obstruction.O`, or is there a finite non-Boolean confrontation model that separates them?*
3. **ConstructiveSynthesis / SnSyntaxDescent declaration-level parity audit:** *Both `fm/lean/Aleph/Core/5.4.SnSyntaxDescent.lean` and `fm/lean/Aleph/Core/4.0.ConstructiveSynthesis.lean` are compiled canonically in `fm/lean` (`CA-07` open repaired); semantic comparison of their remaining unmapped declarations against `fm/lean/Aleph/` stays open.*
4. **Colored operad law check (`A29`/`A30`):** *Under a concrete `A29`-safe multi-sorted color typing for `FOP-01`/`FOP-06`/`FOP-09`, does substitution associativity hold or yield a new finite countermodel?*
5. **Downstream WDP Mathlib companions:** *Decide whether the 12 Mathlib `.lean` files retained in `atlas/ANA-004-WDP/` stay permanently in that downstream companion or migrate to a dedicated Mathlib-enabled package outside zero-Mathlib `fm/lean/Aleph/`.*

---

## Detailed Program Parts (Preserved Source Streams, Updated Links)

> Historical parts below retain their original build-receipt notes (including earlier `v4.33.0` snapshots). Live verification at `HEAD` uses `leanprover/lean4:v4.35.0` (see Consolidated Synthesis §18 above and `paper_claim_ledger.md` Part XII).

**Table of Contents (all parts):**
- [Consolidated Synthesis (2026-12-25)](#consolidated-synthesis-2026-12-25)
- [Independent memory for a future comparison](#independent-memory-for-a-future-comparison)
- [Part I: Core Boundary](#part-i-core-boundary) · [Part II: Aleph](#part-ii-aleph) · [Part III: Aleph IR](#part-iii-aleph-ir)
- [Part IV: Recovery, construction and stable use](#part-iv-recovery-construction-and-stable-use) · [Part V: Structural admission](#part-v-structural-admission-what-the-historical-systems-became)
- [Part VI: Pre-Genesis](#part-vi-pre-genesis-ana-000-pregen) · [Part VII: S(n)](#part-vii-sn-ana-001-sn) · [Part VIII: MSS-N](#part-viii-mss-n-ana-002-mssn) · [Part IX: Genesis Atlas](#part-ix-genesis-atlas-ana-003-gen)
- Plus Differential Audit, Closure Census, IR Ledger & Counterexamples, Part X (WDP correspondence), and Part XI (Research nuggets RN-001–RN-010) below.

AlephCore, Aleph, and Aleph IR concern three different layers of the same
research program: the minimal observation/obstruction kernel, its typed
mathematical developments, and faithful representation change. AlephCore does
not grant an external carrier; Aleph requires explicit demands and
witnesses; Aleph IR retains the extra structure that a consumer can
distinguish. The three parts below preserve the original evidence and
their different epistemic statuses.

The Symbol Game grammar/rewrite interface adds a concrete test for the
distinction between syntax and semantic equivalence: even if two reports
agree today, a permitted partial rewrite that succeeds on one and refuses
on the other separates their futures. Typed sections must reject outside
their image. These are interface laws, not a claim that all grammars or
rewrites are semantically complete. See
[`fm/lean/Aleph/Core/1.2.AlephIR.lean`](../../fm/lean/Aleph/Core/1.2.AlephIR.lean) and
`ANA-051-PFP-SYMGAME/lean/GrammarRewriting.lean` (external package reference).

- [Part I: Core Boundary](#part-i-core-boundary): no consequences without an entered witness.
- [Part II: Aleph](#part-ii-aleph): mathematical kernels, witnesses and development claims.
- [Part III: Aleph IR](#part-iii-aleph-ir): demand-sensitive normalization and evidence.
- [Independent memory for a future comparison](#independent-memory-for-a-future-comparison).
- [Part IV: Recovery, construction and stable use](#part-iv-recovery-construction-and-stable-use) covers the consolidated experiments.
- [Part V: Structural admission](#part-v-structural-admission-what-the-historical-systems-became): what the historical systems became.
- [Part VI: Pre-Genesis (`ANA-000-PREGEN`)](#part-vi-pre-genesis-ana-000-pregen): consolidated pre-genesis manuscript.
- [Part VII: S(n) (`ANA-001-SN`)](#part-vii-sn-ana-001-sn): consolidated $S(n)$ / $S^n$ manuscript.
- [Part VIII: MSS-N (`ANA-002-MSSN`)](#part-viii-mss-n-ana-002-mssn): consolidated `MSS-N` manuscript.
- [Part IX: Genesis Atlas (`ANA-003-GEN`)](#part-ix-genesis-atlas-ana-003-gen): consolidated Genesis Atlas manuscript.

## Independent memory for a future comparison

The reunion task distinguishes two meanings of a joint report. A
coordinator who sees both histories before encoding can compute their
comparison profile. Two encoders working independently must also preserve
the differences each unknown partner could reveal. This changes the
minimum alphabet size even with a single readout and no later control.
`Research ledger and proofs.` (historical path `../../../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/ir/review.md`, absent at `HEAD`)

### TS-01. Exact independent and joint memory

1. **Statement.** For a comparison $F(a,b,k)$, the minimum numbers of
   realized independent messages are the numbers of distinct rows
   $(F(a,b,k))_{b,k}$ and columns $(F(a,b,k))_{a,k}$. A coordinator
   who already has $(a,b)$ needs exactly as many messages as there are
   profiles $(F(a,b,k))_k$. A collision between messages must leave
   all demanded comparisons equal. Sending the profiles attains the bounds.
2. **Holds On (Terms).** The encoders are deterministic, the decoder
   knows the control $k$, and every partner history is possible independently.
   The comparison class allows arbitrary code alphabets and exact decoding
   on realized inputs. The price is realized message count.
3. **Discharges / Extends.** The joint comparison is a specialization
   of the existing ANA-666 contextual kernel, with the controls indexed as
   demands, and of Aleph's realized-fiber descent. The independent bound is
   the usual deterministic simultaneous-message row and column argument.
   [Yao, 1979.](https://doi.org/10.1145/800135.804414)
4. **Counterexamples / Excluded Scope.** countermodel: a known fixed
   partner can make several rows agree on the available inputs.
   obstructs: the unrestricted partner count cannot be applied after
   introducing that side information.
5. **Lean / Rust / Receipt Pointers.** LEAN_VERIFIED. The standalone
   proof checks preservation, attainment and equality of joint profiles.
   The Aleph target checks `joint_kernel_eq_one_context` and
   `joint_report_decodes_iff` against the shared source. The sufficient
   independent decoder uses a representative of a realized column.
   [Standalone theorem.](../../fm/lean/Aleph/TwoShipMemory.lean)
   [Native integration.](../../fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean)

### TS-03. The finite spinorial comparison

1. **Statement.** For histories $A,B\in Q_8$, the ideal reunion contrast
   is $C_{L,R}=\operatorname{Re}(A^{-1}L^{-1}RB)$ and the probability
   of one output is $(1+C_{L,R})/2$. There are eight necessary and
   sufficient messages per ship in every row below.

   | Left controls | Right controls | Joint messages |
   | --- | --- | ---: |
   | $\{1\}$ | $\{1\}$ | 3 |
   | $\langle i\rangle$ | $\{1\}$ | 5 |
   | $\langle i\rangle$ | $\langle j\rangle$ | 8 |
   | $Q_8$ | $Q_8$ | 8 |

2. **Holds On (Terms).** The spin input is maximally mixed and the two
   arms reunite coherently with equal independent scalar phases. The
   positive output has amplitude operator $(LA+RB)/2$. Taking the trace
   against the mixed input gives the displayed probability. The controls
   act on the left and their identities are permitted.
3. **Discharges / Extends.** At identity controls the matching partner
   gives contrast $1$ and every mismatch gives a different value.
   This forces eight rows and eight columns. Jointly, trace cyclicity
   makes the comparison depend on $d=BA^{-1}$. Putting $t=L^{-1}R$,
   each test singles out $d=t^{-1}$ and $d=-t^{-1}$ with signs $+1$
   and $-1$. All untested elements share the zero profile. This gives
   the four joint counts and explains their dependence on the effective
   controls. The ledger also derives the general translation-stabilizer
   formula and the unbounded signed-equality family. These are
   specializations of the standard communication and representation
   arguments. `Proof and prior art.` (historical path `../../../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/ir/review.md#two-ship-theorem`, absent at `HEAD`)
4. **Counterexamples / Excluded Scope.** countermodel: $(A,B)=(1,i)$
   and $(j,-k)$ agree in $A^{-1}B=i$ and have opposite contrasts at
   $(L,R)=(1,i)$. obstructs: $A^{-1}B$ alone need not encode all
   future noncommuting-control readouts.
5. **Lean / Rust / Receipt Pointers.** LEAN_VERIFIED and FINITE_CHECKED.
   Lean checks `Q8.relative_factor`, `Q8.joint_counts`, the
   noncommuting-control collision and the separate finite-alphabet lower
   bound `q8_minimum_messages`.
   The independent checker enumerates all 64 history pairs. The exact
   table is an abstract comparison witness. Coherence, phase control
   and a physical reunion are supplied terms.
   [Lean source.](../../fm/lean/Aleph/TwoShipMemory.lean)
   `Independent checker.` (historical path `../../../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/ir/check_two_ship_memory.py`, absent at `HEAD`)

### TS-04. Rotation forgetting and the missing sign

1. **Statement.** Passing from $Q_8$ to $V_4$ identifies the histories
   $1,-1$. With partner $1$ and identity controls, these give output
   probabilities $1,0$. Keeping the rotation and one binary distinction
   per ship suffices to reconstruct the history and is minimal under
   the exact all-partners terms.
2. **Holds On (Terms).** Isolated spin observations see a conjugation
   channel, so opposite signs agree. Reunion compares coherent lifts
   of those rotations with a specified phase reference. Under a chosen
   rotation section, product signs use addition modulo two with the
   section's cocycle correction.
3. **Discharges / Extends.** Aleph's existing obstruction API accepts
   the sign collision as a certificate. The same integration accepts
   both projections of the ANA-666 three-label clock/spin table as
   separate certificates. That abstract table checks mutual
   underdetermination and its two-label lower bound. The spinorial sign
   effect is established interferometry.
   [Rauch et al., 1975.](https://doi.org/10.1016/0375-9601(75)90798-7)
   [Oi, 2003.](https://doi.org/10.1103/PhysRevLett.91.067902)
4. **Counterexamples / Excluded Scope.** countermodel: a lift of a
   nonidentity rotation of order two has square $-1$. obstructs: the
   rotation projection has no homomorphic section, so the extra
   sign cannot compose as an independent multiplicative bit. When the
   relevant comparisons have zero contrast, sign changes are invisible
   to that task. An untracked phase or incoherent reunion can remove
   the observable sign distinction.
5. **Lean / Rust / Receipt Pointers.** LEAN_VERIFIED and FINITE_CHECKED.
   `sign_loss`, `sign_composition` and `no_homomorphic_section`
   check the finite model. The native `IndependentComparison` Lake
   target imports the two ANA-666 IR ledger sources and the standalone
   comparison in place. It reuses Aleph's certificate and descent
   definitions. The general unary ledger factorization is
   $\pi=h\circ q$ for a surjective $q$ with $\ker q\subseteq\Theta$.
   Its Lean theorem and the finite clock/spin table remain in their
   ANA-666 owner files.
   [IR core.](../../fm/lean/Aleph/IrLedgerCore.lean)
   [Clock and spin table.](../../fm/lean/Aleph/IrLedgerCounterexamples.lean)
   [Aleph integration.](../../fm/lean/Aleph/0.2.3.1.9.IndependentComparison.lean)
   `Replay and novelty assessment.` (historical path `../../../../atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/ir/review.md#verification`, absent at `HEAD`)

## Finite future kernels and normal-form results

For a fixed finite deterministic partial action table, protect the state label,
a report, refusal, and the exact rational costs of enabled actions. Starting
from the report, successive signatures retain the previous signature and the
observable outcome of each action. If the carrier has m states and the
initial report has c realized classes, the existing PFP finite refinement
algorithm stabilizes by m − c. Its decided relation is the coarsest stable
kernel refining the report. The `mergeable_iff` theorem states the precise
existence condition for a faithful report merging a given pair. Equality of
all future word readouts characterizes this relation when the initial report
determines the state label.

The joint-demand theorem `sameFuture_joint` says that, with the same table,
normalizing a paired demand gives the intersection of the separately
normalized kernels. Neither demand needs to determine the label for that law.
The independent ONE bridge [Future.lean](../../fm/lean/Aleph/Core/1.5.FaithfulNormalization.lean) proves the
corresponding all-word intersection law for the existing partial-action
interface. It protects success and refusal. Rational cost and finite
termination are additional terms of the PFP algorithm, whose owner is
`ANA-051-PFP-SYMGAME/lean/PFP016FutureFaithfulness.lean` (external package reference).
The ONE bridge does not import or independently reprove that algorithm.

The greatest stable kernel is not an intersection closure. Intersecting
over demands is the joint law above and shrinks the relation;
intersecting the kernels of all stable refinements lands at the finest
end of that family (the identity report is always one of them), not the
greatest. The construction is a single map, the label-augmented future
profile `futureReport T q` in [Future.lean](../../fm/lean/Aleph/Core/1.5.FaithfulNormalization.lean) §7/§12:
its kernel is the intersection over all words of the pulled-back readout
kernels, and `futureReport_greatest_five` checks the five properties —
equivalence, respect for the report-and-label kernel, stability,
enabledness and exact enabled costs, and containment of every stable
refinement's kernel. Greatest here means greatest inside the fixed
demand kernel at a fixed table; maximal separating equivalences
(DA-07) are a different poset with a different demand and can be
incomparable with no greatest element. Degenerate cases are checked in
the same section: empty alphabet and all-disabled transitions reduce
the kernel to current report-and-label equality, zero costs reduce
accumulated cost to the enabledness readout, and constant observation
with all transitions disabled is total. The collapse/persistence atom
(DA-08) and these endpoint readouts are separate layers; neither is
promoted to a Genesis claim. AuthorityEffect: None. Genesis: None.

The finite transition-quotient contract strengthens the existing proposed
TQNF. The GBQNF theorem characterizes repair routing for a supplied witness
and nonzero defect. The DHNF theorem proves uniqueness of the three components
when the decompositions and Hodge hypotheses are supplied. Neither theorem
establishes existence of a repair or decomposition: conditional uniqueness
and routing are not existence, and maximality is not greatestness —
incomparable maximal separating congruences exist with no greatest one
(DA-07), so a normal form's existence, its maximality, and its uniqueness
are three separate obligations. Their existing owner is
`ANA-051-PFP-SYMGAME/lean/normal_forms/NormalForms.lean` (external package reference).
The Symbol Game word adapter proves its round trip for the admitted flat
Γ38 fragment, and the Omega replay gate checks a supplied distinguishing
word. The action table, recognition, interpretation and authority remain
explicit inputs.

A three-state involution shows that resolving a current collision can break
stability of a previously retained operation. The finite procedure does not
imply termination for unrestricted engine evolution, least-cost repair, or a
universal IR. The experiment ledger and receipt are historical only:
[`experiments/alephir/Aleph.md` at PR #1499 head `5434b4cd`](https://github.com/dbccpage/omega_codex/blob/5434b4cd1576633b26e2153c81ae2a30368a07de/experiments/alephir/Aleph.md)
recorded the other normal-form decisions, counterexamples and verification.
That directory is absent from main `a66b2e00`; the receipt is not authority
for current source (see the differential audit section).


**Spine.** The parts below are one chain, each link with its own terms and
evidence: a *witnessed distinction* (equal report, unequal demand) forces a
*kernel* inclusion question; protecting continuations refines it to the
*stable future kernel*, whose finite *normalization* is decided by
*separating* words; what survives normalization still needs *admitted
reconstruction* (a decoder, repair, or lift that a stated policy accepts),
failing which the honest outcome is typed *refusal* or certified exhaustion
relative to a declared algebra. No link inherits the previous link's
evidence: a kernel is not a decoder, a decoder is not admitted, and
admission is not authority.

## Part I: Core Boundary

Historical source: `paper.md` (pinned main revision `012d37ac40d2b919d02284c0a49e8c69cad72083`).

Historical source metadata:

```yaml
title: "AlephCore"
author: "Jeremy H. Carroll"
version: "v0.0.0.9"
authority_effect: "None"
```

### Core Boundary

**Author:** Jeremy H. Carroll  
**Version:** v0.0.0.9  
**AuthorityEffect:** None.

Nothing further follows.

The sentence to be read is: there is simply AlephCore. On the terms below, that sentence does not yield a carrier, a numeral, a difference, a relation, a place, a time, or a speaker. The grammar that carries the sentence is not that yield. Aleph's mark is a later setting of a host type to `Unit`. The theorems about the token are theorems about that setting.

An earlier prompt, Lift. Forget., named further statements. They are copied in Carried external statements. The copy does not make them follow.

#### The saying

Read Aleph as a language through which reality might become expressible without presupposing its structure.

There are no containers. No space. No time. No distance. No dimension. No metric. No objects. No names. No numbers. No sets. No types. No categories. No observer. No witness. No participant. No inside. No outside. No here. No there. No before. No after. Not even now. No identity. No difference. No relation. No us. No you. No I.

Do not replace any of these with a mathematical abstraction that silently puts them back. Do not mistake the grammar of Aleph for the structure of reality. Do not mistake the machinery required to express mathematics for mathematics that has arisen. Do not read AlephCore as a number, a singleton, a totality, a substance, a state, an object, or a unity composed of parts.

Admit nothing merely because it makes a later construction possible. Expose every assumption that enters.

There is simply AlephCore. That is as much as the saying says.

These refusals are the terms of this reading. They obtain between the parties to the reading. The list may stay open.

#### What the answer is, and what the checks are

The answer is the sentence above: nothing further follows. That answer is a reading on the terms. It is not a theorem of the host.

The host work has a smaller job. It keeps a finite list of encodings that are often put in place of the saying, and it names which refused item each encoding uses. It also records one decision in a type with no constructor: no positive consequence is entered. Where a fieldless carrier is written anyway, the host derives what that extra writing does and does not fix.

A result in the host has force on the host's terms: Lean's `Init`, or the Rust crate, together with the twelve-element comparison class written in both. It does not have force as a description of the saying.

Four layers stay separate.

1. **Formal distinction.** Inside the host, listed encodings are separated by the refused items they use, and the fieldless carrier is separated from the empty type and from the numeral 1.
2. **Structural obstruction.** A positive consequence would be a constructor. None is entered. An irreflexive relation on the fieldless carrier has no related pair.
3. **Operational specification.** [`fm/lean/Aleph/Core.lean`](../../fm/lean/Aleph/Core.lean) and the historical Rust crate `code/one` (not in the current tree; see Checks) are the checks. They are not the saying.
4. **Performed witnessing.** The elaboration and the Rust tests in the last section were run. Their output is the receipt of those host statements.

#### Rereading the start of Aleph

The file [`fm/lean/Aleph/0.0.0.0.0.Mark.lean`](../../fm/lean/Aleph/0.0.0.0.0.Mark.lean) already separates the host from the token. Its header says the statements use universes, types, propositions, functions, equality, constructors, and elimination, and that the token does not state the host metatheory. The reading address `0.0.0.0.0` is, by that same header, not a parent, not a value of \(S(n)\), and not a dimension.

What the file then does is set `Aleph.Mark.Presentation` to `Unit` and name `token` as `()`. From that setting the host derives `token_unique`: any two elements are equal. It derives `no_two_cases`: there are not two elements declared apart. `Aleph.EmptyCarrier.Presentation` is `Empty`, and `presentation_not_empty_carrier` keeps the two types apart. Terms named in the header are `Unit` and `Empty`.

Under the present terms, that setting is not the saying. `Unit` is a type. `token` is a name. `token_unique` uses identity. Those three are on the refusal list. The empty carrier is a different encoding, and it is not the saying either. The address is not One.

The next file, [`fm/lean/Aleph/0.0.0.0.1.Relation.lean`](../../fm/lean/Aleph/0.0.0.0.1.Relation.lean), says that the relation, or the comparison and the criterion, are supplied. `markComparison` discards both arguments and returns the token. `markCriterion` is `True`. `trivialOnMark_holds` is `True.intro`. The relation holds because `True` was written, not because the token produced a relation.

`subsingleton_irrefl_no_pair` says an irreflexive relation on a subsingleton has no related pair. `mark_no_witnessed` is that fact at the mark. A related pair is data, and the mark does not provide it.

Further down, `directed` is a relation on `Bool`: `false` relates to `true`. `directed_holds` is a related pair on a carrier with two cases. That carrier is not the mark. Nothing in the mark file forces `Bool`.

This package does not import Aleph. [`fm/lean/Aleph/Core.lean`](../../fm/lean/Aleph/Core.lean) repeats the mark pattern under the local name `HostMark` and cites the source. It does not elaborate `token_unique` inside Aleph, and it does not adopt `trivialOnMark` as a consequence.

#### The comparison class

The class \(\mathcal R\) has twelve readings, the constructors of `Reading` in the Lean file and of `Reading` in the Rust crate. The two copies were written as the same table. Neither test reads the other language's source. A later edit can pull them apart; the checks would still pass on each side.

For \(r \in \mathcal R\), \(\mathrm{exposed}(r)\) is the list of refused items that reading uses.

| Reading | What it puts back into use |
| --- | --- |
| fieldless carrier | type, name, object, identity |
| empty carrier | type, name, container |
| numeral 1 | number, name |
| singleton | set, singleton, object, identity |
| terminal object | category, object, identity |
| totality | totality, object |
| substance | substance, object |
| state | state, object |
| unity of parts | unity of parts, object, relation |
| Aleph mark | type, name, object, identity |
| trivial relation on the mark | relation, type, name |
| directed pair on `Bool` | difference, relation, type, name |

Task: name the refused items a listed encoding uses. Comparison class: these twelve readings. Cost measure: the length of the list. On that task, in that class, under that measure,

\[
\min_{r \in \mathcal R} \lvert \mathrm{exposed}(r) \rvert = 2.
\]

The value 2 is attained by the numeral and by totality. This is not a minimum over every way the saying might be replaced. A reading that is not in the table is not covered. In particular, space, time, distance, dimension, metric, observer, witness, participant, inside, outside, here, there, before, after, now, us, you, and I appear in the refusal vocabulary and in none of the twelve lists, because no listed reading is one of those. The terms already set them aside. The file does not re-derive that decision, and it does not examine a spatial encoding.

The fieldless carrier and the Aleph mark expose the same four items. The mark uses those four.

#### If a fieldless carrier is written anyway

Writing it is extra. The motive that it lets a later module begin is the motive the terms refuse. The host can still say what the extra writing fixes.

Let \(F\) be the structure with no fields. The host derives

\[
\forall a\, b : F,\; a = b
\]

and

\[
\neg \exists a\, b : F,\; a \neq b.
\]

Every map \(f : F \to \mathbb{N}\) is constant:

\[
\forall a\, b : F,\; f(a) = f(b).
\]

Constancy does not select a numeral. The two constant maps differ:

\[
(\lambda \_.\, 0) \neq (\lambda \_.\, 1)
\]

as elements of \(F \to \mathbb{N}\). The same split holds for reports: the constant true map and the constant false map differ as elements of \(F \to \mathsf{Bool}\).

If \(R\) is irreflexive, \(\forall x,\; \neg R(x,x)\), then

\[
\neg \exists a\, b,\; R(a,b).
\]

So no related pair appears. This is the shape of `subsingleton_irrefl_no_pair`, derived here from `fieldless_unique`. The relation \(R\) is a variable of the host statement. The saying does not supply it.

The empty type is a different encoding:

\[
F \neq \mathsf{Empty}.
\]

In this host, \(F\) transports along `Unit`. There are maps \(\varepsilon : F \to \mathsf{Unit}\) and \(\eta : \mathsf{Unit} \to F\) whose round trips are host equality. The attempt to write "no fields" is carried by the same subsingleton pattern as the mark. That transport is machinery. It does not mean the saying is `Unit`, and this manuscript does not call the round trip an adjunction.

Staying and continuing are likewise unfixed:

\[
(\lambda \_.\, \mathrm{stay}) \neq (\lambda \_.\, \mathrm{continue}).
\]

`continue` is the label for setting the presentation to `Unit`. The fieldless carrier does not select it.

A separate Boolean record, `Entered`, stores whether the host, the fieldless carrier, the numeral, and the continuation were turned on. The record can be edited by hand. It is not the argument. `numerals_not_fixed` and `continuation_not_fixed` are the argument, and they do not read the record.

#### Why nothing follows from the saying

A positive statement in this host needs a constructor or a defined map. The type `Consequence` is given no constructor. The host derives that an element of `Consequence` would yield `False`, by the elimination rule for a type with no constructors. The file contains no such element.

That derivation records the decision to enter no consequence. It does not discover the decision. The decision is the reading. The type is the host copy of the decision. The type is not an empty container that has arisen, and it is not One. Using the elimination rule is machinery of expression.

The grammar of the saying is the two items "there is" and "the word One". That list is nonempty, and it is not a reading in \(\mathcal R\). The numeral reading exposes `number` and `name`. The word in the sentence is not that reading.

What follows from the saying, on these terms, is not a further sentence. What follows from an extra fieldless carrier, inside the host, is uniqueness of its inhabitant, and that uniqueness does not select the numeral 1, a report, an irreflexive pair, or the mark.

### CORE-SAY-01: No consequence is entered

**Statement.** `Consequence` has no constructor. From an element, the host derives `False`.

**Holds On (Terms).** The refusals in the saying. The host's elimination rule for an inductive type with no constructors. The decision not to add a constructor.

**Discharges / Extends.** Discharges nothing. Extends nothing. Does not discharge `OWE-05`, and does not generate `Aleph.Mark`.

**Counterexamples / Excluded Scope.** countermodel: `Consequence` has no constructor, so there is no element to offer as a positive consequence. obstructs: the inference that the saying yields a positive mathematical structure in this host. The theorem records a decision. It does not generate one. The type is not the saying.

**Lean / Rust / Receipt Pointers.** `OneReading.nothing_follows` in [`fm/lean/Aleph/Core.lean`](../../fm/lean/Aleph/Core.lean). `#print axioms` reports no axioms. Rust: `nothing_follows` on `Consequence`, covered by `consequence_has_no_constructor_to_call` and the integration test.

### CORE-ENC-02: Each listed encoding puts a refused item back

**Statement.** For every reading in the twelve-element class, the exposed list has length at least 2. The numeral and totality attain 2. The fieldless carrier and the Aleph mark expose the same four items. The trivial relation exposes relation, type, and name. The directed pair on `Bool` exposes difference, relation, type, and name.

**Holds On (Terms).** The comparison class, the task, and the length measure in the section above. The lists as written.

**Discharges / Extends.** Discharges nothing. Extends nothing.

**Counterexamples / Excluded Scope.** countermodel: a reading outside the twelve, such as a spatial encoding, is not in the class, so the length bound does not speak about it. obstructs: the inference that the bound holds for every possible replacement of the saying, and the inference that an unlisted encoding is free of the refusals. The lists were written; `rfl` and `decide` check those lists. They do not find a further reading.

**Lean / Rust / Receipt Pointers.** `exposure_at_least`, `exposure_attained`, `numeral_exposes_number_and_name`, `fieldless_exposes_type_name_object_identity`, `aleph_mark_exposes_the_same_four`, `trivial_relation_exposes_relation`, `directed_on_bool_exposes_difference`. The first two are in the axiom census and depend on no axioms. The list equalities are `rfl`. Rust: `exposed`, `READINGS`, `MIN_EXPOSURE`, both test modules.

### CORE-FLD-03: Uniqueness belongs to the extra carrier

**Statement.** Any two inhabitants of the fieldless structure are equal, and there are not two inhabitants declared apart. The structure transports along `Unit` by maps whose round trips are host equality. `Unit` is a subsingleton by the same case split.

**Holds On (Terms).** The fieldless structure, admitted as an extra encoding. Host equality, constructors, and elimination.

**Discharges / Extends.** Discharges nothing. Does not extend the saying.

**Counterexamples / Excluded Scope.** countermodel: the uniqueness statement uses host equality, and the round trip shows the fieldless structure is the host's subsingleton pattern, the same pattern as `Unit`. obstructs: the inference that uniqueness of an inhabitant is a fact about the saying. On the terms, identity is refused, so this statement stands only inside the encoding.

**Lean / Rust / Receipt Pointers.** `fieldless_unique`, `fieldless_no_two_cases`, `fieldless_roundtrip`, `unit_roundtrip`, `fieldless_and_unit_are_subsingletons`. No axioms in the census. Rust: `Fieldless` and `fieldless_unique`.

### CORE-NUM-04: The numeral 1 is not fixed

**Statement.** Every map from the fieldless carrier to `Nat` is constant. The constant map to 0 and the constant map to 1 are distinct.

**Holds On (Terms).** The fieldless carrier inside the host. `Nat`, as host data, not as something the saying yielded.

**Discharges / Extends.** Discharges nothing.

**Counterexamples / Excluded Scope.** countermodel: \((\lambda \_.\, 0) \neq (\lambda \_.\, 1)\) as maps out of the fieldless carrier. obstructs: the inference from the saying, or from the fieldless carrier, to the numeral 1.

**Lean / Rust / Receipt Pointers.** `fieldless_map_nat_constant`, `numerals_not_fixed`. No axioms. Rust: `const_zero`, `const_one`.

#### CORE-IRR-05: No report is selected, and no irreflexive pair appears

**Statement.** The constant true report and the constant false report differ as maps on the fieldless carrier. An irreflexive relation on that carrier has no related pair.

**Holds On (Terms).** The fieldless carrier. A relation variable supplied to the statement. Host `Bool`.

**Discharges / Extends.** Discharges nothing. Does not discharge `mark_no_witnessed`. The shape matches `subsingleton_irrefl_no_pair`; the Aleph theorem was not elaborated here.

**Counterexamples / Excluded Scope.** countermodel: the two constant reports differ, and a pair related by an irreflexive relation would require two cases the carrier does not have. obstructs: the inference that the fieldless carrier selects a report or a related pair. `trivialOnMark_holds` is a different statement: a supplied criterion `True` makes a relation hold. That criterion is not derived here.

**Lean / Rust / Receipt Pointers.** `reports_not_fixed`, `fieldless_no_irrefl_witness`. No axioms. Rust: `report_true`, `report_false`, `irrefl_witness`.

### CORE-EMP-06: The empty carrier is not this encoding

**Statement.** `Fieldless ≠ Empty`. The local mark presentation and the local empty presentation are unequal.

**Holds On (Terms).** Both types, as host encodings.

**Discharges / Extends.** Discharges nothing. Does not replace `presentation_not_empty_carrier`.

**Counterexamples / Excluded Scope.** countermodel: casting the fieldless inhabitant along an assumed equality with `Empty` has no constructor to land on. obstructs: the inference that the fieldless encoding and the empty carrier are the same reading, and the inference that the saying is the empty type.

**Lean / Rust / Receipt Pointers.** `fieldless_not_empty`, `HostMark.presentation_not_empty`. No axioms. The Rust crate does not represent `Empty` by a second value of `Fieldless`. `Consequence` is the empty enum used for CORE-SAY-01, and it is not `Fieldless`.

### CORE-NXT-07: Continuation to the mark is not fixed

**Statement.** The constant map to `stay` and the constant map to `continueToMark` differ. The Boolean ledger, even with the fieldless carrier turned on, still has the numeral and the continuation turned off.

**Holds On (Terms).** The fieldless carrier. Two host labels for a choice. The ledger is a record of switches, not a derivation.

**Discharges / Extends.** Discharges nothing. Does not force the next Aleph module.

**Counterexamples / Excluded Scope.** countermodel: the two maps out of the fieldless carrier differ. obstructs: the inference from the fieldless carrier to `Presentation := Unit` as a required next step. The ledger can be edited by hand; the map theorem does not read it.

**Lean / Rust / Receipt Pointers.** `continuation_not_fixed`, `host_check_selects_neither`, `fieldless_ledger_still_selects_neither`. No axioms. Rust: `stay`, `continue_to_mark`, `host_check`, `with_fieldless`.

#### CORE-MRK-08: The Aleph mark is the same pattern, entered separately

**Statement.** Locally, a presentation set to `Unit` has a unique token and does not supply two cases, and it is not `Empty`. This repeats the pattern of `Aleph.Mark.token_unique`, `Aleph.Mark.no_two_cases`, and `Aleph.Mark.presentation_not_empty_carrier`.

**Holds On (Terms).** The local abbreviation `HostMark.Presentation := Unit`. The source file's own header: the statements use the host, and the token does not state the host metatheory.

**Discharges / Extends.** Discharges nothing in Aleph. Extends nothing. This package does not import Aleph, so the local theorems are not an elaboration of the source module.

**Counterexamples / Excluded Scope.** countermodel: `HostMark.Presentation` is introduced by an abbreviation in this file. `Consequence` does not produce that abbreviation. obstructs: the inference that `token_unique` is a consequence of the saying.

**Lean / Rust / Receipt Pointers.** `HostMark.token_unique`, `HostMark.no_two_cases`, `HostMark.presentation_not_empty`, lines matching the case split in [`fm/lean/Aleph/0.0.0.0.0.Mark.lean`](../../fm/lean/Aleph/0.0.0.0.0.Mark.lean) at `token_unique` and `no_two_cases`. No axioms. Source citations for the relation file are prose citations of `trivialOnMark_holds`, `subsingleton_irrefl_no_pair`, `mark_no_witnessed`, and `directed_holds`. Those four were not re-elaborated here.

### CORE-GRM-09: The word in the saying is not the numeral

**Statement.** The grammar list is "there is" and "the word One". The numeral reading exposes `number` and `name`. The grammar list is not a constructor of `Reading`.

**Holds On (Terms).** The English sentence, recorded as grammar. The numeral reading, recorded as an encoding.

**Discharges / Extends.** Discharges nothing.

**Counterexamples / Excluded Scope.** countermodel: `sayingGrammar` has two grammar items, and `exposed numeralOne` is `[number, name]`. obstructs: the inference that the word One in the saying is the numeral 1. Grammar is not promoted to a speaker, a place, or a participant.

**Lean / Rust / Receipt Pointers.** `saying_uses_grammar`, `saying_grammar_is_nonempty`. Rust: `saying_grammar`.

#### Carried external statements

The two Lift. Forget. notes are not premises of the saying. Their theorem-shaped names, the steps the notes call lemma-shaped, the prose headings, and the two citations are indexed in [paper_claim_ledger.md](paper_claim_ledger.md). That index stays `UNCOMPILED_EXTERNAL`. None of those names is elaborated in [`fm/lean/Aleph/Core.lean`](../../fm/lean/Aleph/Core.lean) or in the historical Rust crate `code/one` (not in the current tree). None follows from the saying. `AuthorityEffect` stays None.

The shapes are not Aleph theorems. Sentence S is not `Stable`. Sentence D carries the collision obstruction, a section-sufficiency direction, and an effective-epimorphism biconditional on the kernel pair. Ledger row `CORE-C03` keeps those formulations apart: they disagree on the codomain, and the Lean collision obstruction and section sufficiency are not that biconditional. None of those formulations is identified with `induced_iff_factors`. Sentence G is not `Recoverable` if and only if `FiberConstant`. Sentence Q is not `adequate_iff_quotient`. Sentence N states several separations. They are not one Aleph theorem. Where a note and an Aleph file use similar words, the correspondence is unresolved until both sides are elaborated. This paper does not supply that elaboration.

### CORE-EXT-00: The copied statements are not consequences of the saying

**Statement.** The ledger index is the list copied from the notes. None of it follows from the saying. None of it was elaborated in this package.

**Holds On (Terms).** The refusals in the saying. The host boundary CORE-SAY-01 through CORE-GRM-09 is a different claim.

**Discharges / Extends.** Discharges nothing. Does not discharge CORE-SAY-01.

**Counterexamples / Excluded Scope.** countermodel: a name in the index can hold under its own hypotheses and still not follow from the saying. obstructs: treating the index as a theorem of the saying or as a theorem of Aleph.

**Lean / Rust / Receipt Pointers.** [paper_claim_ledger.md](paper_claim_ledger.md). No Lean theorem. No Rust test.

### CORE-EXT-RES: The model reply leaves no remainder

**Statement.** The reply in `docs/fugu_one_residue_reply.md` (historical; not in the current tree, evidence downgraded to the call record below) states that each of S, D, I, A, G, Q, and N leaves `EMPTY`, that none of those remainders follows from the saying, and that the common remainder is `EMPTY`.

**Holds On (Terms).** The prompt file and that reply. Not the saying by itself, and not a host derivation.

**Discharges / Extends.** Discharges nothing. Does not adopt the reply as a denotation of the saying.

**Counterexamples / Excluded Scope.** countermodel: the reply is one model's text. A second reading of the same prompt can mark a different list. obstructs: the inference that `EMPTY` is a host theorem.

**Lean / Rust / Receipt Pointers.** The reply file. Call record: finish=stop, 656 characters, fugu-ultra-v2.0.

### CORE-EXT-RING: The prompt's question and the review's dispute

**Statement.** The prompt's obstruction list, the review's three formulations, and the open problems remain `UNCOMPILED_EXTERNAL` on the ledger. The full One Rule for the Universe research transcript (historical `docs/one_ring_to_rule_them_all.md`, blob `2771226359b478b04dde948fd21dc12a8d2578f6` per the change log; not in the current tree) was retained as external evidence: the original prompt, responses from DeepSeek V4, DeepSeek V4.1 Flash, Muse Ember 1.1, Gemini 4 Neon High and Sakana Fugu Ultra V2, and the DeepSeek V4 review. They are not the saying.

The transcript investigates stable observational refinement, descent, universal admissible repair, congruence closure, and refusal relative to supplied commitments. Its selection principle does not establish that the commitments themselves arise from One. The physical distinction between representation, derivation, prediction, and empirical law remains; the proposed IR experiments are not performed receipts. The review compares three formulations, not all five responses. In particular, the Gemini response is present and contains mathematical claims and Lean sketches. The transcript is preserved verbatim, including disputed statements; its presence does not certify them.

**Holds On (Terms).** The ledger rows. Not a host derivation.

**Discharges / Extends.** Discharges nothing.

**Counterexamples / Excluded Scope.** obstructs: using the review's verdict as a host theorem. The review's claim that the Gemini section is empty is false of the copied source and is not used.

**Lean / Rust / Receipt Pointers.** Original research transcript (historical, as above; not in the current tree), ledger rows `CORE-EXT-RING` and `CORE-C01` through `CORE-C05`. No new Lean or Rust receipt.

### CORE-EXT-LATER: What a later demand can distinguish

**Statement.** Let \(c:X\to C\) be a code for a supplied finite presentation, and require a decoder only on realized codes. Every binary demand \(d:X\to\{0,1\}\) factors through \(c\) if and only if \(c\) is injective. If \(c(x)=c(y)\) for distinct \(x\) and \(y\), the indicator of \(\{x\}\) separates them, so that demand does not factor. If \(c\) is injective, each realized code names its source, and the scan in [`fm/lean/Aleph/Core/1.0.Core.lean`](../../fm/lean/Aleph/Core/1.0.Core.lean) (`AlephCore.Kernel.every_binary_demand_factors_iff_injective`) returns the demand at that source. Every genuine merge therefore has an explicit separating demand. Whether that demand is admitted is a further commitment. The saying supplies neither \(X\) nor a family of demands. This is a boundary inside a supplied host. It is not a denotation of the saying.

**Holds On (Terms).** A supplied finite source `Fin n`, a supplied code into a type with decidable equality, and an arbitrary function from that source to `Bool`. Decoding is equality of the decoder with the demand on realized codes. Unrealized codes are not constrained.

**Discharges / Extends.** Discharges nothing of the saying. It does not discharge CORE-SAY-01. It answers, inside the supplied host, which later demands still see a merge. The last-compression note (historical ANA-668 debate record; that directory is not in the current tree) records the coarsest code for one fixed list of demands. The quantifier here is over demands that are allowed to arrive later.

**Counterexamples / Excluded Scope.** countermodel: equality of two visible bits has boundary counts \((1,0,0,1)\) in the order \(00,01,10,11\). One free hidden bit doubles the realized states and the counts become \((2,0,0,2)\). Every visible feasibility bit survives, because a count is positive in the same four positions. An exact counting demand sees \(1\) become \(2\) and detects the erasure. Scaling the count vector by two changes those numerical values and does not change its equivalence kernel on the four visible inputs, since multiplication by two is injective on the nonnegative integers. [`_ow/AlephCore/gemini_03.md`](https://github.com/dbccpage/omega_codex/blob/ac170518b585fd29e5b1bf38f7f1ce369fdd08aa/_ow/AlephCore/gemini_03.md) marks this pair `Obs_N = NO` because the tuples differ. The kernel does not differ. obstructs: reading the indicator separation as a consequence of the saying, and reading a change of numerical values as a change of kernel.

**Lean / Rust / Receipt Pointers.** Current owner:
[`fm/lean/Aleph/Core/1.0.Core.lean`](../../fm/lean/Aleph/Core/1.0.Core.lean),
`AlephCore.Kernel.every_binary_demand_factors_iff_injective` (the former standalone
`lean4/LaterDemand.lean` (historical path, absorbed into `fm/lean/Aleph/Core/1.0.Core.lean`) was absorbed; `AlephIR.later_demand_absorbed` is the
bridge). The historical standalone elaboration on `leanprover/lean4:v4.33.0`
reported axioms `propext` and `Quot.sound`, no `sorry`, no
`Classical.choice`; that receipt is not re-run here. The count pair and the
scaled kernel are checked by the embedded test
`test_hidden_bit_changes_counts_and_preserves_the_kernel` in
[docs/observation_construction.py](../../src/aleph/src/observation_construction.rs).

#### Assumptions that enter

1. A host is used to write the boundary. Lean `Init` at the toolchain in [`fm/lean/lean-toolchain`](../../fm/lean/lean-toolchain), and a Rust crate with no dependencies. The host is not what follows from the saying.
2. The comparison class is the twelve readings written in the two files. It is not every way a person might speak.
3. Equality, types, names, and elimination are used by `fieldless_unique` and by `nothing_follows`. That use is why the fieldless encoding's list contains type, name, object, and identity. `Consequence` is host machinery. It is the copy of the decision to enter no consequence.
4. The English sentence has grammar. The grammar is listed and is not given a carrier.
5. Citing `Aleph.Mark` and `Aleph.Relation` reports what those files set and supply. The citation does not make `Unit` or `True` follow from the saying.
6. The Boolean ledger can be flipped without touching the map theorems. The map theorems are the part that speaks about selection.
7. The length 2 counts labels in these lists. Another labeling of the same encodings could change the number. The lists themselves are the claim, and they are fixed by `rfl` in Lean and by equality asserts in Rust.
8. The two language copies are not checked against each other.
9. No distance, duration, measure, or speaker is defined. Their absence is an inspection of the file, not a further theorem.
10. The statements indexed in the claim ledger were copied from the two Lift. Forget. notes and are not premises of the reading. They use carriers, monoids, quotients, and categories. Those are outside the present terms. The index remains. It is not a premise.
11. CORE-EXT-RES records a model reply. The reply is not a premise of the reading and not a check of the sketches.
12. CORE-EXT-RING records the prompt's obstruction list, the review's three formulations, and the open problems. The file's label is not the saying. The review's claim that the Gemini section is empty is false of the file and is not used.
13. CORE-EXT-LATER quantifies over later binary demands on a supplied finite code. The code, the source, and the demands are extra inputs. They do not follow from the saying. The separating indicator is a host demand. Admitting it is a further commitment.

#### What this does not say

The manuscript does not identify the saying with a thing, with `Unit`, or with the empty type. It does not produce a place, a time, a numeral, a set, a type, or a speaker from the saying. It does not continue into \(S(n)\) or an observer. The carried external statements are not a denotation of the saying. CORE-EXT-LATER is a theorem about a supplied finite code. It is not a theorem of the saying. The label Lift. Forget. Refuse. is not the saying. The review's verdict that a rule selects relative to a doctrine is not a host theorem. `AuthorityEffect` stays None.

The saying stands. The host stops where a constructor would have to be entered in order to go on.

#### Checks

Toolchain file: `leanprover/lean4:v4.33.0`. Historical command, from `lean4/` (retired 2026-12-27; canonical target: `fm/lean/Aleph/Core.lean`):

```text
lake env lean -DwarningAsError=true AlephCore.lean
```

Exit 0. For each theorem in the `#print axioms` census — `nothing_follows`, `exposure_at_least`, `exposure_attained`, `fieldless_unique`, `fieldless_no_two_cases`, `fieldless_not_empty`, `fieldless_roundtrip`, `unit_roundtrip`, `numerals_not_fixed`, `reports_not_fixed`, `fieldless_no_irrefl_witness`, `continuation_not_fixed`, `host_check_selects_neither`, `fieldless_ledger_still_selects_neither`, `HostMark.token_unique`, `HostMark.no_two_cases`, `HostMark.presentation_not_empty` — the elaborator reported that the theorem does not depend on any axioms. No `sorry`. The list equalities are `rfl` in the same file. The names in Carried external statements are not in that census. `CORE-EXT-LATER` is not in it either.

Historical receipt (standalone file since absorbed into
`lean4/AlephCore/1.0.Core.lean` (historical path, retired 2026-12-27; canonical target: `fm/lean/Aleph/Core/1.0.Core.lean`)): `lean -DwarningAsError=true LaterDemand.lean` exited 0
on the same toolchain, with `every_binary_demand_factors_iff_injective` and
`scanFrom_found` depending on `propext` and `Quot.sound` only. Not re-run
against the current combined tree.

No Lean or Cargo process was running before these checks. The package has no Lake dependencies (`lake-manifest.json` lists none). Aleph was not built.

Historical Rust receipt (crate not in the current tree; downgraded, not
current evidence): `cargo test --offline` on the former
`ANA-666-AlephCore/code/AlephCore/Cargo.toml` exited 0; crate `one_reading` 0.1.0, no
dependencies, seven library tests and one integration test passed.

The Rust tests check the table, the grammar list, equality of fieldless values, the split between the constant numerals 0 and 1, the split between the two reports, rejection of an irreflexive pair, the split between staying and continuing, the ledger switches, and the existence of a function on `Consequence` that cannot be called.

## Part II: Aleph

Historical source: `paper_aleph.md` (pinned main revision `012d37ac40d2b919d02284c0a49e8c69cad72083`).

Historical source metadata:

```yaml
title: "ANA-668-ALEPH"
author: "Jeremy H. Carroll"
version: "v0.0.0.6"
authority_effect: "None"
```

### ANA-668-ALEPH

**AuthorityEffect:** None.  
**Status:** Draft (`v0.0.0.6`). The opened theorems of `v0.0.0.2` stay. `ALEPH-C14` is the criterion for when recovering an answer and constructing the test are the same claim. It is not a new declaration in `fm/lean/Aleph`. This pass states which descent relations are the same definition, which are a specialization, and which stay apart. `lake build` of the Aleph library was not run. `adequate_iff_fiberConstant` is declared beside `Adequate` in `0.2.3.1.1.TransformationDescent.lean`. `twisted_period_is_one` is declared beside `nonzero_period_not_exact` in `0.4.0.0.0.CyclePeriod.lean`. Acceptance item 14.3 is not complete. Section 5 records the families that were opened and the modules that were not.

**Survey parent:** `a8a887c41cb19c5aa84b4ee763b4c85d0dbfa831`. The earlier survey revision remains `42607a7a8c6c53acd568642aa23d3c509e53c6df`.

**Claim ledger:** [paper_claim_ledger.md](paper_claim_ledger.md).  
**Change log:** [paper_change_log.md](paper_change_log.md).  
**Development record:** `docs/` (historical contents largely retired; current tree keeps `observation_construction.py`, `merged_final.md`, and the oracle file whose custody is flagged in the audit).  
**Library:** [`fm/lean/Aleph`](../../fm/lean/Aleph/README.md).  
**Alignment register for ANA-000 through ANA-003:** [CANONICAL_ALEPH_ALIGNMENT.md](../documentation/anomalon_cosmos/CANONICAL_ALEPH_ALIGNMENT.md).

Aleph, in this paper, is the Lean layer. The reusable mathematics for the cosmos papers lives in `fm/lean/Aleph`, and the aggregate import is `fm/lean/Aleph.lean`. This manuscript explains that layer. It does not own a second cosmos. Reading order is not a proof dependency. The earlier papers remain the accounts of their own bands: [cosmos index](../documentation/anomalon_cosmos/README.md).

Under that Lean layer sit normal forms and intermediate representations. Both have a first seat on disk, and both are unfinished. `fm/lean/Aleph.lean` does not import `fm/lean/NormalForms`. `fm/lean/NormalForms/NormalFormsCore.lean` imports `Aleph.«0.0.0.0.4.Refinement»` and states list-extremum facts with `Aleph.Obstruction.O`. The IR seat was ANA-667-ALEPH-IR (consolidated into Part III of this paper; no such directory in the current tree), the Python package `omega_engine/alephir`, and the Rust package `src/alephir`. Further normal-form layers and further IR layers are still part of the stack under Lean. A theorem proved in one of those seats is a theorem of that seat.

#### 1. How this draft was checked

The address tree and the module DAG were regenerated by `fm/lean/Aleph/Education/build_aleph_dag.py`. The parent stored DAG, at `a8a887c41cb19c5aa84b4ee763b4c85d0dbfa831`, has 783 files and 15300 theorems. The regenerated summary has 812 files and 16615 theorems. The file difference against that parent node list was computed from the two `file_nodes` arrays:

- 29 paths are only in the parent list. They are the deleted Discovery forwarders, and that list gives them 0 theorems.
- 58 paths are only in the current list. Each file is present at the parent commit and was absent from the stored parent DAG. Those nodes contribute 1294 theorems. None of the 58 paths is new since the parent commit.
- `783 − 29 + 58 = 812`.
- Eight shared paths change theorem count, by 21 in total. Six of those files are byte-identical to the parent and account for 19: `FutureFaithfulCompression` +1, `Diagnostics` +12, `InstitutionRecovery` +3, `CoveringDescent` +1, `PricedRefinement` +1, and `LGGR` +1. The other two are edits in this pass: `TransformationDescent` +1 (`adequate_iff_fiberConstant`) and `CyclePeriod` +1 (`twisted_period_is_one`).
- `1294 + 21 = 1315 = 16615 − 15300`.

- `_aleph_tree.json` schema `aleph_address_tree_v1`. Counts written by the generator: 796 address files, 781 address nodes, 15 shared addresses, 2 named root modules. The document has no `discovery_redirects` field.
- A directory walk of flat `fm/lean/Aleph/*.lean` found 798 files: 796 addressed and 2 named. That matches the tree. The generator's module set, including the aggregate `fm/lean/Aleph.lean` and excluding `AlephExternal`, is 812 modules.
- The regenerated DAG summary: 812 files, 16615 theorems, 8812 defs, 1572 formal internal import edges, 243 external import edges, 1084 section edges, 796 sections, both import graphs acyclic, 0 `sorry`, 0 custom axioms, 2 Mathlib files, 15 unresolved header imports, 687 files in the aggregate closure.
- The 15 unresolved headers are Mathlib imports in `0.6.3.0.3.ActivationReal` and `1.2.0.0.62.LpWeakDuality_legacy`, `GenesisCompUniv` in `0.8.4.0.2.FixedInterpreter`, and `Imported.LegacyTopLevel.*` in the `1.2.0.0.60`–`71` packet modules whose targets are not on a Lake `srcDir`. The generator writes that inventory and then exits 1. `--self-test` accepts a clean summary and rejects a summary with one unresolved import, one `sorry`, one Mathlib file, or one custom axiom. Those imports were not removed. `ActivationReal` and `LpWeakDuality_legacy` were not compiled here, so their Mathlib imports were not shown to be dead.

The republication gate was not run. `lake build` of the library was not run.

#### 2. Terms

A result has force on terms: what must hold between the parties for it to count. The cosmos index uses `Terms`, `holds_on`, `supplies_terms`, and a `Receipt` for what was checked. The library does not have one structure that covers every module. Opened examples include `Aleph.SeparatingLessons.Terms` in `0.3.0.0.0.SeparatingLessons.lean`, whose field `separates` is the term the lesson holds on, and further `Terms` structures in `0.3.1.0.0.MemoryRecall`, `0.3.2.0.0.MemoryConflict`, `0.3.2.3.0.JointReports`, and `0.2.5.0.0.BypassContact`. Each one has its own parameters.

In the moved notes, admission remains the Woland availability event. It is not a synonym for these terms. The criterion order `le` in the uncompiled criterion transcript is a third thing.

`Aleph.Teaching` in `0.0.0.0.6.TeachingInterface.lean` is one comparison and one sameness. The library README records that it does not replace `Aleph.Obstruction.O` or `RelWitness`.

#### 3. The address map

Active modules are flat. A dotted stem is one import component, as in `import Aleph.«0.0.0.0.4.Refinement»`. The filename prefix is the reading address. The second component selects a display rung. The tree records this map.

| Second component | Display rung |
| --- | --- |
| 0 | R0 |
| 1 | R1 |
| 2 | R4 |
| 3 | R2 |
| 4 | R5 |
| 5 | R3 |
| 6 | R6 |
| 7 | R4 |
| 8 | R7 |
| 9 | R7 |

Components 2 and 7 share the display id R4. Components 8 and 9 share R7. A rung id is a reading bucket. It is not a dependence proof.

Filename census of the flat modules, by that second component:

| Second | Rung id | Flat files |
| --- | --- | ---: |
| 0 | R0 | 60 |
| 1 | R1 | 240 |
| 2 | R4 | 171 |
| 3 | R2 | 43 |
| 4 | R5 | 208 |
| 5 | R3 | 2 |
| 6 | R6 | 19 |
| 7 | R4 | 5 |
| 8 | R7 | 45 |
| 9 | R7 | 3 |
| named | — | 2 |

File and theorem counts from the regenerated `file_nodes`, by the display rung the generator records. The aggregate module is the extra file in no rung.

| Rung | Files | Theorems |
| --- | --- | ---: |
| R0 | 75 | 1410 |
| R1 | 240 | 6330 |
| R2 | 43 | 701 |
| R3 | 2 | 23 |
| R4 | 176 | 2962 |
| R5 | 208 | 3814 |
| R6 | 19 | 444 |
| R7 | 48 | 931 |

Fifteen addresses are shared by two flat files. The tree lists both on one leaf. The two named root modules are `FiniteDistinctionAlephCheck.lean` and `LGGRPrimitiveDifference.lean`.

The 29 Discovery forwarding modules are not in this tree. Each public declaration they forwarded still has its numbered owner. The crosswalk is `fm/lean/verification/aleph_discovery_crosswalk.tsv`. A forwarding import is not a second proof.

#### 3.1 Relations that are one definition, and relations that are not

`Adequate` in `Aleph.Discovery.TransformationDescent` is defined as `InstitutionalReasoning.FiberConstant` of `p ∘ t`. `adequate_iff_fiberConstant`, in that same file, is `Adequate p t ↔ FiberConstant p (p ∘ t)`, proved by `Iff.rfl`. The two sides are the same definition. That is definitional equality of the propositions, not a new property of every report.

`InducedTransition` is defined as `Descends`. `induced_iff_factors` already says that proposition is `Factors` of `p ∘ t`, again by `Iff.rfl`. It was not restated.

`adequate_iff_quotient` is a propositional equivalence for an endomorphism of `Image p`: adequacy of one total step against that image quotient. `Factors` asks for a map whose domain is all of `R`. Those are different types. `factors_empty_report_empty_demand` is the case where a total decoder exists: `Factors (id : Empty → Empty) id` and `¬ Nonempty Empty`. The separation, fiber constancy without a total decoder, is `fiberConstant_not_factors_empty_demand`. The FiberWidth boundary is `factors_iff_recoverable_and_nonempty_of_nonempty_report`: `Factors p q ↔ Recoverable p q ∧ (Nonempty R → Nonempty Q)`. `realized_fiber_decode_iff` is the equivalence of a decoder on `RealizedReportFiber` with fiber constancy. It does not mention an unrealized value of `R` or `Factors`.

`Stable` in `FutureFaithfulCompression` is a predicate on a `FutureTable` and a report. `adequacy_not_stable_cost` is a conjunction. The first conjunct says `currentReport` is fiber-constant under the constant step `if x = 2 then 2 else 2`. The second conjunct says `¬ Stable costTable currentReport`. The theorem does not say that the constant function fails `Stable`. The theorem stays in that file.

`fiberConstant_of_factors` needs no `Nonempty` hypothesis. `factors_of_fiberConstant` assumes `[Nonempty Q]`. `FiberDescent` says that hypothesis is sufficient and not necessary: an empty report type and an empty demand type still have a total decoder, `factors_empty_report_empty_demand`. `factor_implies_constant_not_converse` is one empty-source counterexample, not the exact boundary. The boundary named in `FiberWidth` is `factors_iff_recoverable_and_nonempty_of_nonempty_report`: `Factors p q ↔ Recoverable p q ∧ (Nonempty R → Nonempty Q)`. This draft does not add a theorem that drops `Nonempty R → Nonempty Q`. `factors_iff_fiberConstant` still assumes `[Nonempty Q]`. The subtype image and the realized-fiber quotient are existence-equivalent in `ImageFactorBridge` by `Classical.choose` one way. The functions are not the same function.

`SixPredicates` keeps six predicates. The file's implication graph is the statement. Three implications hold. The other pairs are separations. They are not one predicate.

`exact_iff_period_zero` says `IsExact g ↔ period g = 0` for the maps on one three-edge integer cycle. `twisted_period_is_one`, in `0.4.0.0.0.CyclePeriod.lean`, says `period twistedOneCochain = 1` and that cochain is not exact. The integer 1 is that loop sum. The theorem does not say that the integer is a cohomology class, and it does not say that it is not one. ANA-110's `H¹` is `ker κ¹` on its own cochain complex. This cycle does not identify the two.

Nothing in this section says that Lift, Forget, or Refuse follows from the sentence "there is simply AlephCore."

Description length, counted as file bytes, not as Kolmogorov complexity. At the parent, `fm/lean/Aleph/Discovery` was 82 files and 1,378,446 bytes, of which 29 Lean forwarders were 3,273 bytes. Those 29 files are deleted. The numbered owners were already the declarations. The two theorems named above sit in those owner files. Of the retirement files under `fm/lean/verification`, 38 successors are blob-identical to the parent, 1,092,236 bytes. `aleph_discovery_disposition.tsv` is 11,168 bytes and `check_aleph_preservation.py` is 23,745 bytes. Those two new files make that retirement set 40 files and 1,127,149 bytes. Fourteen narrative files are pinned by blob id and not copied.

#### 4. Theorems opened in this pass

Each claim below uses the five fields of an active claim. Status names in the ledger mean: `OPENED` for a declaration whose text was read and not re-elaborated; `PAPER_READING` for a consequence read off a definition in this manuscript; `LOWER_LAYER` for a declaration outside the Aleph aggregate; `NOTE` for the moved development record; `OPEN` for a row the alignment register already leaves open.

##### ALEPH-C01. The Lean layer and the seats under it

1. **Statement.** The Lean layer accounted for here is `fm/lean/Aleph` with aggregate `fm/lean/Aleph.lean`. Normal forms have a first Lean seat at `fm/lean/NormalForms`. IR has a first seat in ANA-667, `omega_engine/alephir`, and `src/alephir`. Further normal-form layers and further IR layers remain to be built under this Lean layer.
2. **Holds On (Terms).** The survey revision, the import line of `NormalFormsCore.lean`, and the absence of a `NormalForms` import in `Aleph.lean`, as checked by search in this pass.
3. **Discharges / Extends.** Replaces the v0.0.0.1 sentence that the package supported no mathematical claim.
4. **Counterexamples / Excluded Scope.** `countermodel:` ANA-667 still records the λ=0 claim that a scorer always minimizes at the quotient as conjectured in that paper. `obstructs:` reading a conjecture of ANA-667, or a theorem of `NormalForms`, as a theorem of the Aleph aggregate.
5. **Lean / Rust / Receipt Pointers.** Paths above. No Lake receipt. No Cargo receipt in this pass.

##### ALEPH-C02. The mark and the empty carrier

1. **Statement.** `Aleph.Mark.Presentation` is `Unit`. `Aleph.EmptyCarrier.Presentation` is `Empty`. `presentation_not_empty_carrier` says the two types differ. `no_two_cases` says the mark token does not supply two distinct cases. `no_witness` says the empty carrier supplies no related pair.
2. **Holds On (Terms).** The two presentation types as declared in `0.0.0.0.0.Mark.lean`.
3. **Discharges / Extends.** The alignment register's distinction between mark `Unit` and empty carrier `Empty`.
4. **Counterexamples / Excluded Scope.** `countermodel:` the empty carrier has a report into `Unit` refused by `no_report_in_empty_expr`, because the required map `Unit → Empty` is missing. `obstructs:` treating the inhabited mark and the empty carrier as interchangeable generators of later carriers.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.0.0.0.0.Mark.lean`, `no_two_cases` at the opened declaration, `presentation_not_empty_carrier` immediately after it. No Lake replay.

##### ALEPH-C03. An obstruction blocks a decoder

1. **Statement.** For a report `pi : X → R` and a demand `need : X → Q`, `O pi need a b` is `pi a = pi b` and `need a ≠ need b`. `Factors pi need` is a map `d : R → Q` with `d (pi a) = need a` for every source element `a`. `O_blocks_factors` says a witnessed `O` pair rules out `Factors` for that same report and demand. `O_irrefl` and `O_symm` are the two equational laws of that pair.
2. **Holds On (Terms).** The supplied report and the supplied demand, as the module header states.
3. **Discharges / Extends.** The teaching pattern "equal report, unequal need."
4. **Counterexamples / Excluded Scope.** `countermodel:` `subsingleton_source_no_obstruction` refuses an `O` pair on a subsingleton source, and the module header says that refusal does not use the equal-report conjunct. The empty source has no `O` pair and still has no `Factors` witness, because the decoder would be a map into `Empty`. `directed_not_obstruction_relation` keeps a witnessed irreflexive pair that is not the `O` relation of any report and demand. `obstructs:` passing from "there is no `O` pair" to "a decoder exists," and passing from an arbitrary irreflexive witness to `O`.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean`: `O` at the abbrev, `Factors` at its abbrev, `O_blocks_factors` at the opened theorem. `Cert` stores the report, the demand, and the pair. `ExistsPair` is only the proposition that a pair exists. The header says no declaration builds a `Cert` from `ExistsPair`.

##### ALEPH-C04. Fiber constancy decodes on realized reports

1. **Statement.** `realized_fiber_decode_iff` says a demand factors through the quotient of source elements identified by `pi` if and only if `pi a = pi b` implies `need a = need b`. The decoder in that statement has type `RealizedReportFiber pi → Q`. `Factors` asks for a map `R → Q`.
2. **Holds On (Terms).** The report kernel whose relation is `pi a = pi b`, and the positive fiber-constancy hypothesis.
3. **Discharges / Extends.** ALEPH-C03. The positive half is `demand_descends_to_realized_fibers`, by `Quotient.lift`.
4. **Counterexamples / Excluded Scope.** `countermodel:` a value of `R` that is not `pi a` for any `a` is outside that quotient, so fiber constancy does not choose it. Uniqueness is exactly as strong as the factorization equation: any two total decoders agree on the realized image `im pi`, and off-image values are free subject to the codomain — extensions correspond to arbitrary maps `R \ im pi → Q`. So a total decoder (when one exists) is unique iff `pi` is surjective **or** `Q` is a subsingleton: with `pi : Unit → Bool` constant `true` and `Q = Unit`, the total decoder is unique despite the unrealized report `false`. Off-image freedom implies non-uniqueness only when some off-image value exists and `Q` has two distinct elements. A paper reading of the definition, not a named library theorem: absence of an `O` pair is `pi a = pi b → ¬¬ (need a = need b)`. The biconditional that was opened uses the positive implication. `obstructs:` promoting fiber constancy to a total decoder on all of `R`, and promoting the double-negation reading to a compiled theorem.
5. **Lean / Rust / Receipt Pointers.** Same file, `demand_descends_to_realized_fibers` and `realized_fiber_decode_iff`. No Lake replay.

##### ALEPH-C05. The joint report separates what it retains

1. **Statement.** `Joint pi need` sends `a` to `(pi a, need a)`. `joint_adequate` gives a decoder for `pi` and a decoder for `need` through that pair, namely the two projections. `joint_eq_iff` says agreement of the joint report is agreement of both coordinates. `joint_least` says that if another report `refined : X → R'` has decoders for both `pi` and `need`, then `refined` separates every source pair that `Joint` separates.
2. **Holds On (Terms).** The two equations `p (refined a) = pi a` and `d (refined a) = need a` for every source element. The module header says no cost order is used.
3. **Discharges / Extends.** ALEPH-C03 on the occasion example: `rho` separates `.alpha` from `.omega`, and `Factors rho keepCase`. The constant demand `sameToken` factors through the one-valued report `pi`.
4. **Counterexamples / Excluded Scope.** The file states that `joint_least` is the separation consequence and that the file defines no report-kernel preorder. The decoder equations constrain `p` and `d` on the image of `refined`. `joint_has_no_own_obstruction`, in the restriction module, says `Joint report need` has no `O` pair against that same `need`. `obstructs:` reading `joint_least` as an order-theoretic universal property, and reading a repeated copy of `need` as a new distinction against `need`.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.0.0.0.4.Refinement.lean`, theorems `joint_adequate`, `joint_eq_iff`, `joint_least`. Companion: `joint_has_no_own_obstruction` in `0.2.3.3.0.RestrictionTransport.lean`.

##### ALEPH-C06. Minimum report width for one edge and for the five-cycle

1. **Statement.** `MinimumReportWidth edge width` says there is a faithful report into `Fin width`, and every faithful report into `Fin k` has `width ≤ k`. The task is the edge relation. The comparison class is maps into `Fin k`. The cost measure is `k`. `single_edge_minimum_two` says one undirected edge between distinct endpoints has minimum width 2. `c5_minimum_three` says the five-cycle `C5Edge` has minimum width 3, witnessed by `color3`.
2. **Holds On (Terms).** `Faithful` and `Proper` for the edge relation. `faithful_iff_proper` is stated under decidable equality on the report codomain. Distinct endpoints for the one-edge bound.
3. **Discharges / Extends.** The cosmos-provenance line for `0.2.1.3.0.FiniteReportWidth`: width 2 for one edge and width 3 for the five-cycle.
4. **Counterexamples / Excluded Scope.** `c5_width_lower_bound` is the lower bound from the five adjacencies. The width counts report labels in `Fin k`. `unaryC5Report` is a separate faithful report by lists of one glyph, and `unaryCode_injective` recovers the length. `obstructs:` reading the width as a glyph-alphabet size, or dropping the distinct-endpoint hypothesis from the one-edge bound.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.2.1.3.0.FiniteReportWidth.lean`: `MinimumReportWidth`, `single_edge_minimum_two`, `c5_minimum_three`. No Lake replay. The historical sentence that Lean 4.33.0 checked 130 public signatures of a former `Anomalon.lean` is the library README's record of an earlier run, and this pass did not repeat it.

##### ALEPH-C07. Restriction transports an obstruction on the image

1. **Statement.** If `restrict : Y → X` commutes with both the report and the demand, then `O` for the maps on `X` at `restrict a`, `restrict b` is equivalent to `O` for the maps on `Y` at `a`, `b`.
2. **Holds On (Terms).** The two commutativity equations, for every `y : Y`.
3. **Discharges / Extends.** ALEPH-C03 along a supplied map.
4. **Counterexamples / Excluded Scope.** `countermodel:` `lower_obstruction_need_not_lift` gives a `Bool` report and demand with an `O` pair, a map from `Unit` that hits only `false`, and commutativity, while the obstruction on `Bool` is outside that image. `obstructs:` the inference that every obstruction on a larger carrier lifts along a commuting restriction. The module header says the statement is not a sheaf, a cochain, or an exhaustive search.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.2.3.3.0.RestrictionTransport.lean`, `obstruction_iff_on_image` and `lower_obstruction_need_not_lift`.

##### ALEPH-C08. A bounded horizon blocks the first bit

1. **Statement.** For the Ch04 system `horizonSys T`, the report of all unit-action trajectories of length at most `d`, with `d ≤ T`, has an `O` certificate against the demand that reads the first component of the state. `bounded_report_blocks_decoder` says that report does not factor that demand. `next_depth_separates` says Ch04 supplies an adaptive strategy of depth `T + 1` that returns `false` on `(false, 0)` and `true` on `(true, 0)`.
2. **Holds On (Terms).** Ch04's deterministic system, the unit action, and the bound `d ≤ T`. The certificate pair is `(false, 0)` and `(true, 0)`.
3. **Discharges / Extends.** ALEPH-C03 for this report and this demand. The proof calls `cert_blocks`.
4. **Counterexamples / Excluded Scope.** The module header says these finite statements do not supply a sheaf, a repair-cost law, or an arithmetic or physical implementation. `obstructs:` extending the blocked decoder from depths `d ≤ T` to a claim at every depth.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.3.6.0.0.HorizonCertificates.lean`. The file imports `GenesisAtlas.Ch04_HorizonAndEndogenous`. This pass did not rebuild that import.

##### ALEPH-C09. Exactness on one three-edge cycle is period zero

1. **Statement.** On the cycle `0 → 1 → 2 → 0`, with integer values on vertices and edges, `d0` is the edge difference and `period` is the sum of the three edge values. `period_comp_d0_zero` says every edge difference has period 0. `exact_iff_period_zero` says `IsExact g ↔ period g = 0` for these maps.
2. **Holds On (Terms).** The oriented edges, `d0`, `period`, and cochain equality, as the file header states.
3. **Discharges / Extends.** The library README's sentence that this file does not state an H¹ class.
4. **Counterexamples / Excluded Scope.** `countermodel:` the README records `nonzero_period_not_exact` for `twistedOneCochain`, a cochain of nonzero period that is not exact. `obstructs:` reading period zero on this one cycle as a cohomology class, or as exactness for a longer cycle. The moved note's argument that an oriented cycle of length `n ≥ 1` is exact exactly when its period is zero stays a note argument. Exactness past one cycle stays open there.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean`, `exact_iff_period_zero`. The note was `docs/aleph_developed.md` §10 and §14 (historical; not in the current tree).

##### ALEPH-C10. One deletion is an obstruction for the scalar maximum

1. **Statement.** In `NormalForms`, `extremum2Cochain` is `Joint` of `maxL` and one `eraseMax`. `scalar_max_fails_quotient_descent_witness_is_O` says `[10, 9]` and `[10, 2]` are an `O` pair for `maxL` and that one-deletion demand. `two_deletion_obstruction` says `[10, 9, 8]` and `[10, 9, 2]` are an `O` pair for the two-coordinate report and `twoDeletionDemand`. `two_deletion_misses_one_deletion_pair` says the two-deletion demand agrees on `[10, 9]` and `[10, 2]` while one deletion does not.
2. **Holds On (Terms).** The list functions `maxL` and `eraseMax` as used in those statements, and `Aleph.Obstruction.O`.
3. **Discharges / Extends.** ALEPH-C03 and ALEPH-C05 on these finite lists. This is the lower-layer seat using the Lean obstruction.
4. **Counterexamples / Excluded Scope.** The one-deletion pair and the two-deletion pair are different pairs. `obstructs:` using the two-deletion demand as a witness for the one-deletion collision. The same file also states relational normal-form tags and other repair laws. Those declarations were not reviewed in this pass, so they are not theorems of this section.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/NormalForms/NormalFormsCore.lean`, the four opened theorems from `extremum2Cochain_is_joint` through `two_deletion_misses_one_deletion_pair`. No Lake replay. This file is outside `fm/lean/Aleph.lean`.

##### ALEPH-C14. Recovering an answer is not constructing the test

1. **Statement.** Let \(A\) be a finite family of tests. Write \(r \preceq_D A\) when any two inputs that agree on every answer from \(A\) also agree on the answer to \(r\). Let \(\mathrm{cl}_\Omega(A)\) be the tests generated from \(A\) by the admitted constructors \(\Omega\). Two finite families are observationally equivalent when each test in either family is recoverable from the other. They have the same constructive closure when \(\mathrm{cl}_\Omega\) agrees on them. Those two relations agree for every pair of finite families if and only if
   \[
   \mathrm{cl}_\Omega(A)=\{r:r\preceq_D A\}
   \]
   for every finite \(A\). Compare \(A\) with \(A\cup\{r\}\). Adding \(r\) preserves the observational distinctions of \(A\) exactly when \(r\preceq_D A\). Adding \(r\) preserves the constructive closure exactly when \(r\) is already in \(\mathrm{cl}_\Omega(A)\). The two inclusions are separate obligations: every constructor preserves recoverability, and every recoverable test has an admitted construction.
2. **Holds On (Terms).** A supplied set of inputs, a supplied answer of a test at an input, and a closure operator generated by \(\Omega\). The witness fixes the inputs as \(\mathbb N_0^3\). The constructors are \(0\), \(1=(1,1,1)\), componentwise addition, and componentwise multiplication. The numerical answer is \(N_r(f)=f\cdot r\). The existence answer is \(B_r(f)=[f\cdot r>0]\).
3. **Discharges / Extends.** ALEPH-C04 asks when a demand decodes from a report. This claim asks when that success is the same fact as an admitted construction of the test. `factors_iff_recoverable_and_nonempty_of_nonempty_report` stays the `Factors` boundary in `FiberWidth`. It is not restated, and it is not counted again.
4. **Counterexamples / Excluded Scope.** The witness below separates the two inclusions. `obstructs:` reading a rational decoder, or a Boolean function of existence bits, as a construction from \(0,1,+,\odot\). This pass does not add a characteristic-wide canonicality dichotomy. It does not give the odd switching class on the four-cycle a dihedrally invariant representative, and it does not change `fm/lean/NormalForms/SwitchingNormalForm.lean`, whose normalizer takes a supplied forest. Subtraction is not an admitted constructor. A cap need not preserve it: truncating at \(2\) sends both \(2\) and \(3\) to \(2\), while \(2-1\) and \(3-1\) truncate to different values. A Hermite normal form for a language that admits subtraction is a separate extension.
5. **Lean / Rust / Receipt Pointers.** No new declaration in `fm/lean/Aleph`. `lake build` of the library was not run. The finite procedure and the witness are [docs/observation_construction.py](../../src/aleph/src/observation_construction.rs), checked by [docs/test_observation_construction.py](../../src/aleph/tests/ported_observation_construction.rs). The six original `test_*` functions were concatenated into the module file, which therefore did not parse as committed (mid-file `__future__` import, self-import); the final repair splits implementation and tests, removes the misplaced `__future__`/self-import, and adds three degenerate tests (empty/zero RREF, empty width, constant readouts): 9/9 pass run directly, `py_compile` exit 0 (pytest not installed in the checking environment).

On \(\mathbb N_0^3\), numerical recovery and existence recovery have exact descriptions. The numerical answer to \(r\) is a function of the numerical answers to \(A\) exactly when \(r\) lies in the rational span of \(A\). If it does, each coordinate of the answer is a rational combination of those readings. If it does not, some integer vector is orthogonal to every test in \(A\) and not to \(r\), and the positive and negative parts of that vector are two inputs in \(\mathbb N_0^3\). The existence answer to \(r\) is a function of the existence answers to \(A\) exactly when the support of \(r\) is a union of supports of tests in \(A\), allowing the empty union. A nonnegative vector meets a coordinate set exactly by meeting its members, and the standard basis vector of one coordinate separates distinct supports.

| What the report must recover | Exact criterion |
| --- | --- |
| Numerical answer to \(r\) | \(r\) lies in the rational span of \(A\) |
| Existence answer to \(r\) | the support of \(r\) is a union of supports of tests in \(A\), allowing the empty union |
| A construction of \(r\) from \(0,1,+,\odot\) | \(r\) lies in the generated unital subsemiring \(S(A)\) |

Let \(U=\{100,010,001\}\) and \(V=\{200,020,002\}\), with the strings read as triples. Both families span \(\mathbb Q^3\), so both numerical kernels are equality of inputs. Both support-closures are the full power set of the three coordinates, so both existence kernels are equality of the set of positive coordinates. The two families therefore distinguish the same pairs of inputs under both readouts. Membership goes the other way. \(010\) is already in \(U\), so \(010\in S(U)\). Every vector in \(S(V)\) has three coordinates of the same parity: the generators, \(0\), and \(1=(1,1,1)\) do, and componentwise addition and multiplication preserve that property. \(010\) has mixed parity, so \(010\notin S(V)\). A numerical decoder can halve the second reading of \(V\). The admitted constructors cannot produce the second unit vector.

The other inclusion fails on a different pair. From \(110\) and \(101\), componentwise multiplication constructs \(100\). The inputs \(100\) and \(011\) give the same two numerical readings \((1,1)\), and the same two existence readings, while \(100\) separates them. The constructed test is not recoverable from the family that constructed it.

**Corollary.** Membership of a target \(r\) in \(S(A)\) is decided by capping coordinate \(i\) at \(r_i+1\) and closing under capped addition and capped multiplication, starting from \(0\), \(1\), and the caps of the generators. The cap preserves both operations. The target is the only vector that caps to itself, so it occurs in the capped closure exactly when it occurs in \(S(A)\). The search has at most \(\prod_i(r_i+2)\) states. A positive result stores an expression in the original generators. A negative result stores the finite capped set: it contains the cap of each generator, it is closed under the capped operations, and it excludes the target.

For \(010\) against \(V\), the cap is \((1,2,1)\), so the state bound is \(12\). The closed set has these \(9\) triples and does not contain \(010\):

`000`, `001`, `020`, `021`, `100`, `101`, `111`, `120`, `121`.

The generators \(200\) and \(002\) sit outside that box. Their caps, `100` and `001`, are in the set. \(020\) is already inside it.

The same procedure accepts \(010\) from \(U\) by the generator itself, and accepts \(100\) from \(\{110,101\}\) by the expression \(110\odot 101\).

One finite regression checks the two readout criteria on every family of nonzero supports in \(\{0,1\}^3\). There are \(128\) families and \(16384\) ordered pairs for each readout. On those families, equality of existence kernels on the \(8\) vertices agrees with equality of support union-closures, and equality of numerical kernels on \(\{0,1,2\}^3\) agrees with equality of rational row spaces. Inside the box \(\{0,1,2,3,4\}^3\), which has \(125\) points, the constructed semirings meet the box in \(55\), \(125\), and \(35\) points for \(W=\{100,110,101\}\), \(U\), and \(V\). Those sets are the vectors with first coordinate at least the other two, the whole box, and the equal-parity vectors. The regression does not replace the argument for a general finite family.

#### 5. Families opened, and families left apart

Acceptance item 14.3 is not complete. ALEPH-C14 is not an identification of the `Factors` boundary with equality of semiring closures. A bridge was added only where a definitional equality was already the definition and a separating example did not kill it: `adequate_iff_fiberConstant` in the file that defines `Adequate`. `twisted_period_is_one` names `period = 1` on one cochain beside `nonzero_period_not_exact`. No other family below survived as a new equivalence. Modules outside this list were not pairwise compared. `fm/lean/Aleph/AlephExternal` holds 99 Lean files that this pass counted and did not read. An `EXACT` alignment row still requires the audit token, a statement excerpt, its sha256, and a printed axiom footprint. This draft adds none.

**Already the same definition, or an existing specialization.** `ObservationalAdequacy` defines `TAdequate` as `Adequate` and `induced_iff_factors` by `Iff.rfl`. That file already states the consolidation. It was not copied. `ContextualRepair.obstruction_iff_collapsed` is `O (pairReport r i j) id false true ↔ collapsed r i.val j.val`, a specialization of `O` to that report, not `adequate_iff_fiberConstant`. `HandoffRetention` already says `SummaryDecides` is the assigned-context specialization of `SummaryDecidesAll`. `FutureEquiv` is `∀ c, answer s c = answer t c`. `BehavioralEquiv` is `∀ t, Tfam t → p (t a) = p (t b)`. The file calls `FutureEquiv` a summary form. The quantifiers differ, so no new biconditional was added. `FiberWidth.factors_iff_recoverable_and_nonempty_of_nonempty_report` is the exact `Factors` boundary. `decoder_iff_of_section` is the existing specialization `FibreConstant ↔ Factors` when a right inverse of the report is supplied. `FiniteReportWidth.quotient_decoder_iff` is `FibreConstant ↔ Factors (fibreMk rep)`, the existing `recoverable_iff_fiber_constant` on the quotient map.

**Obstructions.** `Apartness.IsApart` requires irreflexivity, symmetry, and cotransitivity. `O_irrefl` and `O_symm` are proved. Cotransitivity is not stated. A separator: `a` and `b` have the same report and different demands, and `z` has a different report from both. Then `O` holds at `a, b` and fails at `a, z` and at `z, b`. `HigherCellOnset.d1_cycleTri` is `d1tri cycleTri = 3` for `cycleTri = (1, -1, 1)` on `Int × Int × Int`, and `cycleTri_not_exact` says that triple is not a coboundary. `CyclePeriod`'s twisted cochain has period 1 on a different carrier. `d1_d0_tri` is a direct proof on the triple. `Cochain.coboundary_square_zero` quantifies over a `Complex` and an `AddCommGroup` and is not the proof used. `CoveringDescent.diamond_agreement_not_flat` gives `p1 = p2` with `curvature p1 1 rca ≠ 0`, witnessed by `2, 2, 0`. Path agreement is not flatness and is not `Factors`. `CertifiedHolonomy` defines `proj` on rationals and `D4`. Its `circ` is `e.1 + e.2.1 - e.2.2`, and `d1_d0_zero` says `circ (d0 x y z) = 0`. That is not `period` on the three-edge cycle and not `IsExact`. `GaugeCountermodels.Gauge2` is `Int → Int → Int`. `Sym` and `SepAdd` are properties of that function. The file does not mention `FiberConstant`. `AuthorityFirewall.isAuthS_factors_through_isAuth` says `IsAuthTerminal (guardedTerminal e)` for a `Sum.inl` section. That is not `Obstruction.Factors`. `no_guard_truth_decoder` says no `SevenGuards → Bool` recovers every claim from an all-true guard, and `asserted_guards_not_evidence` is one all-true guard with `¬ (1 = 2)`. `LGGRPrimitiveDifference.zeroRel_equivalence` says `ZeroRel` is an equivalence, hence reflexive. `O` is irreflexive. `SixPredicates` keeps six predicates. Three of the thirty directed implications hold. The predicates were not collapsed. `0.0.0.0.3.Obstruction.lean` is 11,865 bytes and `1.1.2.0.0.Obstruction.lean` is 19,592 bytes. Neither file was deleted.

**Section map, opened and not identified.** `XiArithmetic`, `ConditionalDensityLift`, and `DualWitnessXi` are the integer and rational port: mass, dot products, and the conditional-density statements. A search of those files found no `FiberConstant` and no `Factors`. Zero mass stays refused there, and the real analytic bounds stay unclaimed, as the README says. `0.4.1.10.3.ConditionalDensityChecks` is outside the public aggregate. `SingleCrossing.MeanValueOn` is a hypothesis on a function and an interval. `endpoint_spike_not_mean_value` separates one rational function from that hypothesis. It is not fiber constancy. `ActivationReal` imports Mathlib and was not elaborated. `BilateralRecordChecker` checks stored fields. The file header says those results hold on the stored fields. A search found no `FiberConstant`. `FiniteExhaustion` is a finite-fuel run. `RelationLabels` defines `Sameness` and `DiagonalZero` for a supplied comparison. `ne_of_noSameness` uses the diagonal law. Searches of `StageCapacityControls`, `BoundaryAndEdgeExamples`, and `QuadraticAndModularReadouts` found no `FiberConstant` and no `Factors`. The gauge range `0.4.1.3.0.CoordinateWiseGauge` through `0.4.2.9.0.JordanQuaternion`, and `0.4.1.11.*` and `0.4.1.12.*`, stay Init cores. `GaugeCountermodels` was the file opened from that range. The real `Fin k → ℝ` theorem, Hahn–Banach, and the cofinal density step stay in `fm/lean/Math/ProjectionObstruction`, outside this aggregate. Core-note sentences stay carried external statements in ANA-666. They are not Aleph theorems. Lemma S6 stays the deposited open obligation. The integer period is not `ker(κ¹)`.

#### 6. The moved development record

The contents of `_ow/aleph` were moved into `docs/`; most of that record has since been retired from the current tree, so the table below is a historical inventory, not live links.

| File | Role |
| --- | --- |
| `docs/aleph_developed.md` (historical; not in the current tree) | §§1–16. Woland solutions, GLM synthesis, criterion algebra read once, responses, and the discipline rule. |
| `docs/glm_developed.md` (historical; not in the current tree) | GLM-only pass. |
| `docs/aleph_prompts.md` (historical; not in the current tree), `docs/glm_prompts.md` (historical; not in the current tree) | Retired prompt ledgers. One prompt still asks for the text of `canonicalLabels_eq_iff`. |
| `docs/responses_aleph.md` (historical; not in the current tree), `docs/responses_glm.md` (historical; not in the current tree) | Source responses. They were not compiled here. |
| `docs/archive/` (historical; not in the current tree) | Manifests, transcripts, the criterion algebra, Lean witnesses, the GLM package, and the historical GLM lake receipt. |

Evidence labels inside those notes stay as written. Excerpt means archived Lean whose build was not rerun. Receipt means the GLM lake receipt text, not a rerun. Argument means a proof written in the note. Supplied means uncompiled text. Cited means an owner that is not in the vendored package. Open stays open.

##### ALEPH-C11. The commitment lattice is a note, with an archived witness

1. **Statement.** On frame readings, the note's K1–K7 are reflexivity, symmetry, transitivity, distinctiveness of singletons, separation of the empty frame from a nonempty frame, multiplicity, and `orderRespecting`. K7, as written, says `R(x, y)` implies `x = y` as host lists. The note's argument says K1 and K7 together are list equality, and therefore yield K2, K3, K4a, K5, and K6. Symmetry, transitivity, and distinctiveness have separate countermodels in the note: `directedR`, `nontransR`, and the coarsest reading.
2. **Holds On (Terms).** The predicates as named in `docs/archive/archive_aleph/src-20261213-015-wit-aleph-canonical.lean`, and the frames those predicates quantify over.
3. **Discharges / Extends.** Nothing in the Aleph aggregate. A search of `fm/lean/Aleph` for `orderRespecting` found no match.
4. **Counterexamples / Excluded Scope.** `countermodel:` `directedR` satisfies K1 and K3 and fails K2. `nontransR` satisfies K1 and K2 and fails K3. The coarsest reading satisfies K1–K3 and fails K4a. `obstructs:` treating K7 as mere order preservation, treating the seven rows as independent, and promoting the archived witness to a theorem of `fm/lean/Aleph.lean`.
5. **Lean / Rust / Receipt Pointers.** `docs/aleph_developed.md` (historical; not in the current tree) §2, label Argument for the collapse and Excerpt for the named countermodels. The witness file was not typechecked in this pass.

##### ALEPH-C12. Rows the alignment register leaves open stay open

1. **Statement.** `OWE-05`, `Q-01` through `Q-07`, MSS-N licensed depth `D = 0`, and `GCA-C8-06` stay open. `MSS-2 = S(2)`, the Postnikov identification, and the rejected carrier-card formula stay refuted. `SameReportTree`, `MSS-8`, and `MSS-18` stay `NOT_PORTED`.
2. **Holds On (Terms).** The dispositions in [CANONICAL_ALEPH_ALIGNMENT.md](../documentation/anomalon_cosmos/CANONICAL_ALEPH_ALIGNMENT.md).
3. **Discharges / Extends.** Nothing. This paper records the register. It does not close a row.
4. **Counterexamples / Excluded Scope.** `obstructs:` marking any of those rows `EXACT` from the census in §1.
5. **Lean / Rust / Receipt Pointers.** The register and `canonical_aleph_claim_crosswalk.tsv`. `check_canonical_aleph_alignment.py` was not run in this pass.

##### ALEPH-C13. One-step adequacy is fiber constancy; one cochain has period 1 and is not exact

1. **Statement.** `adequate_iff_fiberConstant` is `Adequate p t ↔ FiberConstant p (p ∘ t)`, by `Iff.rfl`. `induced_iff_factors` is definitional and was already named. On `twistedOneCochain`, `period = 1` and the cochain is not exact.
2. **Holds On (Terms).** One total step `p` and `t` for the adequacy biconditional. The three edge maps of `0.4.0.0.0.CyclePeriod` for that one cochain. Not every report, and not ANA-110's cochain complex.
3. **Discharges / Extends.** Names the definitional equation next to `Adequate`. Names the integer 1 next to `nonzero_period_not_exact`. Does not replace `induced_iff_factors` or `adequacy_not_stable_cost`.
4. **Counterexamples / Excluded Scope.** `countermodel:` `adequacy_not_stable_cost` keeps fiber constancy of `currentReport` under the constant step and separately `¬ Stable costTable currentReport`. The empty source in `factor_implies_constant_not_converse` is fiber-constant and not `Factors`. `obstructs:` reading either biconditional as `Stable`, reading `period = 1` as `H¹ = 1` or as `H¹ = 0 + ε`, and marking "the integer is not a cohomology class" as a theorem of `twisted_period_is_one`.
5. **Lean / Rust / Receipt Pointers.** `fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean` and `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean`. Elaborated by `fm/lean/verification/check_lean_statements.py` with `leanprover/lean4:v4.33.0`. `#print axioms Aleph.Discovery.TransformationDescent.adequate_iff_fiberConstant` does not depend on any axioms. `#print axioms Aleph.CyclePeriod.twisted_period_is_one` depends on axioms: [propext, Quot.sound]. `lake build` of the library was not run.

#### 7. What the next pass can add

A Lake replay of the modules named in §4, at the pinned toolchain, with the axiom footprint of each named theorem. Elaboration of the two Mathlib hosts and of `FixedInterpreter`, whose `GenesisCompUniv` import is not on a Lake `srcDir`. Normal-form layers beyond `NormalFormsCore`, and IR layers beyond the ANA-667 boundary and the packages already on disk. The prompt for `canonicalLabels_eq_iff` is still unanswered. The match with `kernelPattern_eq_iff` stays open with it. Whether a repeated lawful extension can shorten proofs that are already written, beyond the definitional abbreviations in §3.1, stays open. It is not a claim about every module.

## Part III: Aleph IR

Historical source: `paper_aleph_ir.md` (pinned main revision `012d37ac40d2b919d02284c0a49e8c69cad72083`).

### When must Aleph remember a distinction?

**Aleph IR research plan and decisions B1–B6**  
**AuthorityEffect: None. Disposition: WAIT.**

Aleph should earn a new representation by showing what a consumer could do with it that the old report made impossible. The smallest convincing result would fit on one page: a declaration supplies a demand, two inputs agree under the old report, a permitted continuation separates them, a checked repair explains both the split and the merges that survive, and a second family uses the repair. An inventory, a small quotient, and a short encoding each answer a different question.

The decisions below specify the design. Slice 0, the five-path component boundary, was commissioned in `lean4/ComponentBoundary.lean` (historical path, retired 2026-12-27; canonical target: `fm/lean/Aleph/Core/1.3.ComponentBoundary.lean`), in `omega_engine/alephir/aleph_ir/domain/component_boundary.py` (`component_boundary.py`), and in the production crate `src/alephir`. A source inventory of `fm/lean/Aleph` and of `bignum-main`, measured with the repaired import parser, is recorded at the end, followed by elaboration of the two size-2 pairs on Lean 4.33.0. Ablation, harvest, the MDL scorer, and a full Mathlib build still wait.

#### A distinction we can explain to a reader

Take two module paths, one with components `[A, "B.C"]` and one with components `[A, B, C]`. Flattening components with a dot displays both as `A.B.C`. Now ask for the displayed name of the parent. The first yields `A` and the second yields `A.B`. Any function of the flattened string alone must return the same answer on both. That proves a component boundary matters to this consumer.

The five-state fixture adds the empty path, `[A]` and `[A,B]`, with parent fixing the empty path. Flattening initially gives four classes. The two paths above constitute the sole ambiguous pair. Splitting it leaves five singleton classes, so parent descends and no further split is possible. This is a proof on five inputs. Moving to a Lean module resolver requires a separate check of quoted components, package identity, search paths and ambiguous imports. The supplied `ir_2.md` (historical IR notes; not in the current tree) reports the finite checker result. A later slice should replay it and exhibit a real resolution or invalidation decision repaired by preserving that boundary.

**Theorem on fixed terms (paper proof).** Give one participant a carrier $X$, an observation $O$ comprising the report and protected readouts, and admitted deterministic total operations $G$ on that carrier. Include the empty word. Define

$$
x\sim y \quad\Longleftrightarrow\quad
  \forall w\in G^*,\ O(w(x))=O(w(y)).
$$

The empty word gives a decoder from the realized quotient to $O$. Prepending a generator to each tested continuation proves stability, so $[x]\mapsto[g(x)]$ is well defined. Conversely any stable equivalence that preserves $O$ preserves $O\circ w$ by induction on word length. Every such equivalence therefore refines $\sim$. This gives the unique coarsest partition on these terms, up to class labels. Finite exhaustive refinement begins at equality of $O$, splits by inverse images until stable, and can make at most $|X|-|X/\ker O|$ strict increases in block count. A separating word proves necessity. Decoding and stability prove sufficiency. Neither construction selects a canonical representative or proves minimum byte length.

Keep types, observers and equality conventions in the terms. For partial operations, specify what the participant observes when an operation refuses and at which step. For binary operations, test the admitted contexts in both slots. Dependent arguments require typed transports. With missing transitions or an exhausted search budget, return the unexamined frontier. With constant $O$ and only total operations, every pair agrees after every word. The rule forgets everything on those terms. The origin of the first contrast or demand remains open.

#### B1. Preserve the paste as a sketch

Choose the rewrite path. Keep the pasted crate in `ideas.md` (historical IR notes; not in the current tree) as design history. A future implementation can reuse an algorithm or a test vector after checking it against B2 and B5. Compiling an unchanged copy first adds no evidence about the chosen contract. The verification notice records an arithmetic check of logarithm constants and no executed `cargo test`. The pilot's Lean results belong to a different artifact. The first Rust test claim must name the actual revision, command, toolchain, tests discovered, exit and failures of the rewritten crate.

#### B2. One versioned wire contract

Use the following field list for **refiner schema v1**. This is a proposed contract for the later Rust component. It has its own version independently of the Python index, declarations, evidence records and CP2 receipts.

`NodeId` is **u32**, a dense handle local to one immutable shard manifest. `ClassId`, `OpId` and `ReportId` are u32 scoped to the relevant partition or registry. A persistent expression reference uses its shard manifest plus node handle, or a content digest with canonical bytes available for equality checks. Check capacity including exclusive-end offsets before allocation. Split an oversized shard or record a capacity limit. Never truncate an ID. `Digest` is 32 SHA-256 bytes.

| ObstructionWitness variant | Ordered fields |
|---|---|
| Collision | `a: NodeId, b: NodeId, shared_class: ClassId, op: OpId, img_a_class: Option<ClassId>, img_b_class: Option<ClassId>` |
| MissingImage | `op: OpId, unreached_target: ReportId` |
| CompositionDefect | `op_left: OpId, op_right: OpId, a: ClassId, b: ClassId, lhs_witness: NodeId, rhs_witness: NodeId` |
| SelectionSymmetry | `base_class: ClassId, symmetry_op: OpId, fiber_size: NonZeroU32` |
| JointGluingFailure | `conflict_cycle: Vec<(ClassId, OpId)>` |
| DiagonalWitness | `representation_class: ClassId, fixed_point_free_op: OpId` |

`Some(c)` means a defined successor in class $c$. `None` means a checked, observable refusal under a contract with one refusal outcome. Unknown input or an absent edge cannot produce `None`. Use explicit option tags, preserving the full ID range. A rejection, an actual self-loop, an absorbing state and an observed refusal each retain their declared behavior. A system with several distinguishable refusal outcomes needs those outcomes represented before this contract can accept it. Identify the composition diagram and its side order in the terms manifest. A witness points into evidence: for example, checking a missing image requires complete coverage of the stated domain, and a conflict cycle earns a minimality claim only after a separate check.

| EscalationAction variant | Ordered fields | Rank |
|---|---|---:|
| PartitionSplit | `splitter_class: ClassId, op: OpId` | 0 |
| BaseCover | `unrolled_cycle: Vec<ClassId>` | 1 |
| FiberEnrich | `target_class: ClassId, schema_id: u32` | 2 |
| CocycleWeaken | `op_a: OpId, op_b: OpId, cocycle_table: Digest` | 3 |
| CommitmentDrop | `dropped_op: OpId` | 4 |
| HardRefusal | `reason: Digest` | 5 |

Bind the schema registry to the run manifest. A schema identifies the actual fiber observations, their checker and decoder. Cardinality alone would identify many inequivalent repairs. Keep both operations in a cocycle repair. A change of terms must identify the old and new contracts. A weakened or dropped protected demand can never pass the old comparison. A permitted drop of a soft demand is recorded and scored against the original evaluation workload.

| EpochReceipt field, in wire order | Type and meaning |
|---|---|
| schema_version, epoch | u32, u64. Use version 1 and start at epoch 1. |
| prev_receipt, run_manifest | Digest, Digest. Use a zero predecessor at genesis. The manifest binds inputs, initial partition, environment, checker, registries, observations, commitments, scorer configuration and budgets. |
| partition_merkle_root, forcing_witnesses | Digest, vector of Digest. Record the resulting partition and sorted distinct replayable witnesses. |
| action, decision_record | EscalationAction, Digest. The decision record binds the candidate set, checked outcomes, resulting terms, score components, exclusions and any tied alternatives. |
| mdl_before, mdl_after | Tagged score in each position: finite Q16 u128, hard-infeasible, or unscored with a reason digest. |
| non_canonical_tie, receipt_hash | Boolean, Digest. Record a tie between distinct equally ranked candidates before the deterministic digest choice. |

The receipt is **hash-linked and unsigned**. It has no named signer, signing key or signature field. Compute its hash over the schema-specific domain tag and every preceding field in the displayed order, excluding the hash itself. Use big-endian fixed-width integers, explicit variant tags and length-prefixed vectors. Sort sets by canonical bytes and retain order in sequences such as a cycle traversal. Bind or canonically number classes before hashing. A replay checks the input manifest, predecessor, candidate, witness and resulting partition, then recomputes the hash. Authorship would require a separately specified signature protocol.

#### B3. Register hypotheses now and score them only on counted evidence

The four families of thresholds are prospective empirical hypotheses. They do not gate starting a shard. Freeze the protocol before inspection, publish counts alongside rates, and record intermediate outcomes between a target and its stated refutation boundary. Failure speaks to the measured shard and specified comparison.

| Hypothesis | Quantity and interpretation |
|---|---|
| Anti-memorization | $\rho=\lvert Q_{\rm train}\rvert/\lvert X_{\rm train}\rvert$. Target ≤0.05, refutation band >0.25. Report exact counts. |
| MDL savings | For each of Baseline 1 (raw hash-consed terms) and Baseline 3 (frequency compression), report $(L_b-L_{IR})/L_b$ on the same finite workload and code convention. Target ≥25% against **each**. Also report actual serialized sizes, decoder, residual, evidence and retained-source costs separately. |
| OOD transfer | Per 1,000 evaluated unseen proof steps under a frozen schema, count distinct hard collision events using a fixed step/event identity. Target ≤5.0 and strictly lower than Baselines 2 (syntactic hashing) and 3. Record unseen inputs, abstentions, unsupported steps and coverage for every method. |
| Rediscovery | On the same aligned, labelled items, use arithmetic-normalized mutual information $2I/(H_1+H_2)$. Target ≥0.80 separately on A and B and ≥0.65 on C. Below 0.40 on A or B is a prespecified failure for that suite. Check whether C actually shares a construction across domains. Record degeneracies as unscored. |

For this design $X_{\rm train}$ means **distinct admitted, typed expression nodes** in the frozen discovery split under one root, pin and equality/interning convention. Publish the node-to-shard manifest, count only nodes the admission contract covers, and deduplicate across selected modules by checked structural identity. Record excluded nodes and reasons. File paths, declarations, visits to a shared subterm and external pins have different denominators. A missing harvest leaves the denominator **unknown**. A zero denominator is unscored. A missing proof trace precludes a per-step metric even if an expression shard exists. Do not infer tactic transitions from a final kernel term.

Hold out import families and their dependent leaks before training. Remove aliases, duplicates and solution-bearing bodies across splits, document shared prerequisites, and report the achieved split sizes. The proposed 70/15/15 shares are planning targets. Evaluate frozen schemas on new inputs through a specified recognizer and record out-of-support cases. A partition of the training nodes by itself makes no prediction on a new node. Any unsound promoted merge invalidates that evidence path regardless of its score.

#### B4. Keep separate owners

Reserve **`fm/aleph_refiner/`** for a possible Cargo package named **`aleph-refiner`**. This is the proposed location if execution is commissioned. Keep `omega_engine/alephir` as the Python digest and discovery owner. Start from its extractor, inventory, indexed retrieval, Lean replay, LLR and CP2 independent checker. A Rust component would consume immutable manifests and return checked finite proposals through a versioned interface. Its first justification would be a measured bottleneck and agreement with the existing checker.

Mathlib remains a separately supplied Lake root. An absorbed construction enters Aleph with a checked instantiation, precise recovery claim, source-specific remainder and live dependency list. Keep Mathlib outside `lean_lib Aleph`; wholesale `import Mathlib` would defeat that dependency accounting.

**Commissioned homes.** The Python application remains `omega_engine/alephir`. Production Rust is the package `aleph-ir` at `src/alephir` (`F1`–`F4` clean architecture + `generalize`/`detect`/`compress` + `distinctions_parity`). The canonical Lean check lives in `fm/lean/Aleph/Core/1.2.AlephIR.lean`, `1.3.ComponentBoundary.lean`, and `fm/lean/AlephIR/` (historical staging `lean4/` retired 2026-12-27). The earlier proposal of a separate package `fm/aleph_refiner` named `aleph-refiner` is not the location in use.

#### B5. Freeze one scoring rule and separate its proof obligation

For a nonempty complete finite workload, let $n=|X|$, $q=|Q|$, $r$ be the number of active observable report labels, $s_c=|c|>0$, and $d_g$ the number of blocks with a defined transition under operation $g$. Let $w$ count distinct unresolved soft collision records keyed by the ordered operation and canonical unordered pair of input nodes on the frozen workload. Let $e$ be the whole-bit size of the canonical auxiliary payload needed to interpret the model beyond the costed tables, including masks for partial domains, schema and cover data, and any nonshared dictionary. Publish the payload and the common side information for all baselines. Define $S=2^{16}$, $h(k)$ as the Q16 integer logarithm below and $\delta(q)$ as the whole-bit Elias-delta length for a positive integer. On hard-feasible candidates the single score, in units of $1/S$ bit, is

$$
\begin{aligned}
L_\lambda ={}&
 S\,[\delta(q)+e]+q\,h(r)+\sum_{g\in G}d_g h(q)\\
 &+\sum_{c\in Q}s_c\,[h(n)-h(s_c)+\lambda h(s_c)]\\
 &+w\,[h(n)+h(r)] .
\end{aligned}
$$

The three lines charge model, data and soft exceptions. A witnessed hard violation has score $+\infty$ represented by the hard-infeasible tag. Incomplete hard checks, empty inputs, arithmetic overflow and budget exhaustion give unscored outcomes with reasons. Use checked integer arithmetic, keep the breakdown and use no floating point. This is an exact integer evaluation of a specified **MDL proxy**. Its idealized table widths and exception price are not a decodable bitstream. A claim about lossless storage requires an actual encoding, a round-trip, and measured bytes.

**One logarithm.** For positive u64 $k$, compute $b=\lfloor\log_2 k\rfloor$ by bit length. Normalize $k/2^b$ to Q60 by shifts, flooring a right shift. Square the Q60 integer in u128 and shift right 60. Append a one if the result is at least $2^{61}$, halving it by a right shift in that case. Otherwise append a zero. Repeat 17 times starting from an empty fractional bit string. For its resulting integer $f$, return $S b+\lfloor(f+1)/2\rfloor$. Thus $h(1)=0$; zero is outside the domain. This defines the approximation including rounding. Table lookup has no normative role. With $j=\lfloor\log_2 q\rfloor$, $\delta(q)=j+2\lfloor\log_2(j+1)\rfloor+1$.

**Two fiber modes.** Use exactly $\lambda\in\{0,1\}$. Zero prices operational forgetting. One charges the flat within-fiber residual. At one the entire data line reduces identically to $n\,h(n)$, a useful arithmetic invariant. A soft-probe sensitivity study varies a separately versioned probe manifest and holds the fiber mode fixed. Compare candidates only on the same terms and workload.

**Selection.** Require independent hard-feasibility replay first. Among eligible repairs minimize the tuple $(0,L_\lambda,\mathrm{rank},q'-q,\mathrm{partition\_root},\mathrm{candidate\_digest})$ lexicographically, using signed growth. The final digest covers canonical action, terms, auxiliary schema and evidence, resolving distinct actions with the same partition. Deduplicate identical packets first and verify canonical bytes on a digest collision; an unresolved collision blocks selection. Flag distinct candidates tied through growth and retain every tied alternative. Digest order chooses a reproducible representative. For an optional soft change, retain the existing feasible model unless the *total* score strictly falls. For a hard defect, restoring the contract takes priority over cost. Rank 5 `HardRefusal` is a terminal receipt outside the minimization. Record it when a checked obstruction remains and no authorized candidate repairs it among those evaluated. Record incomplete enumeration as such; a timeout cannot establish impossibility. A refusal leaves the partition and its score unchanged and binds its reason in the decision record.

**Proof status.** The fixed-terms coarseness theorem above has a paper proof. The assertion that the general scorer at $\lambda=0$ always minimizes at that quotient is **CONJECTURED** and unavailable as an implementation assumption. Even on one carrier, a soft exception charge can reward distinguishing a pair the hard operations never separate. A narrower theorem could fix total deterministic operations, a fixed report alphabet and auxiliary cost, no soft exceptions, and only stable refinements as competitors. It would still need to show monotonicity for the actual fixed-point score, handle equal scores, and say whether it proves a minimizer or uniqueness. Keep claims about covers, selection and minimum storage separate.

#### B6. First typed shard

Use the **repository-root `omega_codex` Lake package** (`./lakefile.toml`, `./lean-toolchain`, `leanprover/lean4:v4.33.0`). The six allowed target names are **DitaTorus, Computation, BornObserver, NumberTheory, FiniteToContinuum, PhaseKernels**. Resolve their module memberships from that manifest, including explicit globs. Read only matching artifacts from that build environment, normally under the root's `.lake/build/lib/lean/`, after checking their source, pin and ownership. A missing artifact is an outstanding input. Modules from a nested build with the same source path do not substitute for it. The root target selection and pin were checked against the reference revision. [Root Lake manifest](https://github.com/dbccpage/omega_codex/blob/c3e0477ac3a64f4fbc1470731a8cd021aca1bf06/lakefile.toml) · [Root toolchain](https://github.com/dbccpage/omega_codex/blob/c3e0477ac3a64f4fbc1470731a8cd021aca1bf06/lean-toolchain)

Record each import leaving the shard, including bare `Mathlib` and every `Mathlib.*`, as external with its identity and resolution status. Mathlib closure at this stage is incomplete. Block promotions that require that closure. Keep the nested Math 4.34.1 package and historical 4.35.0 IR evidence in separate manifests. Leave the `mathlib4` pin `d13f23b723b8a846827a245b89c10fc7d3f11612` unfetched. Reading sources for a census and certifying a declaration at typed depth are separately counted activities.

#### Campaign sequence after a separate instruction to proceed

| Slice | Work and acceptance evidence |
|---|---|
| 1. Reproduce the baseline | Pin revision, owner map and environment. Replay Python, CP2–CP4, LLR and applicable Lean checks. Verify CP2 actually discovers tests. The supplied baseline reports 654 systems and 7,425 assertions under direct execution. Preserve CP3's failed prediction of 51 classes against 50, including the exact failure and its separate corrected regression. |
| 2. Make evidence trustworthy | Replay the 100,001-dependency invalidation and prove the tail change reaches dependents or marks closure incomplete. Test cycles, diamonds, missing modules, nested comments, quoted names and ambiguous roots. Bound work before pair scoring, measure recall against exhaustive small cases, and profile one 10,000-declaration bucket. Keep CP2 v1 replayable. Test any compact certificate against a forged split, unnecessary refinement and swapped input. |
| 3. Trace one demand through the existing IR | At B6 scope, connect source and owner (IR-0), elaborated binders and expression (IR-1), operations and dependencies (IR-2), candidate law (IR-3), witness or bridge (IR-4), and a replayed Lean claim or counterexample (IR-5). Preserve universe, type, hypotheses and available bodies. Search for existing descent or reconstruction first. A failed search or failed `rfl` leaves the relation open. |
| 4. Admit a repair and try to erase it | Cite a specific use site and preservation obligation. Pull the protected readout back along a separating continuation. Minimize the repair by erasure, exhibit the old-report decoder and induced operations, and test a new demand that breaks an old map. Compare complete fibres across batch, incremental, reordered and repeated runs. On retraction permit merges from original evidence. |
| 5. Test discovery and transfer | Run the four experiments below on separate manifests. Register a versioned schema with recognizer, constructor, checker, counterexamples, dependencies and invalidation terms. Measure whether it enables a checked operation in a second import family. Disable the schema and repeat under the same budget. |
| 6. Scale by evidence depth | Start with one complete declaration, then a representative 500-source shard, accessible Aleph families and disjoint Math families as their roots become available. Reconcile tracked paths, blobs, modules, declarations and missing bytes. Count every declaration independently at inventoried, dependency-resolved, typed, recognized, verified, absorbed and reused depth. Record the denominator and remainder at each depth. |
| 7. Freeze for prospective intake | Before the next 20,000 files, freeze engine, schemas, root and split manifests, budgets, baselines and metrics. Rehearse interruption, rollback, no-op replay, renamed or changed dependencies and adding a root. Compare incremental output to a clean run. Score the new families before adaptation. Report verified reuse, false promotions, abstentions, misses, elapsed time, peak memory, persistent bytes and cost per checked reuse. |

The existing pilot in `ir_0.md` (historical IR notes; not in the current tree) reports 32 Aleph and seven Math files, 2,415 declarations and 29 candidate pairs. Twelve pairs were definitionally equal, one more logically equivalent, one separated by counterexample, and 15 remained unresolved. Seven of the twelve definitional equalities had different expression trees. Those are historical pilot measurements. The review's 190,791 tracked Math source paths at the reference revision are a tree count. Neither supplies a training-node count or an observed savings rate.

**Four discovery experiments.** A recovers known append and marked-partition results and checks a separator visible only after composition. B is guided Hadamard transfer. An independent entrant freezes symbolic derivation, competing candidates, all predicted fibres for moduli 2–12, revision and digest before any exhaustive comparison or access to the answer key. Compare fibres modulo relabelling and keep every surprise. **Provenance disclosure:** the authoring session opened the supplied oracle before a prediction freeze. It produced no predictions and did not execute the oracle. Exclude this session from blind discovery credit; give a fresh entrant only the public problem and inputs. C freezes a selection rule and search budget, mines an unnamed consumer, records a baseline miss and checked repair, and tests reuse on an independent family. D attacks the construction rule. For lawful answer sets `{p}, {p,q}, {q}`, the middle state may join either end; the two coarsenings are incomparable. For `{p,q}, {q,r}, {r,p}`, every pair admits a common answer and the triple admits none. Deterministic continuation equivalence and lawful selection have different hypotheses.

The proposed **Mathlib ablation suites** are a separate future benchmark: A for Galois and closure structures, B for the algebraic hierarchy, C for filters across domains and D for obstruction and refusal controls. Their labels are independent of the four discovery experiments. Pin the supplied root, align gold labels, specify observable traces and budget, audit leakage and count the shard before scoring. The resource estimates and pass bars in `ideas.md` (historical IR notes; not in the current tree) remain forecasts.

**Receipt for a substantive result.** Give the revision and environment, source declaration and typed demand, original report, separating inputs and continuation, replay command and exit, repair and old-report decoder, attempted erasures, remaining merges, second consumer, source remainder and measured cost. Distinguish PROVED, FINITELY CHECKED, MEASURED, CONJECTURED, REFUTED and OPEN. Distinguish verified transport from independent reconstruction by auditing transitive dependencies, and record axiom dependencies for Lean claims. At a checkpoint record the last completed shard, first open obligation and exact resume command.

**Surviving rule.** Keep exactly the distinctions that a permitted continuation can expose to a protected observation. This rule takes a carrier, contrast, comparison, permitted contexts and a demand as inputs. A witness can force a split once those terms exist. Choosing the terms, choosing among lawful repairs, and discovering a reusable encoding each need their own evidence.

**Present disposition: SLICE 0.** B1–B6 remain the design. The five-path boundary is the checked component witness. The source inventory and the four-file elaboration below are measurements on revision `079cb43ad88`. Ablation, harvest, the MDL scorer, `aleph_ir.detect`, `aleph_ir.verify`, and a full Mathlib build remain open.

#### Source inventory at 079cb43

The Lean sources are revision `079cb43ad88cc92920406835325faca42f83d7eb`. `fm/lean/Aleph` and `fm/lean/External` were clean at that revision. The parser under test is the uncommitted worktree edit of `omega_engine/alephir/aleph_ir/inventory.py`. The pinned toolchain string is `leanprover/lean4:v4.33.0`. No checked toolchain was supplied, and `compile_status` stays `not_attempted`. `classification = ok` means the file was read as Lean source. `src/alephir` was not changed. The scan databases were written outside the repository.

##### AIR-C07. Import lines and the Aleph source graph

**Statement** `[AIR-C07]` (**Measured**). On this parser, `import all Foo` stores the target `Foo` and the modifier `all`. A plain import of the same target keeps that modifier. `public` and `private` are modifiers and are not inputs to `dep-fp/v1`. A line that begins as an import and does not finish as module names plus an optional `--` comment adds one anomaly and no target. Import lines whose file is not `.lean` are side records. They leave the Lean graph.

**Holds On (Terms)** The module root for Aleph is `fm/lean`, so `Aleph/Foo.lean` is `Aleph.Foo`. `package` is not a name prefix. The fingerprint version string is `dep-fp/v1`. A complete certificate is empty unless `closure_status` is `complete`, and then it equals the fingerprint. Modifiers are stored on the record and compared by the resume key. They are not hashed into the fingerprint.

**Discharges / Extends** The Aleph inventory command was `python -m aleph_ir.inventory` on `fm/lean/Aleph` with `--module-root fm/lean`, `--revision 079cb43ad88cc92920406835325faca42f83d7eb`, `--package aleph`, and `--pinned-toolchain leanprover/lean4:v4.33.0`. It saw 920 files in 17.5 seconds: 910 Lean files classified `ok` and 10 non-Lean files classified `unsupported`.

| Aleph edge count | Pre-repair inventory | Repaired parser |
|---|---:|---:|
| Resolved | 1108 | 1108 |
| External | 404 | 403 |
| Unsupported, Lean-graph | 17 | 0 |
| Non-Lean origin | counted in the 17 | 17 |
| Unresolved edges | 421 | 403 |
| Unresolved module names | 287 | 278 |
| Complete certificates | 530 | 536 |
| Ambiguous, missing, duplicate identities | 0 | 0 |

The 17 non-Lean origin edges are the Python import lines in `0.8.3.5.1.CosmosLadderWitness.py`, `Education/build_aleph_dag.py`, `Education/validate_taxonomy.py`, and `check_import_boundary.py`. Their tokens are `collections`, `hashlib`, `json`, `os`, `re`, `subprocess`, `sys`, and `tomllib`. Those eight names, plus the prose token below, are the nine names that left the unresolved set.

`fm/lean/Aleph` contains no line of the form `import all`. Under `fm/lean/External`, 28,084 files were read as text. 127 Lean files contain 218 such lines. Each line contributes one target. The target roots are `CslibFrontier` 176, `CslibFrontierTests` 25, `Mathlib` 5, `Batteries` 4, `Init` 4, `Complexitylib` 2, and `Physlib` 2. No target remains the bare name `all`, and the text parse reported no anomaly. One recorded line is `import all CslibFrontier.Computability.Circuit.Encoding.Combinators` in `cslib-frontier-main/CslibFrontier/Computability/Circuit/Boolean/BatcherPayload.lean`. This text parse does not rebuild the External union graph. The pre-repair union counts remain the baseline for those 28,059 Lean files.

**Counterexamples / Excluded Scope**

countermodel: In `0.8.6.0.0.ProposalFidelityCore.lean` the prose line `import wiring is not yet verified (see RECEIPT lake fence).` was stored by the unanchored parser as the module `wiring`. The repaired parser records one anomaly and no target. That file, and the five Lean files whose only obstruction was this edge (`0.2.3.1.5.FutureFaithfulCompression.lean`, `0.8.6.0.1.ReentryScopeFuel.lean`, `0.8.6.0.2.DetectorCustody.lean`, `0.8.6.0.3.AuthorityFirewall.lean`, and `0.8.6.1.0.OperadicInterface.lean`), change from incomplete to complete. That is the whole of the 530 to 536 certificate change.

obstructs: A prose line that merely begins with the word `import` is still seen. `0.4.4.0.8.Breaking.lean` and `1.2.0.0.32.LocalStrategyCapacity.lean` each gain an anomaly from `import.` and `import,`. Their target lists and closure status stay as they were. Block comments are not skipped. The 218 `import all` lines are not yet edges in a rebuilt External inventory, so they do not change the pre-repair union totals. The 99 files under `Aleph/AlephExternal` were not edited, and this scan does not decide whether their module identity is `AlephExternal` or `Aleph.AlephExternal`.

**Lean / Rust / Receipt Pointers** No `lake` build and no change to `src/alephir`. From `omega_engine/alephir`, `py -3.12 -m unittest` on the inventory, fingerprint, contract, production, and remediation modules ran 145 tests. The inventory modules passed. Two failures are outside this parser: `test_remediation_slice_b` compares a `Path` string that uses a backslash on Windows, and a local Lean environment digest left `Init` unresolved.

##### AIR-C08. Smallest complete source closures

**Statement** `[AIR-C08]` (**Measured**). Among complete certificates, rank by closure size, then by the number of direct edges, then by path. Drop a closure that contains `Aleph.AlephExternal` or an unresolved edge whose root is `Mathlib`, `Batteries`, `Init`, `Std`, or `Lean`. The minimum may be a file that imports nothing. The minimum among closures with at least one edge is the first pair that carries a dependency.

**Holds On (Terms)** A closure is eligible only when `closure_status` is `complete` and the certificate equals the stored `dep-fp/v1` digest. The digest was recomputed from the stored source hashes and the resolved import names, with modifiers left out. Both selected pairs matched that recomputation. The bignum module root is the checkout directory `fm/lean/External/bignum-main`.

**Discharges / Extends** The Aleph filter removed 0 of the 536 certificates. The bignum filter removed 0 of the 16. The bignum inventory saw 42 files in 0.8 seconds: 41 Lean files classified `ok`, one non-Lean file, 69 resolved edges, one external edge, and 16 complete certificates, the same certificate count as the pre-repair bignum inventory. The external edge is `Bignum/Memory/Lemmas.lean` importing `Batteries.Data.Nat`. That file stays incomplete.

| Tree | Role | Path | Closure |
|---|---|---|---|
| Aleph | Minimum, no edge | `0.0.0.0.0.Mark.lean` | `Aleph.«0.0.0.0.0.Mark»`, digest `100736afae05a6db5e5a4e7af7c5f6f4da1ceb2d0373f0a2e2e358c3510856d3` |
| Aleph | Minimum with an edge | `0.0.0.0.1.Relation.lean` | imports `Aleph.«0.0.0.0.0.Mark»`, digest `f9f7789b7be482164de282f67e73c2a70a58d732d9aede41206d982bd31d5957` |
| bignum | Minimum, no edge | `Bignum/BitVec/Basic.lean` | `Bignum.BitVec.Basic`, digest `9d85d3a446171f42ccafdd3114860fcd8ebbb178a35fccdcb33901a1fe3b0c11` |
| bignum | Minimum with an edge | `Bignum/BitVec/Lemmas.lean` | `public import Bignum.BitVec.Basic`, digest `c8284472db051b059e258c34790bf9905fda7123db2068c861b2a3edb1dd69cd` |

The `public` modifier on `Bignum.BitVec.Lemmas` is stored. The matching recomputation does not hash it.

**Counterexamples / Excluded Scope**

countermodel: `0.0.0.0.0.Mark.lean` and `Bignum/BitVec/Basic.lean` are complete because they import nothing. A size-1 closure does not exhibit a dependency.

obstructs: These four digests are source fingerprints. They obstruct a compression claim and a claim that the External union or the Math corpus has been rebuilt. Their elaboration is AIR-C09. `Aleph.AlephExternal` did not occur in any complete Aleph closure selected here; that absence does not name the package.

**Lean / Rust / Receipt Pointers** Same inventory commands as AIR-C07, plus the bignum checkout scanned with its own directory as module root. Detect and verify were not run. Elaboration of these two pairs is AIR-C09.

##### AIR-C09. Elaboration of the two size-2 pairs

**Statement** `[AIR-C09]` (**Finitely checked**). The four files of the two size-2 closures elaborate with Lean 4.33.0, commit `d8b18978322de05a8f3dba51ef03cf5461676c17`, `x86_64-w64-windows-gnu`. Each `lean -o` exit code was 0. A second run elaborated `0.0.0.0.1.Relation.lean` with `Mark.olean` on `LEAN_PATH` and no `Mark.lean` in the source tree, and elaborated `Bignum/BitVec/Lemmas.lean` with `Basic.olean` on `LEAN_PATH` and no `Basic.lean` in the source tree. Both second runs exited 0.

**Holds On (Terms)** The sources are revision `079cb43ad88cc92920406835325faca42f83d7eb`. The binary was `leanprover/lean4:v4.33.0`. The command was the `lean` executable with `-o`. `lake` was not invoked, and the Eschaton package was not configured. `LEAN_PATH` for each pair was only that pair's output directory. Aleph's first working directory was `fm/lean`. bignum's first working directory was `fm/lean/External/bignum-main`. The `.olean` files were written under the temporary directory `aleph_ir_elab_079cb43`, outside the repository.

**Discharges / Extends**

| File | Bytes | SHA-256 |
|---|---:|---|
| `Aleph/0.0.0.0.0.Mark.olean` | 39936 | `be184e1e713dc41f4be2e8875c568bfca0e2941f2c386cdbfe030f6118ef03b5` |
| `Aleph/0.0.0.0.1.Relation.olean` | 195808 | `89def8d21930a0262567121ebd9c72dec018f82180c122b9036d7645b4d9ff39` |
| `Bignum/BitVec/Basic.olean` | 34232 | `c59159a0a6ce6714f967f6b83f74cedaaac569eefc22aa1475684619f3ed58de` |
| `Bignum/BitVec/Lemmas.olean` | 86672 | `68a5591d95ca265d5114e9cd53a37ab36d199e7e7695190d839af61cad1575df` |

`#print axioms` is in the two Aleph sources. The seven printed theorems in `0.0.0.0.0.Mark.lean`, covering `Aleph.Mark` and `Aleph.EmptyCarrier`, depend on no axioms. Twenty-three of the twenty-four printed theorems in `0.0.0.0.1.Relation.lean` depend on no axioms. `Aleph.Relation.finite_nested_attains_infCriterion` depends on `propext`, `Classical.choice`, and `Quot.sound`. Its proof uses `classical` and `Classical.byContradiction`.

The bignum sources do not print axioms. A checker outside the repository imported both elaborated modules and printed these fourteen declarations. `propext` alone: `BitVec.toBitString`, `BitVec.extractLsb'Alt`, `BitVec.overwriteLsb'Alt`, `BitVec.ofNat_mod_cancel`, `BitVec.ofNat_mod_cancel_of_ge`. `propext` and `Quot.sound`: `BitVec.setLsb`, `BitVec.overwriteLsb'`, `BitVec.toNat_lt_twoPow_length`, `BitVec.add_ofNat_ne_self`, `BitVec.toNat_add_mod_shift`. `propext`, `Classical.choice`, and `Quot.sound`: `BitVec.setLsb_getLsb`, `BitVec.overwriteLsb'_extractLsb'_low`, `BitVec.overwriteLsb'_extractLsb'_mid`, `BitVec.overwriteLsb'_extractLsb'_high`.

No printed declaration depends on an axiom outside `{propext, Classical.choice, Quot.sound}`. The four sources contain no `sorry`, no `admit`, and no `axiom`.

**Counterexamples / Excluded Scope**

countermodel: `finite_nested_attains_infCriterion` elaborates, and its axiom set is the standard three. The other twenty-three printed Relation theorems depend on no axioms.

obstructs: These four `.olean` files obstruct a claim about the other Aleph Lean files, the other bignum files, External, or `fm/lean/Math`. `aleph_ir.detect` and `aleph_ir.verify` were not run. The inventory `compile_status` column was not rewritten. This is not a compression.

**Lean / Rust / Receipt Pointers** Direct `lean -o` on the four paths named in AIR-C08. The bignum axiom checker was `axiom_check.lean` in the same temporary directory. `src/alephir` was not changed. No repository Lean file was edited.

## Part IV. Recovery, construction and stable use

**Question.** If a report retains every answer we currently ask for, can we build the requested term and use the report after an operation?

**Terms.** Fix a domain, tests, protected answers, permitted operations and permitted extensions. Count realized report values when comparing report sizes. Count added generators separately.

**Result.** These are three distinct checks. For instance, on three coordinates the doubled basis recovers numerical profiles but cannot generate the middle unit vector with constants, addition and multiplication. On component paths, the same printed name can have two different printed parents. A successful repair needs a term in the specified language or a permitted extension together with its witness.

**Evidence.** [Core](../../fm/lean/Aleph/Core/1.0.Core.lean) covers report kernels and unary words. [Aleph](../../fm/lean/Aleph/Core/1.1.Aleph.lean) covers future agreement, parity, capped construction, chains and enumeration. [Consolidation](../../fm/lean/Aleph/Core/1.4.Consolidation.lean) supplies the remaining proofs and the tests below. [AlephCore.lean](../../fm/lean/Aleph/Core.lean) imports them and requests the axiom dependencies. The original [replay record](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/README.md) applies to the six standalone sources. The combined build was verified 2026-12-17 on a local mirror of the package (see Differential audit); repo CI replay remains separate.

**Limit.** Proof sketches below retain the source identifiers. Only named Lean declarations specify the formal scope. A finite replay checks its listed inputs. It does not prove an enumeration formula for all sizes or derive a carrier from One.

### What the additional proofs cover

|Source|Result and boundary|
|---|---|
|007 and 010|In `AlephCore.Kernel`, `twoReports` rules out a decoder on a colliding pair, `joint` characterizes retention of a pair, and `realized` gives a unique answer on each occupied fiber. The old `collapse`, `total` and `binary` appear as `ek_collapse`, `total_factorization` and `binary_retains_iff_injective`.|
|011 and 012|`Chains.monotone` and `broken` together refute transitivity of projected edges even for a monotone rank. `Algebra.emptyFailure` rules out the target (1,2) with an empty original test family under Boolean protection.|
|013 and 006|`AlephCore.Dual.Words` gives the split-map normal form. `Aleph.Finite.replay` checks the table and partition counts and cross-multiplies both staircase identities for sizes 1 through 8.|
|R04 and G2|`finiteUse` extracts the existence of a finite generator list. `jointPool` applies saturation to the intersection of Boolean recovery and a supplied second predicate. It does not compute a bound for preimages of capped generators. `avoid` treats forbidden targets alone.|
|R05, R07, U03, Q10|`binaryLoss` excludes a two-label code for three distinguishable answers. `modFourObstruction` isolates the doubling contradiction. `rayCover` and `noInvariantMap` supply the two-ray witness. `badLaw` and `badEK` separate monotonicity from the EK inequality.|
|G3 and T03|The five [component paths](../../fm/lean/Aleph/Core/1.3.ComponentBoundary.lean) have four displays. `displayAgrees` checks dot joining and `parentAgrees` checks deletion of the last component. Given equal displays, agreement on **any one** of parent display, length or optional last component forces equality by `distinctions`. Hence `parentStable` forces every stable refinement to be discrete.|

For G1, an existing report may have room for a distinction without permission to add a new operation. The [discussion of certification](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/gemini_002.md) supplies a related question. If two cases share a certificate and differ on permission, any function of the certificate alone still merges them (`receiptLimit`, `certificateGap`). If permission is itself reported, the identity decoder works. This conditional result gives no general conclusion about intelligent agents, recursive improvement or physical containment.

### Reading the claims

A01 and A02 refer to the supplied host and library in Parts I and II. The following arguments concern those supplied objects. “Proof” denotes a mathematical argument. “Source Lean” identifies a result in the original standalone check record.

#### Recovery

**D01 Proof** (ANA-668 C03–05). For functions p,q on X, q decodes on im p iff ker p ⊆ ker q. Necessity is substitution, sufficiency assigns the unique answer on each realized fiber. In classical sets a total decoder additionally needs surjectivity or an inhabited answer type (use a default, or evaluate an existing decoder off-image). Empty → Unit with answer Empty separates them. Uniqueness: factorization determines a decoder exactly on `im p`; off-image it is arbitrary subject to the answer type, so (given existence) the total decoder is unique iff `p` is surjective or the answer type is a subsingleton — e.g. constant `true : Unit → Bool` with answer `Unit` has a unique total decoder although `false` is unrealized. Five levels stay distinct: (1) kernel inclusion / fiber constancy, (2) realized-image decoder (existence equivalent to (1), but a function on the quotient, unique outright), (3) total decoder on all reports, (4) admitted decoder (a total decoder a stated policy accepts), (5) reconstruction/lift (recovering source or literals, e.g. a section — strictly more than answering one demand). Separations: (2)≠(3) by Empty→Unit/Empty, (3)≠(4) and (4)≠unique by policy countermodels (DA-03), (3)≠(5) since answering a demand need not recover the source. The joint report has the greatest kernel retaining both. [LaterDemand](../../fm/lean/Aleph/Core/1.0.Core.lean) treats finite codes and Boolean demands. Every such demand factors exactly for injective codes, since a singleton indicator exposes any collision. For finite nonempty X, supplementing p to recover x needs exactly max fiber size many auxiliary labels among fixed-alphabet side channels, by injectivity per fiber and reuse across fibers.

**D02 Proof** (CMP-008, [criterion and mergeFeasible](../../fm/lean/Aleph/Core/1.1.Aleph.lean) for totalized steps). For deterministic partial actions with visible failure, extend by an absorbing failure with a distinct label. Intersect kernels of all protected readouts after all words including empty — an intersection over observations, i.e. the kernel of the future-profile map, not an intersection over candidate stable equivalences, which would give the finest rather than the greatest relation (see the finite-future-kernels section and `AlephCore.Future.futureReport_greatest_five`). Prefixing gives stability. Induction puts every stable refinement inside this relation. On finite X split first by outputs then successor blocks until stationary. Each strict round adds a block, and induction identifies round k with words through length k. The limit is independent of splitting order if every outstanding split is eventually made. Required mergers must lie inside the limit and a cap on realized labels must cover its index. These conditions suffice when arbitrary class coding is allowed. The five [IR paths](../../fm/lean/Aleph/Core/1.3.ComponentBoundary.lean) have four displays and five stable classes. Parent distinguishes [A,"B.C"] from [A,B,C]. No claim about all resolvers.

**D03 Proof.** For finite moves preserving evaluation, the invariant distinguishes undirected components iff the number of realized outputs equals the component count (surjection of finite sets). Linear evaluation modulo translations by im d needs kernel exactly im d, equivalently vanishing there and rank equal to codimension. Neither test chooses an equivariant representative or proves directed termination. A stable report admits a quotient action by applying each update to any representative. Agreement of raw reports alone fails this check.

**A03 Proof on supplied Boolean operations.** XOR and constants stay affine by substitution, missing AND by its odd truth-table parity. NAND with reuse gives negation, conjunction and then disjunctive truth tables (supply constants also at arity zero). This concerns finite functions. A finite deterministic state set repeats or stops within its size on a fixed autonomous run. Unbounded storage, scheduling and interpretation remain separate terms.

#### Scope and tests

**I01 Source Lean** for the Boolean implication equivalence in [sharing](../../fm/lean/Aleph/Core/1.0.Core.lean). For symmetric irreflexive Boolean apartness on slots the false edges give a partition iff apartness is cotransitive. Reflexivity and symmetry are immediate, transitivity is the checked equivalence. One edge on three slots fails. Conversely complement any partition. Class minima give unique codes on ordered finite slots (regressive idempotent functions have their fixed value least in each fiber). A distinction on *values* supplies none of these slot data.

**I02 Proof.** On finite domains let w(j) count private extensions satisfying a conjunction at boundary assignment j. Disjoint private scopes give a Cartesian product on joining at fixed j, hence multiplication. Hiding sums. Induction gives substitutivity for these contexts. Renaming private ports is harmless. For even ternary parity T, T(a,b,t) and T(c,d,u) determine t,u uniquely. Requiring t=u, leaving them independent or demanding inequality gives even, arbitrary or odd quadruples (8,16,8). Every proper projection of even parity is full. Replacing sharing by an equality atom still shares slots with that atom. Reopening a hidden bit distinguishes pins 0 and 1 of equal closed count. A free bit doubles counts while preserving support.

**I03 Proof.** For finite coordinates J, weights and arbitrary profiles in ℕ^J including zero, read N_w(f)=w·f or B_w(f)=[w·f>0]. For finite tests A, N_r decodes exactly for r in rational row span. Outside it choose a separating null vector by elimination, clear denominators and split signs to get two profiles. B_r decodes exactly when supp r is a union of generator supports (empty union allowed). Otherwise add to the complement of supp r a point missed by every contained generator. Old tests agree and r separates. Thus RREF with ordered columns and union closure classify the respective kernels. For relabeling use the row projector Bᵀ(BBᵀ)⁻¹B for independent rows B over ℚ, zero for rank zero. It acts identically on the row space and kills its orthogonal complement. Supports may require exponentially many masks.

**I04 Proof.** For Boolean conjunctive tests with fresh existential bits, affine constraints give zero or a common power of two extensions by translating the homogeneous kernel. Equality and disequality test precisely complement-pair sums or hits, since a signed star isolates each pair. A cycle is feasible iff its edge XOR vanishes, by propagation along a tree. T alone permits only supports containing zero and tests each subspace {0,x} by tying active bits and pinning the rest. The zero singleton and these tests recover counts, while presence of zero collapses all such input supports for B and otherwise B recovers support. Adding disequality pins one and isolates every singleton. Distinct-slot equality uses T(abu),T(auv),T(buv), forcing a=b=v and u=0. Pin zero by all four triples on four bits (subtract equations then use odd arity). These gadgets minimize hidden bits and clauses for exact multiplicity one with those visible bits alone. Three total bits give only one independent triple, fewer give none, and the required ranks on m bits are m−1 and m respectively. Binary Boolean conjunctions with auxiliaries preserve majority (each pair of majority coordinates occurs together in some row), unlike T on 000,110,101. A larger auxiliary alphabet can encode a satisfying tuple with binary projection constraints.

**I05 Proof.** OR(x,h) gives (1,2), implication x→h gives (2,1). Tensor either with the empty test (1,1) independently per bit. Determinant ±1 per factor recovers every count. For OR with loops, existence detects the downward closure of the input support by positive pins and monotonicity. Without loops any input hitting weight ≥ n−1 passes every conjunction (set private bits high). Else test the upward cone of x by all edges touching a one of x. Missing such a one forces every other bit high. For implication either constant assignment passes every test. Otherwise isolate a mixed x up to the constants by equating each block and ordering zero-block below one-block. These describe exact B kernels, including empty support.

#### Construction

**I06 Proof.** Let S(A) use 0,1,+ and pointwise product. For target r, truncate coordinate i at rᵢ+1. Truncation respects both operations with saturated arithmetic, including overflow times zero. The target fiber is singleton. Close the generator images and constants under both operations in at most ∏(rᵢ+2) states. Every inserted state has a term by induction and every term appears by closure. Mutual generator membership decides equality. This decision need not give a shortest term or a unique syntax. Supports of S form the bounded union/intersection lattice. Its rational span consists of functions constant on equal generator columns, by multiplying affine factors separating one column from each rival and scaling.

**I07 Source Lean** ([collapseCriterion](../../fm/lean/Aleph/Core/1.1.Aleph.lean), C14, under the stated adjoining law). For a fixed readout, recovered tests Rec(A) are all tests constant on answer fibers. Equality of kernels and equality of generated closures define the same comparison on all finite families iff Rec(A)=S(A) for each. The law says adjoining a test preserves closure iff it was constructible. [Both implications can fail](#two-independent-losses). Keep both invariants.

**I08 Proof.** With subtraction, any finite homomorphic image of an infinite additive group identifies a nonzero difference with zero and so isolates no target. In ℤ^J instead take the integer lattice of 1 and generators, repeatedly adding products of basis rows and reducing to Hermite form. Bilinearity proves closure at stationarity, and subgroups of finite-rank free abelian groups are finitely generated (project to one coordinate and induct on the kernel), so the union has generators at a finite stage. Smith coordinates separate a nonmember by a violated divisor or reduction modulo an integer larger than a nonzero free coordinate.

### What the finite chains actually classify

**Q01 Terms.** Levels 0…n, n≥1, I=1. A lawful table L is zero below the diagonal, positive ≤n elsewhere and monotone on intervals U ordered by containment. This is exactly the level requirement for Hom(a,b) ≅ Hom(I,L(a,b)) in the chain with two additive mod-two arrows on each comparable pair. Send a pair of arrows to their sum, use identity on phase labels for the Hom bijection. Associativity and naturality reduce to addition. One may duplicate objects by a tag z with the same arrows. These are extra terms. Unit means L(1,b)=b. Base means L(a,b)≤max(1,b). EK here means **only** the inequality L(u,v)≤L(L(x,u),L(x,v)) for all triples.

**Q02 Proof.** For a family of tables take the common equality kernel of their outputs on U. Order its classes by **reachability** of containment edges. Every coordinate is monotone along paths, so a cycle forces coordinatewise equality. This is the least order making the projection monotone. Every monotone map constant on classes descends uniquely by evaluation. For arbitrary proposed partitions acyclicity between distinct classes is necessary and sufficient for exact scalar monotone coding. Topologically sort and assign increasing positive ranks. For U_n embedded in U_M extend by the maximum of 1 and all assigned ranks on contained old intervals. Thus the least M among enlarged chains retaining levels and coding exactly this kernel is max(n,number of classes). Distinct classes need distinct labels. An increasing injection into a chain need not reflect order.

**Q03 Proof.** [commonKernel](../../fm/lean/Aleph/Core/1.1.Aleph.lean) checks the joint equality for every n≥1. Take B_n of all base, unit tables without EK. Its quotient map is
q(a,b)=[max(1,a),max(1,b)].
The two separating tables are right endpoint and interval length, extended by zero. Thus two tables suffice and for n≥2 one cannot, since N=n(n+1)/2>n. Representatives with positive endpoints give exactly the interval containment order. Hull is join, singletons are minimal, disjoint intervals have no meet. A scalar realization at M=N on the old domain is precisely a linear extension by ranks. Counts concern restrictions, with no uniqueness asserted for arbitrary tails.

**Q04 Proof.** Write K=[1,1], C_b=[1,b]. Base or unit prevents exact scalar coding for n≥2. If K has rank 1 and C_b≤b, the b intervals ending at b≥2 need b distinct labels excluding 1 and at most b. Base forces both hypotheses, as does unit. EK also prevents coding even without either. Capacity gives M≥3. At (x,u,v)=(3,1,2) both inner values are zero so C₂≤K, while monotonicity and q give K<C₂. [ek_collapse](../../fm/lean/Aleph/Core/1.0.Core.lean) checks the local antisymmetry argument. This is specific to the demanded classes.

**Q05 Proof.** Without a ceiling across old levels, append intervals ending at b by decreasing left endpoint for successive b. This gives a K-first family with consistent ranks on old U_n. Requiring agreement on **all** U_N of the old enlarged carrier fails already at the next level for n≥2. The next interval [1,n+1] contains every old interval, so requires a rank >N even though n+1≤N.

**Q06 Proof.** For unit EK tables on 0…n, all entries with b<n are ≤a=L(0,0) by x=n. Hence the first row is constant a until its final n, with a∈{n−1,n} by unit (n=1 gives 1). An extension requires a=n by applying the bound one level higher. Conversely append a column of n+1 and zeros below. New triples with v=n+1 have target n+1, with x=n+1 and old v target n, and u>v is trivial. Uniqueness follows at the new top m from EK(m,1,m), forcing L(m,m)=m since the old first row is ≤m−1. Monotonicity fills that column. Conversely a lower table restricts to an upper one by the bound and the identical argument at m (first row below m equals m−1). No three successive compatible tables exist. With base but no unit only all ones above and on diagonal, or replacing the last column by n, survive. The bound gives ones before n. If L(0,n)>1 apply EK(n,0,n) to force L(n,n)=n, then monotonicity. Both pass by splitting v<n and v=n. Only all ones persists indefinitely.

#### Exact enumeration

**Q07 Proof.** Send [a,b] to cell (a,n+1−b). This reverses order into the staircase λ=(n,n−1,…,1) with coordinate order. Reverse each extension. For any partition λ padded to n rows, write xᵢ=λᵢ+n−i and m=Σλᵢ. The count is

$$F(λ)=m!\,\frac{\prod_{i<j}(x_i-x_j)}{\prod_i x_i!}.$$

Here is a proof independent of fitting initial values. At zero the Vandermonde cancels the denominator. Removing a corner in row i multiplies F by $x_i\prod_{j\ne i}(x_i-1-x_j)/(m\prod_{j\ne i}(x_i-x_j))$. Invalid rows contribute zero. For P(t)=∏(t−xᵢ), these ratios times −m are the residues of tP(t−1)/P(t) at xᵢ. Their sum is the coefficient of 1/t at infinity by partial fractions, namely $\binom n2-\sum x_i=-m$ by multiplying the factors $1-1/(t-x_i)$. Thus F satisfies the last-cell recurrence. Substituting the descending odds and cancelling gives

$$e_n=N!/\prod_{j=1}^n(2j-1)^{n+1-j},\qquad
e_{K,n}=\frac{e_n}{N}\prod_{j=1}^{n-1}\frac{2j+1}{2j}.$$

The second expression removes the top-row corner last in the reversed order. At n=5 the pair is **292864, 48048**. Ideal enumeration through n=8 is in [Aleph.Finite](../../fm/lean/Aleph/Core/1.1.Aleph.lean).

**Q08 Proof on fixed sum action and skeletal levels.** Every natural choice of the naming bijection on nonempty Hom sets differs by a single flip. Naturality for zero-phase arrows expanding each interval to the full one forces the same flip everywhere. The constant phase-one natural automorphism exchanges the two. To compose the names as actual endomorphisms first require L(I,I)=I (or specify transport). In a minimal skeletal coding this requires K first. Only the unflipped map preserves identity and addition. For e extensions, k K-first, the four rules allow respectively any flip, correct flip when defined, defined only, defined and correct. Raw counts are (2e,2e−k,2k,k). Identifying flips only off K-first gives (e+k,e,2k,k). Allowing all flips makes the second and fourth predicates fail invariance, with saturations first and third. None of this classifies arbitrary arrow actions.

### Two independent losses

**R01 Counterexample.** It is false that either comparison determines the other. The basis U=(100,010,001) and its double V separate all numerical profiles and all supports under B. Yet every V-term has uniform coordinate parity, excluding 010. Conversely uniform parity suffices by subtracting a common 1 externally if odd and adding doubled generators. For A={110,101} multiplication gives 100, so adjoining it changes no term closure but separates 100 and 011 on both readouts. S(A) consists exactly of (a,b,c) with a≥max(b,c), using min(b,c) copies of 111, the excess via 110 or 101 and padding via 100. A raw count is a sum of products, so multiplying two answers introduces cross terms.

**R02 Counterexample.** It is false that support lattice membership alone suffices in Gemini E2 (lines 1848–1860). For A empty, J of size two, r=(1,2), full support belongs by the free unit. No nonzero test can be adjoined without separating zero from some profile. Constant terms cannot realize r. One coordinate cannot fail since all naturals are constants. A nonempty example is A={100}, r=112.

**R03 Source Lean** ([repair](../../fm/lean/Aleph/Core/1.1.Aleph.lean), corrected criterion). Allow any finite nonnegative integer generator extension preserving B on all profiles. Let H be the union/intersection closure of the original supports including ∅ but **without adjoining J**. Then r becomes constructible iff some integer 0≤c≤min r satisfies supp(r−c·1)∈H (empty coordinates trivial). Lean proves the equivalent offset form c≤r with {i : c<rᵢ} a nonempty finite meet of unions. Each term uses finitely many added generators.

**R04 Proof.** Under N protection replace the generator pool by all nonnegative integer points of the rational span. Under both protections also require each added support in the original union closure. Necessity is I03 and sufficiency follows because a term uses finitely many generators. This gives a finite decision even for both. For each capped vector from I06 and eligible support, require exact small coordinates, lower bounds at overflow, prescribed zeros and the integer equations cutting out the span. Feasibility is an existential Presburger problem. T01 asks for explicit bounds. For a finite forbidden set F alone, a safe generating extension exists iff S(A∪{r}) avoids F by inclusion. Combining the protections requires the **same** extension.

**R05 Counterexample.** It is false that carrier size determines available repair. For p=0001,q=0110, three answer pairs suffice on four cases, but no binary report works. Pairing can be available or forbidden on the same data. For p constant on three states and T=(0,2,2), the partition 01|2 refines the observational quotient but fails stability. A restriction to two states cannot witness this intermediate-partition failure. Requiring all binary demands makes compression impossible by D01. Distinguish proved exhaustion, refusal of permission and a search timeout.

### Coefficients matter

**R06 Proof.** In a complex starting in degree zero, a closed r is repairable by an old primitive iff [r]=0 in H¹. Over a field, outside the image extend an image basis by r to obtain an annihilator evaluating to 1 on r. Over ℤ/p², maps to prime fields miss the nonzero multiple p, whereas sending 1 to 1/p² mod ℤ detects it. Integral involutions swapping basis vectors and diag(1,−1) differ mod 2 but are conjugate after inverting 2 using the sum and difference basis.

**R07 Proof.** Killing a nonzero class rules out injectivity on H¹. For extension of C⁰ alone by a free generator e with de=r, new kernel modulo old kernel is the annihilator of [r] by projection to the e coefficient. For multiplication by 2 over ℤ and r=1 this adds ℤ. Over a principal ideal domain with annihilator (m) nonzero choose da=mr and impose me=a. Old C⁰ embeds since tm=0 implies t=0. Every new cycle has e coefficient divisible by m and reduces to an old cycle. Thus H⁰ survives and H¹ loses exactly the cyclic submodule. Over ℤ/4 with the same differential, preserving H⁰ in an injective extension forces 2e−1 to be old 0 or 2. Doubling gives old 2=0, impossible. This example does not classify all coefficient rings.

### Unary words and witnesses

**U01 Proof.** See [allModels, infiniteOrbit and noPair](../../fm/lean/Aleph/Core/1.0.Core.lean). Supply a≠b, unary L,F and FL=id on a common carrier. Both identity and simultaneous swap on two points preserve the distinction. These exhaust the two-point cases since L is injective. Infinitude needs more, e.g. a outside im L gives distinct iterates by cancellation. FL→empty shortens and has no self-overlap, so disjoint deletions commute and induction gives unique words LᵐFⁿ. Composition cancels min(n,p) in LᵐFⁿLᵖFᑫ. With both inverse laws the normal form is integer displacement. Without equations use raw words. Evaluation gives the unique homomorphism from the indicated free syntax, with apartness generated only as required. An equation in a chosen model may identify distinct words. Structural induction gives at most one dependent variable per term, excluding injective pairing on nontrivial carriers.

**U02 Counterexample.** It is false that the free pointed algebra always has a coarsest distinction-preserving quotient. Identity merges a with La, swap merges La with b, joint coarsening loses the witness. Non-apartness needs I01. In contrast D02 fixes observations. For split maps between sorts, any extra point y outside im L collides with LFy under F. A one-point base and two-point total space suffice. Injective F forces LF=id. If outputs are instead nonempty subsets of k labels, at most 2ᵏ−1 distinguishable states fit, attained by all subsets except empty. This changes observations.

**U03 Proof.** For the constant-zero endomap on two points cover by two disjoint ℕ rays advanced by successor, projecting each head to 1 and the rest to 0. Swapping rays has no fixed point. Any map from an initial nonempty surjective cover commuting with projection and update would equal its swap, impossible. A pointed version is a different category. For internal fresh injective witnesses of unordered unequal pairs among n≥2 points, n(n−1)/2≤n and freshness leaves n=3 with the third point forced. Directed pairs need n(n−1) slots and freshness rules out n=2 too. Finite binary trees with ordered pairing supply a countable model. Dropping injectivity and requiring symmetric recovery w(x,w(x,y))=y gives triples covering each pair exactly once, and conversely.

### Where the chain arguments break

**Q09 Counterexample.** [Projected edges](../../fm/lean/Aleph/Core/1.1.Aleph.lean) need not be transitive. On U₂ take 00→1, 11,01,22→2, 12→3, 02→4. This is monotone and extends to level 4 by Q02. The first two classes compare via 00⊂01 and the next two via 22⊂12, but 00 is outside 12. On U₁ only two strict comparisons into the same top exist, so no such three-class chain occurs. Three output levels cannot witness this failure since the largest value occurs at the full interval. For a same-carrier example take U₄ and assign 4 to every interval ending above 2. Unlike Q03, arbitrary families require reachability. Even convex blocks may cycle (two disjoint chains with reversed block colors). Exact tag classes at constant level colored 0,1,0 along a three-cell chain also cycle. Tag equality differs from isomorphism.

**Q10 Counterexample.** It is false that an arbitrary nontrivial kernel obstructs EK (Max 50 compression lemma). Q06's last-column example has two classes and passes EK. Conversely on 0,1,2 the table 222/011/001 gives a lawful naming bijection but fails EK at x=0,u=0,v=1 since 2>1. Actual arrows for the composable chain 0→0→1 exist. In the disconnected three-object groupoid with only phase endomorphisms name diagonal pairs at I and others at 0. Triple (I,0,v) needs 0→I, absent, though no corresponding composite exists. Actual composition, its transport through bijections and an internal operation at every triple have different types.

**Q11 Counterexample.** It is false that strict unit forces additive object tags. Use unit levels and choose tag z_B on every pair, independent of A, keeping sum on arrows. This is functorial and strict on I, yet disagrees for z_A=1. Constant shifts alone miss it. Isomorphic objects need equal levels. Composing I→L(I,I) with itself without an identification is **ILL-TYPED**. Even at equal levels a literal equality of tagged objects needs a convention. At n=2, e=2,k=1, Q08 gives pointed (3,2,2,1), differing from raw (4,3,2,1). Naming the identity breaks a symmetry. The bare inequality alone allows swapping labels. A weaker equivalence such as literal equality also preserves the strict predicate.

**Q12 Counterexample.** It is false that phase representability forces closed types. Any candidate terminal has two endomorphisms. A product of A,B tested from level zero would require four arrows instead of two. A thin chain loses the endomorphism witness. Finite sets with function sets give the naming bijection and products, without requiring compact duals (in a cartesian category a dual forces identity to factor through the terminal object by yanking). Conversely both triangle identities give inverse naming and evaluation by cancellation without a dagger. A one-object phase group with tensor addition is compact and has no terminal. A two-element endomorphism monoid need not be a group (idempotent zero). A countable finite syntax cannot distinctly name uncountably many complex rays. None of these arguments rules out arbitrary encodings or selects measurements.

**Q13 Open** for unrestricted co-Kleisli closure. The zero comonad gives singleton hom sets. Direct sums give products by pairing linear maps out of !C, but linearity of an exponential bijection is extra. Max 06 substitutes the dimension of the exponential at A=0 for the dimension at arbitrary A. Even the numerical recurrence admits exponential growth. The constant-positive-dimension subcase is impossible. Naturality makes the counit image invariant under all automorphisms, hence zero in dimension above the bound. Embeddings force it zero everywhere, violating the counit law. If !0=0, cartesian closure would make every Hom(A,B) singleton by testing at terminal zero.

**Q14 Counterexample.** It is false that an invariant always supplies a symmetric representative. On a binary four-cycle, vertex switches preserve parity and propagation along three edges connects any two equal-parity labelings. A rotation-fixed labeling is constant and hence even. The odd orbit has no such representative. Over rationals with fixed sum one, uniform quarters are rotation-fixed. The binary obstruction calls for a symmetry choice, not a particular data structure.

### Which finish line?

|Property sought|Domain, comparison and observations|Verdict|
|---|---|---|
|Syntax|Unary words modulo FL, compare by allowed equations|U01 gives terminating unique representatives. Extra equations change it|
|Semantics|All split algebras, equality under every interpretation|Free-word model distinguishes different normal words. One two-point model cannot|
|Observation|All nonnegative profiles, equal raw N or B answers|I03 exact for explicit finite A. Restricted profile sets may merge more|
|Representation|Reachable U classes, exact level equality|Q02 exact in an enlarged chain. Q04 rules out base plus faithfulness|
|Construction and decision|Finite generators, exact target equality under I06|Decidable independently of recovery. R01 separates both ways|
|Normalization|Moves modulo connectedness with evaluation visible|D03 tests separation. Q14 blocks equivariant section. A self-loop defeats termination even with singleton quotient|
|Composition|Finite words with failures visible|D02 necessary and sufficient. Q04 blocks a different internal composition requirement|
|Minimality|Retain demands among arbitrary finite reports, cost realized values|D02 index. U02 blocks an unrestricted least quotient. No byte optimum follows|
|Computational universality|Simulation of arbitrary unbounded programs with halting and output visible|No such simulation follows from A03. A closed fixed finite autonomous machine has bounded distinct states|
|Faithful translation|Source versus IR under a named family of contexts|Need preservation and reflection plus operational simulation when execution is claimed. Five paths establish only their fixture|

For the present experiments the required goals are explicit semantics, faithful relative observation and stability for promised uses. Add construction when promising synthesis, and decidability for an algorithm. A canonical section, universal machine and shortest code are separate demands. One's reading has no internal domain for these tests. Aleph needs a source-specific bridge for each claimed use.

### Source and open questions

The [review](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/001_review_and_disposition.md) and [126-row source map](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/005_provenance.tsv) preserve the earlier evidence. The [terms](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/RESEARCH_CONTRACT.md), [mathematical spine](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/000_mathematical_spine.md) and [counterexamples](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/002_obstructions.md) fix the original scope. The [twenty targets](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/003_frontier_dag.md) and [three assignments](https://github.com/dbccpage/omega_codex/blob/395c1de8d751958fd5c16469ba780f7f1ac3b0d3/experiments/900_one_aleph/004_next_three_prompts.md) record the research agenda at consolidation. T01 still needs explicit bounds on legal representatives and T02 still needs exhaustive ambient-size classifications. T03 above concerns only the five named paths.

## Differential audit (2026-12-17)

Independent review of Astra's reconstruction against nine supplied attachments
(Aleph.md, Aleph.patch = PR #1499, receipt/Replay, PFP016Audit, gemini,
gemini_alpha_ir, fugu, merged_aleph). Full ledger: `DIFFERENTIAL_AUDIT.md`.
New verified Lean (2026-12-17): historical `lean4/AlephCore/DifferentialAudit/` (retired 2026-12-27; canonical targets: `fm/lean/Aleph/Core/{1.5.FaithfulNormalization,3.0.RepairBoundaries,3.1.NormalFormCountermodels}.lean`, core-only, Lean 4.33.0,
no sorry/new axioms; imports the `One.Core`/`One.Aleph`/`AlephCore.Future`/
`AlephCore.LocalCuts` owners rather than duplicating them, and was imported by
historical `lean4/AlephCore.lean`, now `fm/lean/Aleph/Core.lean`). Final-repair receipt (2026-12-17, local mirror of the package with the
staged modules overlaid; not a repo CI run, not pushed): `lake build AlephCore`
exit 0 at pinned Lean 4.33.0 (12 linter warnings, 11 in `AlephCore/Future.lean`,
no errors), 139 `#print axioms` principals in `AlephCore.lean` depend only on
subsets of {propext, Classical.choice, Quot.sound}, no `sorryAx`. This
supersedes the earlier 132-principal receipt; the stale
`kernel_agreement` principal (theorem re-owned as
`kernel_retains_no_obstruction`) is repaired in the same pass. This also discharges
the pinned 4.33.0 replay for SG-AIR-01/02 (`AlephCore.IR.SymbolGame.*`, axiom-free);
SG-AIR-03 (ANA-051 `GrammarRewriting.lean`, outside this package) remains
4.35.0-only. Python: finite-model tests pass 8/8 (run directly; pytest not
installed in the checking environment); `docs/observation_construction.py`
is split from `docs/test_observation_construction.py` and its 9 tests
pass run directly (see ALEPH-C14). PR #1499 is already merged; the patch was
not re-applied. `experiments/alephir/` is absent from main `a66b2e00`, so its
receipt (pinned at PR #1499 head `5434b4cd`) is historical provenance, not
authority for current source.

The audit results sit on the spine stated at the front of this paper:

```text
Witnessed distinction (equal report, unequal demand)
  -> Demand fixed -> Kernel inclusion / joint refinement
  -> Stable future kernel N_T(q)   [label, report, refusal, exact cost]
  -> Normalization (finite bound d = |X| - |im q|; strict refinements,
  |   detection iterate, distinguishing length are distinct quantities)
  -> Separating continuation (shortest, minimality-certified;
  |   countdown sharpness at d, none at d-1;
  |   joint law N_T(jointList qs) = N_T(const) ∩ ⋂ N_T(q), empty family
  |   is the constant-demand kernel, not total)
  -> Admitted reconstruction (realized / total / admitted decoding are
  |   distinct levels; uniqueness holds on the realized image, off-image
  |   freedom is codomain-dependent — a subsingleton answer type makes a
  |   total decoder unique even with unrealized reports)
  -> Lift or typed refusal (repair / certified exhaustion relative to a
      declared algebra / refusal; zero budget is pending, not exhaustion;
      a receipt is never authority)
```

Two boundaries guard the ends of the chain. Beside lift/forget:
unrestricted rewriting reachability collapses — with removal and
identification admitted, any nonempty state reaches any nonempty state, so
no obstruction persists; persistence is bought by refusal/permission terms,
not by lift-and-forget alone, and colliding writing is not identification.
Beside normal-form existence: maximal is not greatest (incomparable maximal
separating congruences, DA-07), conditional uniqueness/routing (GBQNF/DHNF)
is not existence, and the gemini N1 RREF module neither elaborates on
4.33.0 (17 errors) nor excludes ragged matrices — certificate structure is
not an algorithm. A canonical kernel remains an observational quotient, not
a reconstruction: identical kernels coexist with different values,
operations, sum/product structure, literals, and authority. Physics
boundaries unchanged: CHSH ≤ 2 only under a positive joint law, PR box = 4,
no Tsirelson/Hilbert derivation without added Terms. Strongest results, and what they buy an IR below Lean: (1) unconditional
greatest stable kernel and heterogeneous joint law
(`AlephCore.Future.mergeable_greatest`, `futureReport_greatest_five`, `exists_coarsestWitness`,
`mergeable_hetFamily`) — a canonical quotient for a demand family with no
encoding into a common codomain; (2) shortest separating word with
minimality certificate and three distinct sharp quantities
(`extractSep_minimal`, `countdown_three_quantities`) — minimal witnesses,
with splitting steps, detection horizon, and distinguishing length not
conflated; (3) reachability collapse versus the weakest persistence
restriction (`unrestricted_reach_iff`, `weakest_restriction`,
`refusedReach_carries_apart`) — refusal terms are load-bearing and the
maximal permissive restriction is characterized, not guessed; (4) maximal
is not greatest and no equivariant representative exists
(`sep_no_common_upper_bound`, `maximal_vs_greatest_contract`, `no_largest`,
`no_natural_representative`) — canonicalization needs a stated demand and
family, it is not free; (5) certificate, admission, and authority are
separate layers (`verifyRREF_sound`, `admitted_id_iff_paid`,
`receipt_never_authority`) — a checker accepting a shape establishes neither
uniqueness, nor admission, nor authority. Open: repo CI replay of the
combined build (the receipt above is a local mirror; `pr-fast` failure from
stale `anomalon.omega_engine…pr_fast_gate` / `omega_engine/crates_rs` paths
is pre-existing and unrelated; verified only from workflow text in the
local mirror, absence on current main not re-verified), SG-AIR-03 pinned
replay, RREF uniqueness under the full contract — the truncated
row-space invariant is now proved (`spanW_rowEquivalent`); the exact
remaining obligation is the pure shape lemma
`RREFUniquenessObligation`, and checker completeness, certificate
existence and production remain separate unproved obligations —
fm/lean owner aliasing if that package becomes a dependency, the
11 `AlephCore/Future.lean` linter warnings,
per-mechanism sub-Mark independence models.

## Part V. Structural admission: what the historical systems became

The historical PREGEN, Genesis, MSS-N, and Eschaton material is not a
second foundation beside MinusOne, One, and Aleph, and it is not preserved
as one. What survives of it is mathematics, stated here in the current
architecture; the full disposition of the seventeen source files is in
`consolidation_ledger.md`. Two of its results were already the kernel
obstruction: forced separation and replay necessity are
`AlephCore.Kernel.O_blocks_factors` and `AlephCore.Kernel.Factors`. Most of the rest
was not in the Lean estate at all, and this part says so rather than
renaming it into existence.

An admission is not a level. The MSS-N enumeration (Levels 00–100) is
eliminated as structure and replaced by demand-relative admission: a node
with a kind, the demands it answers, and the admissions it presupposes
(`One.StructuralAdmission.Admission`), available when its presuppositions
are done (`Available`). Availability is not a total order
(`availability_not_total`): incomparable presuppositions give
incomparable admissions, and no global container or rank is imposed.
Thirty-eight historical levels introduce genuinely independent structure
and survive as candidate admission nodes; thirty-seven are compositions
or examples; the remainder was apparatus. None is formalized yet, and the
ledger lists them as OPEN rather than absorbed.

Admission kinds remain distinct because their contracts differ. Datum,
form, and instance add structure; a uniform rule is a derivability
disjunction; a requirement records a demand and supplies nothing
(`requirement_not_supply`). The five kinds therefore do not collapse into
`LawfulLift`, and their operational semantics are still unowned.

Absence of a witness is not a witnessed negative. That distinction, which
the historical material repeatedly paid for, is now a type
(`One.StructuralAdmission.Verdict`): `absent`, `witnessedNegative`, and
`witnessedPositive` are distinct by construction, and no constant report
can carry both. Mirror transport likewise needs a law, not a shared
report: channels agreeing on every report can disagree on the receipt
(`shared_report_not_transport`), so receipts travel only under an explicit
per-type transport law, which remains to be formalized.

Minimality is grammar- and cost-relative. The tied minima of the
historical material survive in that form only: under a declared cost both
responses can be minimal with no unique minimum
(`tied_minimum_not_unique`), and uniqueness appears when the grammar is
restricted (`minimum_unique_on_singleton_grammar`). The μ₁ tie and μ₂
uniqueness are not yet formalized and are not claimed here. Refinement and
quotient are different directions (`refinement_not_quotient`); the
estate's three Lift owners and five Forget notions are not yet unified,
and the historical normal-form names, whose bodies are absent, are not
identified with Aleph normal forms.

MinusOne eliminates the ambient carrier, primitive equality,
irreflexivity-as-axiom, symmetric apartness, the transition primitive, and
the primitive observation quotient. It does not eliminate its own
Tok/verdict/Glue duality, tier contracts, or replay/provenance, and it
currently has two owners in two islands with no import edge into the main
component. PreMark — `Read`/`Natural` beneath the mark — exists twice and
is named nowhere. Those merges are the next mathematical obligations, in
that order, before any historical source file is retired.

## Part VI: Pre-Genesis (ANA-000-PREGEN)

Historical source: `papers/pregen.md` (consolidated from `ANA-000-PREGEN`; original claim statuses preserved without promotion; `AuthorityEffect: None`).

### ANA-000: Pre-Genesis — The Admitted Mark, a Witnessed Relation, and an Open Semantic License

- **Level ID:** `ANA-000`
- **Status:** Active exposition of `fm/lean/Aleph`. `OWE-05` stays `OPEN`. The DK band stays short of `PORTED`. The G3 quotient and the unconditional `Genesis` intake stay unresolved.
- **Reading order:** [`ANA-001-SN`](#part-vii-sn-ana-001-sn) is the next paper. Reading order is not a proof dependency.
- **Canonical owner:** [`fm/lean/Aleph`](../../fm/lean/Aleph/README.md). This paper explains. It does not own a second engine.
- **Historical mirror:** [`fm/lean/Aleph/Core/0.1.PreGenesisBridge.lean`](../../fm/lean/Aleph/Core/0.1.PreGenesisBridge.lean) remains a historical Init-only reconstruction. Its proofs are not the active contract.
- **Holds On (Terms):** Host Lean (`Unit`, `Empty`, `List UInt8`, equality). Further terms are named where they are used.
- **AuthorityEffect:** None.

The register is [`../CANONICAL_ALEPH_ALIGNMENT.md`](../documentation/anomalon_cosmos/CANONICAL_ALEPH_ALIGNMENT.md) and [`../canonical_aleph_claim_crosswalk.tsv`](../documentation/anomalon_cosmos/canonical_aleph_claim_crosswalk.tsv).

[`ANA-000-CORE`](#part-i-core-boundary) reads the sentence "there is simply AlephCore." On its terms, that sentence does not yield a carrier, a numeral, a difference, a relation, a place, a time, or a speaker. Aleph's mark is a later setting of a host type to `Unit`, and that setting is not the saying. This paper does not import the rest of that argument.

| Entry | What it is here |
| --- | --- |
| One | Not a mathematical object |
| `<>` | The admitted host inscription |
| `Unit` | A supplied one-token presentation |
| `Empty` | A separately supplied empty carrier |
| `(C, S)` | A supplied comparison and criterion |
| Witnessed distinction | Further admitted relational evidence |

None of these is generated by the preceding entry. One is not `Unit`.

---

#### 1. The mark, then a relation

The admitted mark is the canonical presentation:

```lean
abbrev Presentation : Type := Unit
```

That declaration is `Aleph.Mark.Presentation`. The one element is `token`. `token_unique` says any two elements are equal. `no_two_cases` says the mark does not supply two distinct cases.

`Aleph.EmptyCarrier.Presentation` is `Empty`. It has no inhabitants. `presentation_not_empty_carrier` says the two types differ. Neither is derived from the other. This paper does not postulate an empty world before the mark. Lean's types, propositions, and equality are host commitments. The mark does not generate them.

A bare relation is `Aleph.Relation.On`. The trivial relation on the mark holds and does not witness two cases (`mark_no_witnessed`).

Comparison `C : X → X → R` and sameness `S : R → Prop` come after that. The teaching specialization `Aleph.Teaching.related` is `S(C(x, y))`. It does not replace `Aleph.Obstruction.O`, which still allows a report codomain and a need codomain in independent universes, or `Aleph.Obstruction.RelWitness`, which still takes one relation on each.

Sameness is not equality. `Aleph.Teaching.sameness_does_not_yield_equality` relates `false` and `true` through a constant comparison while `false ≠ true`. A quotient still needs the equivalence laws supplied to it. `ZeroEquivalence` is a separate module.

#### 2. Requirement A and Requirement B

**Requirement A.** A witnessed irreflexive relation: `R(a, b)` and `∀ x, ¬ R(x, x)`, hence `a ≠ b`. That does not give symmetry, transitivity, or an equivalence. `Anomalon.ANA000.boolDirectedWitness` is the directed pair on `Bool`. The endpoints differ. That fact is not a field called `UniqueFibers`.

**Requirement B.** `UniqueFibers` is a statement about a Boolean report:

```lean
def UniqueFibers {X : Type} (report : X → Bool) : Prop :=
  ∀ bit, ∃ endPoint, report endPoint = bit ∧ ∀ x, report x = bit → x = endPoint
```

It says each Boolean value has exactly one occupant. Boolean completeness is not part of primitive difference. `UniqueFibers` is stronger than Requirement A only after a relation is induced from the report. `Aleph.LicensedFrames.inducedRel`, mirrored by the historical bridge, is that relation: `report a = false` and `report b = true`. `inducedRel_irrefl` holds for every report, including a report that attains only one value. A witnessed pair needs both values attained. Unique fibers imply surjectivity, and surjectivity is what the witnessed pair uses. Uniqueness of the occupant is not required for the pair.

The three expenditures stay separate.

- Witnessed irreflexivity buys at least two distinct endpoints.
- Boolean report surjectivity buys both report values inhabited.
- `UniqueFibers` buys exactly one occupant of each report value.

`directed_witness_and_constant_report_are_different_contracts` records one directed witness whose endpoints differ, and, separately, that the constant-false report on `Bool` fails `UniqueFibers`. It does not say that every witnessed relation fails `UniqueFibers`. It does not say that every failure of `UniqueFibers` empties `inducedRel`.

The conditional bridge to `oneOcc` and `d2` is where Boolean completeness is spent: Requirement B under `Licensed`. `licensed_models_beginning_and_iso_oneOcc` takes `(hLic : Licensed frame rScope repScope report)`. `Licensed` is `receive frame = some .mark`, equal scopes, and `UniqueFibers`. The mark bytes do not generate that hypothesis.

#### 3. Obstruction, decoder, compression, repair

For reports and needs into a common codomain, `Aleph.Obstruction.O` is:

```lean
pi a = pi b ∧ need a ≠ need b
```

`O_blocks_factors` says such a pair blocks a factor `d` with `d (pi x) = need x` for every `x`. Absence of an `O` pair does not build that factor. `empty_source_no_pair` and `empty_source_no_factors` hold together on the empty source.

The obstruction formula does not name the decoder's domain. Three domains stay distinct.

`realized_fiber_decode_iff` is declared in [`fm/lean/Aleph/0.0.0.0.3.Obstruction.lean`](../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean). It says a decoder `RealizedReportFiber pi → Q` that recovers `need` at every source element exists if and only if `pi a = pi b` implies `need a = need b`. [`fm/lean/Aleph/0.2.1.3.2.ImageFactorBridge.lean`](../../fm/lean/Aleph/0.2.1.3.2.ImageFactorBridge.lean) uses that theorem. It does not redeclare it.

`subtype_decoder_of_section`, in that bridge file, gives a decoder on `SubtypeImage pi` from the same fiber constancy once a section of the subtype is supplied. `subtype_decoder_iff_fiber_constant` is the biconditional with fiber constancy. Its forward half uses no choice. Its reverse uses `Classical.choose`. Its comment says this is not a total decoder on the report codomain.

`factor_implies_constant_not_converse` says fiber constancy of `emptyReport` and `emptyAnswer` holds, and `Factors emptyReport emptyAnswer` does not. `emptyReport` lands in `Unit`. `emptyAnswer` is the identity on the empty carrier. `empty_source_two_encodings` says that empty source has no `O` pair and no `Factors`, and that both the realized-fiber quotient and the subtype image still admit a decoder into `Empty`. The subtype image is empty. There is no inhabitant of `Unit → Empty`.

`absence_of_O_is_not_total_decoder` is that empty-source pair: no `O` pair, and still no total decoder. Its comment says `no_obstruction_iff_fiberConstant` equates absence of every `O` pair with fiber constancy and does not state `Factors`. That biconditional is [`Aleph.Discovery.FiberDescent.no_obstruction_iff_fiberConstant`](../../fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean): `(∀ a b, ¬ O pi need a b) ↔ FiberConstant pi need`, where `FiberConstant` is `C x = C x' → q x = q x'`. A missing obstruction at one pair is not that universal hypothesis. Absence of one witnessed obstruction is not, by itself, fiber constancy.

An encoder of the old report preserves an equality obstruction: `Aleph.removal_needs_structure`, and the teaching form `equality_postprocess_is_removal`. Postprocessing the report while the need stays put is not a repair. A repair changes the obligations, the structure, or the permitted report. One repaired pair, a preserved distinction, adequacy for a finite task, an executed repair, and a minimum are different contracts.

A lift, in this exposition, admits a distinction the current presentation cannot express. Forgetting removes presentation structure only when the need stays constant on the report: `pi x = pi y` implies `need x = need y`. The blocking pair is the formula above.

The listed form of that criterion, on a finite list, is namespace `PreMssnListed` in [`fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean`](../../fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean). `fm/lean/Aleph.lean` imports that module. It is the sole active owner of these `PreMssnListed` declarations:

| Declaration | What that declaration says |
| --- | --- |
| `FiberConstantOn` | On the listed histories, equal reports imply equal answers |
| `recon` | `List.find?` returns the first listed answer for a report, or `none` |
| `listed_history_report_criterion` | That reconstruction agrees with every listed answer if and only if `FiberConstantOn` holds |
| `recon_eq_none_iff` | `recon` is `none` if and only if no listed history reports that value |
| `recon_unique` | Any `f` that returns every listed answer agrees with `recon` on listed reports |
| `listed_factor_exists` | A complete listing and fiber constancy give a choice-free factor on the report image |

[`fm/lean/Aleph/Core/1.7.ListedRecon.lean`](../../fm/lean/Aleph/Core/1.7.ListedRecon.lean) is the same `PreMssnListed` body. It is historical evidence, not an active owner, and not a Lake root. If a listed fiber is not constant, `recon` still returns the first listed answer. That value is not a certified reconstruction. [`fm/lean/Math/Tfqm/PregenConstructive.lean`](../../fm/lean/Math/Tfqm/PregenConstructive.lean) defines its own `recon` by structural recursion on the list, not by `List.find?`. The relationship of the two algorithms is not settled here. That file is not ported into this paper. `Aleph.LicensedFrames` also defines the same six names in its own section. That section is not the `PreMssnListed` owner.

The teaching pattern and the concrete pairs below are not the same objects.

#### 4. What the bytes do, and what they do not

`Aleph.PointedRelations.receive_exact` says, for every `frame : List UInt8`,

```lean
receive frame = some .mark ↔ frame = markBytes
```

with `markBytes = [0x3C, 0x3E]`. `#print axioms` on this build reported that the theorem does not depend on any axioms. The receipt is not an occurrence.

`Denotes` in `Aleph.LicensedFrames` is

```lean
text = inscription ∧ ∀ other : Occurrence, other = occurrence
```

That is the spelling `inscription` together with uniqueness inside the supplied occurrence type. It is not a semantic interpretation of the raw bytes. A genuine interpretation would be a further supplied structure.

`bytes_underdetermine_occurrence` says `receive markBytes = some .mark` and `inscription = "<>"` while no classifier of that spelling decides `Ends`, no irreflexive relation on `Unit` holds of a pair, and no `PtdRel` with carrier `Unit` satisfies `beginningBill`. `#print axioms` reported no axioms for that theorem.

`OWE-05` stays `OPEN`. It requires an explicitly licensed interpretation connecting the received inscription to the occurrence structure, with a proof that the interpretation preserves the required distinctions. Existence of a host-constructed model alone does not discharge that obligation. `receive`, `Licensed`, `oneOcc_initial`, and `d2_initial` do not construct `(X, report, UniqueFibers report)` from `[0x3C, 0x3E]`, and a host package that ignores those bytes would not close the obligation either. The mark does not generate a second mark, a relation, arithmetic, or a higher system.

The register row `ANA000-OWE-05` distinguishes five statuses and no others. Recognition of the inscription is established. Existence of a two-endpoint host model is established. Conditional construction under `Licensed` is established. Inscription alone determines an occurrence structure is not established. Explicit semantic interpretation preserving required distinctions is open. That open item is the remaining obligation.

#### 5. Three pairs, three types

These are not one object.

1. **Running offers** (`pregenesis_running_pair`). `preGenesisHistoryX` is `Bool` with the identity report. `preGenesisHistoryY` is `Unit` with the constant-false report. Both frames are `markBytes`. `x` is `Licensed` and induces a `beginningBill` model. `y` is not `Licensed`. This is a `Type`-valued `PreGenesisOffer`.
2. **Indexed collision** (`pregenesis_indexed_is_collision`). `indexedX` and `indexedY` are `IndexedOffer` values. The frame components agree and `acceptsIndexed` does not. That pair is `Aleph.Obstruction.O`, hence `Collision`. It blocks a decoder of the frame report onto that need (`O_blocks_factors`). This session did not rebuild `ConstructionReceipts`.
3. **Carrier inequality** (`pregenesis_pair_is_collision`). The history frames agree and `preGenesisHistoryX.X ≠ preGenesisHistoryY.X` (`Unit ≠ Bool`). That is not an `IndexedOffer` obstruction.

The Rust control `pregenesis_owe05_slice.rs` uses finite bit lists and `BridgeRefusal::SingletonCarrier`. A passing Rust test is not equivalence with these Lean types.

#### 6. Handoff

`ANA000-DK` stays short of `PORTED`. [`fm/lean/Aleph/0.0.2.1.1.ZeroEquivalence.lean`](../../fm/lean/Aleph/0.0.2.1.1.ZeroEquivalence.lean) supplies `Kernel` with fields `δ`, `Zero`, `zero_refl`, `zero_symm`, and `zero_trans`. Those laws are inputs. The file then has `ResidualQuotient` and `classOf_eq_iff_zeroRel`; unary descent as `unary_descends_iff`, equivalent to `UnaryCongruent`; binary descent as `binary_descends_iff`, equivalent to `BinaryCongruent`; `DeltaCongruent` with `deltaFactor_exists_iff_deltaCongruent`; and `zero_status_descends_iff_refines` with `zero_status_descends_own`. Separating fixtures, each one case, include `nonconstantAllZero_not_exact_descends`, `same_zeroRel_different_descent`, `presentation_inequality_without_class_inequality`, and `isolatedEdge_not_equivalence_complement`. This module is not the whole historical difference-kernel band. No adapter was added.

`ANA000-G3` keeps the purchased clock control [`g3_not_transitive`](../../fm/lean/Aleph/0.4.2.1.1.FiniteLadderReadings.lean): `D 10 11 = false`, `D 11 12 = false`, and `D 10 12 = true`. That is one finite example after the clock purchase. It is not a quotient. Separately, [`no_exact_labels_of_nontransitive`](../../fm/lean/Aleph/0.0.2.1.4.RelationLabels.lean) says that if `r a b`, `r b c`, and `¬ r a c`, then there is no `q : X → L` such that `q x = q y ↔ r x y` for all `x` and `y`. The clock example is not that theorem. `path_has_no_exact_labels` is the same obstruction on one `Fin 3` relation, `path`. The historical quotient block stays unported.

`ANA000-Genesis` stays `OPEN` as an unconditional admission problem. [`SnRenewal.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) isolates three commitments: `Tower`, `LengthSeparating`, and `TowerExpressible`. On those three, `renewal_package_forces_novel_and_renew` gives `NovelSummary` and `RenewAt` at every tower stage, and `renewal_unbounded` gives, for every `n`, a `Tower` that is a `FreshChain` of length `n`. `subsingleton_blocks_renewal` says that if any two carrier elements are equal, then `LengthSeparating` and `TowerExpressible` cannot both hold. The file's header says the module does not show that the three terms follow from `<>`, and it does not claim that the three terms are necessary. `consecutive_prefix_renews_without_pairwise_length_separation` is one tower on which renewal holds while `LengthSeparating` fails. That countermodel does not remove `LengthSeparating` from the sufficient package. `L_lex_minimum` still attains lex cost `(2, 1)` on the declared `R2L` task under that task's lexicographic cost policy. That is a minimum inside the declared repair language, not an absolute minimum cost of obtaining a distinction. The attainment does not close the intake band.

[`ANA-001-SN`](#part-vii-sn-ana-001-sn) supplies its own terms, including the empty-expression lift boundary. Reading order is not a proof dependency. The mark does not generate that boundary.

#### 7. Claim hygiene

1. **Supports:** The mark presentation; Requirement A on one directed witness; Requirement B only under `Licensed`; `receive_exact`; `Denotes` as spelling plus uniqueness; `bytes_underdetermine_occurrence`; the three distinguished pairs; the three decoder domains in §3; the `PreMssnListed` owner named there.
2. **Does not support:** Generating a carrier from `<>`; closing `OWE-05`; identifying Requirement A with `UniqueFibers`; treating the historical bridge, the package-local listed-history file, or the Rust slice as the active owner; treating `Tower`, `LengthSeparating`, and `TowerExpressible` as necessary or as consequences of `<>`; marking the historical DK or G3 bands `PORTED`.
3. **Narrowest claim:** On the stated terms, `fm/lean/Aleph` is the owner. The bridge file is historical evidence.
4. **Next test:** `OWE-05` stays `OPEN`. Closing it requires an explicitly licensed interpretation connecting the received inscription to the occurrence structure, with a proof that the interpretation preserves the required distinctions. Existence of a host-constructed `(X, report, UniqueFibers)` alone does not discharge the semantic obligation. No such licensed interpretation is in Aleph.

ANA-000's subjects are inscription, admission, relation, comparison, sameness, witnessed distinction, obstruction, conditional descent, and limits of continuation. These are subjects of investigation, not an established derivation sequence.


## Part VII: S(n) (ANA-001-SN)

Historical source: `papers/sn.md` (consolidated from `ANA-001-SN`; original claim statuses preserved without promotion; `AuthorityEffect: None`).

### ANA-001: $S(n)$ / $S^n$ — Canonical Definition, Reports, Counting, and Arithmetic Extensions

- **Level ID:** `ANA-001`
- **Status:** `DRAFT / SUITE DOCS & LEAN4 INTEGRATED` ([`fm/lean/lakefile.toml`](../../fm/lean/lakefile.toml) houses the integrated 9-module `SnPresentation` Lake package built from former `education/lean4/`, [`SnArithmetic.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean), [`SnKernel.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean), [`SnRenewal.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean), and [`SnAntiAdmission.lean`](../../fm/lean/Aleph/Core/1.9.ErasureLedger.lean) under `leanprover/lean4:v4.35.0`, `Init`-only. `docs/ANA-001_Sn_Suite.zip` is absent from this tree. Do not unpack a missing zip into `code/`. Present code entry points are [`src/aleph/src/sn_kernel.rs`](../../src/aleph/src/sn_kernel.rs) and [`src/aleph/tests/ported_sn_kernel.rs`](../../src/aleph/tests/ported_sn_kernel.rs).)
- **Depends On:** None as a proof. The previous paper is [`ANA-000-PREGEN`](#part-vi-pre-genesis-ana-000-pregen). Reading order is not a proof dependency. `OWE-05` stays `OPEN`. Reusable arithmetic lives in `fm/lean/Aleph`, not in the suite zip.
- **Canonical Reading Path:** [Cosmos Index](../documentation/anomalon_cosmos/README.md) · Previous: [`ANA-000-PREGEN`](#part-vi-pre-genesis-ana-000-pregen) · Next: [`ANA-002-MSSN`](#part-viii-mss-n-ana-002-mssn) · Ledger: [`paper_claim_ledger.md`](paper_claim_ledger.md)
- **Holds On (Terms):** The integrated `SnPresentation` library in [`fm/lean/lakefile.toml`](../../fm/lean/lakefile.toml) is pinned to `leanprover/lean4:v4.35.0` (`Init`-only for §§1–6; `propext` and `Quot.sound` where noted). A historical suite receipt was recorded against Lean `4.33.0`. `docs/ANA-001_Sn_Suite.zip` is absent from this tree, so that receipt is not a live file. Value and expression representations are the declared carriers (`Tally`, `BalInt`, `SnGauss`, `SnGaussRat`), together with the declared `(task, allowed reports, comparison class, cost measure)` policies. Comparison and sameness follow the canonical `(C, S)` notation ([`ANA-000-PREGEN`](#part-vi-pre-genesis-ana-000-pregen), [`../CANONICAL_ALEPH_ALIGNMENT.md`](../documentation/anomalon_cosmos/CANONICAL_ALEPH_ALIGNMENT.md)). The certified-step kernel (`Step`, `History`, `S_additive`, `separated_no_obstruction`, `EndogenousRegime`, and erasure boundary controls) is compiled and axiom-audited in [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) (`lake build SnKernel`, exit `0`, `leanprover/lean4:v4.35.0`, `30` `#print axioms` lines: `23` `[]`, `6` `[propext]`, `1` `[propext, Quot.sound]` for `nodup_fin_length_le`; `0 sorryAx`; that log contains no `Classical.choice`). The `Q-08` renewal package (`Tower`, `LengthSeparating`, `TowerExpressible` as a sufficient package with omission countermodels) is compiled in [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) (`lake build SnRenewal`, exit `0`, `16` `#print axioms` lines: `2` `[]`, `1` `[propext]`, `13` `[propext, Quot.sound]`; `0 sorryAx`; that log contains no `Classical.choice`). The `Q-09` calculus in [`fm/lean/Aleph/Core/1.9.ErasureLedger.lean`](../../fm/lean/Aleph/Core/1.9.ErasureLedger.lean) was not rebuilt in this pass; its 2026-12-12 receipt remains `29` audited declarations (`22` `[]`, `7` `[propext, Quot.sound]`; `0 sorryAx`, `0 Classical.choice` on that receipt). Section 7's classical analytic appendix separately uses Lean `4.35.0` + Mathlib `56a005855e`.
- **Source Suite Artifacts:** `docs/ANA-001_Sn_Suite.zip`, `docs/ANA-001_Sn.md`, `docs/sn_definition_and_review_notes.md`, and `docs/signed_sum_audit.md` are absent. Present code entry points are [`src/aleph/src/sn_kernel.rs`](../../src/aleph/src/sn_kernel.rs) and [`src/aleph/tests/ported_sn_kernel.rs`](../../src/aleph/tests/ported_sn_kernel.rs).
- **Education Strand:** `education/README.md` is absent from this package. The present code entry points are the two Python files above, not an unpacked education tree.
- **AuthorityEffect:** None.

---

#### 1. Canonical Definition of $S^n$, `S(n)` vs. `MSS-N` Boundary, and Four-Layer Separation

`ANA-000` remains Pre-Genesis. **`ANA-001` settles the canonical definition of $S^n$ / `S(n)`** independently of any mathematical structure subsequently constructed with it: it does not depend on arithmetic, sets of possible worlds, topology, geometry, probability, cochains, observers, or an ambient space of states, all of which are potential products of construction rather than prerequisites. Across `ANA-001`, every construction keeps three counts strictly separate:

1. **Number of distinct values/distinctions** required by the task.
2. **Number of glyph types** in the permitted alphabet.
3. **Number of glyph occurrences** (word length) in an expression.

##### 1.1 Foundational Commitments & Scope Independence

We distinguish what is primitive, what is constructed, and what Lean supplies as its metatheory:

| Primitive commitment | Meaning |
|---|---|
| Admission | Something is admitted. |
| Anti-admission | An admission is explicitly prohibited or withdrawn, with these two actions distinguished. |
| Comparison (`C`) | Admitted presentations can enter into a comparison. |
| Sameness (`S`) | A comparison can satisfy a criterion of sameness. |
| Non-sameness (`¬ S`) | A witnessed failure of that criterion. |
| Demand | A distinction or construction is required. |
| Obstruction (`O`) | Admitted structure cannot sustain a specified requirement. |

Demand is not treated as an inevitable consequence of admission. There is no primitive observer, clock, location, numerical distance, ambient carrier, or global state.

##### 1.2 Before $S^n$: Opaque Inscription, First Admission, and `(C, S)` Non-Sameness

The ground inscription is opaque, not a container possessing an empty interior:

$$
\boxed{\langle\rangle}
$$

It is not identified with $0$, $\varnothing$, $\bot$, or `Empty`. Lean's `Empty` can model the absence of admitted data, but it does not establish that this mathematical representation is literal nothingness. `docs/sn.md` is absent. The present code entry points are [`src/aleph/src/sn_kernel.rs`](../../src/aleph/src/sn_kernel.rs) and [`src/aleph/tests/ported_sn_kernel.rs`](../../src/aleph/tests/ported_sn_kernel.rs). They are not a substitute for that missing note.

The first admission is primitive rather than deduced from nothing:

$$
\langle\rangle \rightsquigarrow \langle A\rangle.
$$

At this stage, $A$ is an admitted mark—not necessarily a number, object, point, proposition, state, or algebraic generator.

Given appropriately admitted arguments, comparison is written $C(A, B)$, sameness is $S(C(A, B))$, and witnessed non-sameness is $\neg S(C(A, B))$. With the additional diagonal receipt $S(C(A, A))$, we obtain:

$$
\boxed{S(C(A, A)) \land \neg S(C(A, B)) \Longrightarrow A \neq B.}
$$

This keeps witnessed non-sameness distinct from carrier distinctness, matching the mirror investigations (``docs/mirror_erasure_mss_prompts.md`` (historical path `docs/mssn/mirror_erasure_mss.md`, absent at `HEAD`)). In Lean (uncompiled candidate form matching compiled `MirrorWitnessTransport.presentation_ne_of_receipts` in [`fm/lean/Aleph/Core/5.5.CarrierAndMirror.lean`](../../fm/lean/Aleph/Core/5.5.CarrierAndMirror.lean), `Aleph.RelationLabels.ne_of_noSameness`, and `Aleph.Teaching.related` in [`0.0.0.0.6.TeachingInterface.lean`](../../fm/lean/Aleph/0.0.0.0.6.TeachingInterface.lean)):

```lean
def Same {X V : Type}
    (C : X → X → V)
    (S : V → Prop)
    (a b : X) : Prop :=
  S (C a b)

theorem distinct_of_receipts
    {X V : Type}
    (C : X → X → V)
    (S : V → Prop)
    {a b : X}
    (self : Same C S a a)
    (apart : ¬ Same C S a b) :
    a ≠ b := by
  intro h
  cases h
  exact apart self
```

No metric, numerical zero, Boolean comparison, symmetry, or transitivity is required; host equality and negation remain explicit metatheoretic dependencies.

##### 1.3 First Obstruction (`O`) and the Two Governing Rules

Difference alone is insufficient; continuation operates from a conflict between what is distinguishable and what is required to be distinguishable. Let $r$ be a report and $q$ a need. Then:

$$
\boxed{O(a, b) := S_R(C_R(r_a, r_b)) \land \neg S_Q(C_Q(q_a, q_b)).}
$$

That is, what the presentation treats as the same, the demand requires to be different. Under the equality specialization,

$$
O(a, b) := r(a) = r(b) \land q(a) \neq q(b), \qquad O(a, b) \Longrightarrow \nexists f : q = f \circ r,
$$

which is the primitive form of Projection Obstruction (`Aleph.Obstruction.O` and `O_blocks_factors` in [`0.0.0.0.3.Obstruction.lean`](../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean)): not a contradiction in the existence of $a$ and $b$, but a failure to satisfy the demand through that report alone.

Two governing rules govern response to an obstruction:

- **Rule I — Remove obstruction:** Attempt to satisfy the demand through already admitted structure.
- **Rule II — Construct structure:** If the demand cannot be satisfied using already admitted structure, admit sufficient additional structure at minimum permitted cost.

Rule I depends on what is already admitted, not only on the glyph count. On the constant `Bool` collision (`constBoolStage`, `constBoolDemand`), `boolIdentityMove` is the identity readout at `fresh = 0`. `same_repair_different_rule` in [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) (`[]` axioms) states that `identity_admitted_step.move = identity_new_operation_step.move`, that this common move has `fresh = 0`, that `identityAdmittedPolicy.internal` holds of it, and that `newOperationPolicy.internal` does not. Under `identityAdmittedPolicy` the identity readout is the admitted internal response, so the step is Rule I. Under `newOperationPolicy` the same readout is admissible and the internal predicate is `False`, so adopting it is a new operation at zero glyph cost and the step is not Rule I. `freeInternalPolicy`, used by `zero_glyph_growth_step`, still treats every zero-fresh response as internal; that witness is the accounting point. `SnArithmetic.EvolutionStep.minimalLift` requires `kPos : 0 < k`, so that constructor cannot record this zero-glyph repair. `EvolutionStep.eliminate` is the zero-cost constructor of that older contract and does not ask whether the operation was already admitted.

Every structural lift requires two independent evidential commitments:

$$
\underbrace{\text{This construction suffices}}_{\text{witness of sufficiency}}
\qquad
\underbrace{\text{Every cheaper permitted construction fails}}_{\text{witness of necessity}}
$$

Failure to discover a cheaper construction is not a witness of necessity.

##### 1.4 Canonical Definition of $S^n$, Additive Law Under Retention, and Local Minimum $m_{\mathcal A, c}$

Let $P_n$ denote a locally admitted presentation reached through witnessed construction, and let $g(P_n)$ denote its admitted primitive glyph stock. We reserve:

$$
\boxed{S^n := g(P_n)}
$$

for the numerical glyph count. For a demand $\nu$ and a declared class of lawful responses $\mathcal A$, define:

$$
\mathcal F(P_n, \nu) = \left\{ L \in \mathcal A : L \text{ preserves protected distinctions and satisfies } \nu \right\}.
$$

For a response $L$, let $\delta_g(L)$ be the number of new primitive glyphs admitted. Then:

$$
\boxed{k_n = \min_{L \in \mathcal F(P_n, \nu)} \delta_g(L)}
\qquad\text{and, under glyph retention,}\qquad
\boxed{S^{n+1} = S^n + k_n.}
$$

The minimum defines $k_n$ when $\mathcal F(P_n, \nu)$ is nonempty. This additive law of $S^n$ is not a single numerical sequence independent of construction history; different demands, response grammars, and prior admissions can produce different sequences. Along a witnessed history $h$, $S(h) = g(\operatorname{end}(h))$, and $S^n$ is shorthand for this quantity along a particular history.

The quantities kept separate at this convention are:

| Quantity | Meaning |
|---|---|
| $P_n$ | Admitted presentation |
| $S^n = g(P_n)$ | Primitive glyph stock of that presentation |
| $\Lambda_n$ | Admitted operations |
| $\mathcal E_n$ | Expressible constructions |
| $k_n$ | Fresh-glyph cost of one certified continuation, when $\mathcal F(P_n, \nu)$ is nonempty |
| $m_{\mathcal A, c}$ | Minimum under a declared response language; $+\infty$ when no permitted response resolves the demand |

Equal stock does not identify presentations:

$$
\boxed{S^{n+1} = S^n \not\Rightarrow P_{n+1} = P_n.}
$$

`same_repair_different_rule` in [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) is one `Bool` readout of that split, not every readout. It states `identity_admitted_step.move = identity_new_operation_step.move`, that this common move has `fresh = 0`, that `identityAdmittedPolicy.internal` holds of it, and that `newOperationPolicy.internal` does not. It does not quantify over every repair, every carrier, or every policy.

More broadly, **`S(n)` is an obstruction-guided development of presentations** rather than a single unparametrized numerical recurrence. `docs/sn_definition_and_review_notes.md` is absent. Present code entry points are [`src/aleph/src/sn_kernel.rs`](../../src/aleph/src/sn_kernel.rs) and [`src/aleph/tests/ported_sn_kernel.rs`](../../src/aleph/tests/ported_sn_kernel.rs):

- Separate the stage presentation $P_n$ (its grammar, operations, readout, and retained commitments), its glyph stock $g_n = g(P_n)$, and the extension increment $\delta_n = k_n$ (so $g_{n+1} = g_n + \delta_n$ under retention; while $S^n = g(P_n)$ names stock, $P_n$ keeps its own symbol).
- For a fixed starting presentation $P$, demand $\nu : X \to Y$, permitted response class $\mathcal A$, and cost $c$, define the local minimum $m_{\mathcal A, c}(P, \nu) = \inf \{ c(L) : L : P \rightsquigarrow P',\; L \in \mathcal A,\; P' \text{ resolves } \nu \} \in \mathbb N \cup \{\infty\}$. When that set is empty, infeasibility is established and $m_{\mathcal A, c}(P, \nu) = +\infty$. The minimum that defines $k_n$ is not supplied in that case. Fixing $P$ avoids replacing an obstructed report with an unobstructed one of the same budget. The note `docs/sn_definition_and_review_notes.md` is absent. Separating glyph, word-length, observation, and tool costs reflects `one_glyph_words_exceed_identity_capacity` and `zeroCost_can_gain_report_information` in [stage capacity controls](../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean).
- **Source-version and analytic boundary notes:** The integrated [SnArithmetic module](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) assigns ANA-001 to S(n) on Lean 4.35.0. The canonical reusable statements are listed in the [Aleph crosswalk](../documentation/anomalon_cosmos/canonical_aleph_claim_crosswalk.tsv). `docs/ANA-001_Sn.md` is absent. The analytic appendix uses an imported critical-line result and is not derived from $S(n)$. [MirrorWitnessTransport](../../fm/lean/Aleph/Core/5.5.CarrierAndMirror.lean)

Across `ANA-001` §§1–6, every construction separates four layers:
1. **Formal distinction:** `IsApart`, `Tally`, `BalInt`, `SnGauss`, `SnGaussRat`, `HasCapacity`, and `LawfulLift`.
2. **Structural obstruction:** `cm_fa_drop_report_only_singleton` and `cm_fa_drop_report_empty` in [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean), `ch03_empty_stage_blocks_zero_cost_to_unit`, `{0, 1, 3}` self-counting counterexample, `ReportBoundary` collision theorems, `snGaussRat_no_sqrt_two`, and `heron_step_residual` at `x = 1/10`.
3. **Operational specification:** delimited 2-glyph, fixed-width, and separator-based policies were described in `docs/ANA-001_Sn.md`, which is absent, together with `PacketContracts.LicensedLift` in [`fm/lean/Aleph/0.8.3.1.0.PacketProfiles.lean`](../../fm/lean/Aleph/0.8.3.1.0.PacketProfiles.lean).
4. **Performed witnessing:** a historical `verify.py` receipt was described as living inside `docs/ANA-001_Sn_Suite.zip`. That zip is absent, so the receipt is not live. Present code entry points are [`src/aleph/src/sn_kernel.rs`](../../src/aleph/src/sn_kernel.rs) and [`src/aleph/tests/ported_sn_kernel.rs`](../../src/aleph/tests/ported_sn_kernel.rs), plus the local `Init`-only `SnPresentation` Lake build in [`fm/lean/lakefile.toml`](../../fm/lean/lakefile.toml).

##### 1.5 Zero Glyph Cost vs. Structural Growth, Symbol Table, and `S(n)` vs. `MSS-N` Boundary

Zero glyph cost does not imply zero structural growth. Consider $\Gamma = \{A\}$:

| Admitted grammar | Distinguishable expressions | Glyph stock |
|---|---|---:|
| Atomic marks only | $A$ | 1 |
| Concatenation | $A, AA, AAA, \ldots$ | 1 |
| Parenthesized application, with punctuation treated as metanotation | $A,\ A(A),\ A(A(A)),\ \ldots$ | 1 |

The glyph stock is unchanged while expressive capacity changes, so:

$$
\boxed{k_n = 0 \not\Longrightarrow P_{n+1} = P_n.}
$$

Nor does $k_n = 0$ imply that the operation used was already admitted; an operation can itself require a structural admission without introducing another primitive glyph (`one_glyph_words_exceed_identity_capacity` and `zeroCost_can_gain_report_information` in [stage capacity controls](../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean)). This yields the following disambiguated notation:

| Symbol | Meaning |
|---|---|
| $C$ ($C_R, C_Q$) | Comparison map (`X → X → V`) |
| $S$ ($S_R, S_Q$) | Sameness predicate (`V → Prop`) |
| $S(n)$ | The obstruction-guided development of presentations |
| $S^n = S(h) = g_n$ | Glyph stock of the admitted presentation along witnessed history $h$ |
| $P_n$ | The admitted presentation |
| $\Lambda_n$ | Admitted operations |
| $\mathcal E_n$ | Admitted expressions and constructions |
| `MSS-N` | The expressive development and its witnessed history, in the foundational sense (distinct from the `ANA-002-MSSN` specification atlas below) |

**Strict Separation from `MSS-N` (`ANA-002-MSSN`):** `docs/ANA-001_Sn_Suite.zip` is absent. [`fm/lean/Aleph/0.8.3.1.0.PacketProfiles.lean`](../../fm/lean/Aleph/0.8.3.1.0.PacketProfiles.lean) uses the phrase "MSS-N framework" locally for its single-step `HasCapacity`/`LawfulLift` stage bounds. Across the canonical Cosmos ladder, however, **`S(n)`** (`ANA-001-SN`) and **`MSS-N`** (`ANA-002-MSSN`) are strictly distinct tracks: `S(n)` studies stage-indexed capacity, finite counting, report collisions (`ReportBoundary`), and arithmetic carrier extensions (`Tally -> BalInt -> Z[i] -> Q(i)`), whereas `MSS-N` (`ANA-002-MSSN`) is the externally designed 101-row specification atlas (`TFQ-0528..0535`, Ascent Triad, EBNF grammars, `MssnObstructionDetector`, and finite-horizon `SameReportTree`), with `MSS-2 != S(2)`.

##### 1.6 Certified-Step Lean Kernel (`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`, formerly `lean4/SnKernel.lean`, Compiled & Axiom-Audited, `Q-10` Discharged)

To bind an obstructed presentation, its demand, the chosen response, and the sufficiency, necessity, and Rule-I-priority proofs into one record, [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) (`import SnArithmetic`, namespace `SnKernel`) compiles and axiom-audits the certified-step kernel (`Pol` names `Policy P` so `C` remains reserved for comparison):

```lean
-- Compiled in fm/lean/Aleph/Core/1.8.CapacityGenerator.lean (formerly lean4/SnKernel.lean; leanprover/lean4:v4.35.0, Init-only)
structure Step {g : Nat}
    (P : Stage g)
    (N : Demand P)
    (Pol : Policy P) where
  a : P.Case
  b : P.Case
  obstruction : O N a b
  move : Response P
  sufficient : Feasible N Pol move
  necessary : ∀ r, Feasible N Pol r → move.fresh ≤ r.fresh
  priority : (∃ r, Feasible N Pol r ∧ Pol.internal r) → Pol.internal move

def S_hist {First : Prop} {g : Nat}
    {P : Stage g}
    (_ : History First P) : Nat :=
  g

theorem S_additive
    {First : Prop}
    {g : Nat}
    {P : Stage g}
    (h : History First P)
    (N : Demand P)
    (Pol : Policy P)
    (s : Step P N Pol) :
    S_hist (History.advance h N Pol s) = S_hist h + s.move.fresh := rfl
```

The `priority` field enforces Rule I before Rule II (`rule_one_blocks_unnecessary_fresh_glyph`), preventing introduction of new structure when existing resources suffice. Concrete witnesses include `first_minimal_lift_step` (`g = 1 → 2`, `move.fresh = 1`, `[propext]`) and `zero_glyph_growth_step` (`move.fresh = 0`, `[]` axioms, `zero_glyph_growth_gains_distinction`). `zero_glyph_growth_step` uses `freeInternalPolicy`. The two-policy split of that collision is `same_repair_different_rule` in §1.3, one `Bool` readout, not every readout. No rule asserts that a successor necessarily exists; every successor in a certified history must carry evidence.

`Response.fresh` is a supplied `Nat`, and the stage parameter `g` is an index. `S_hist` returns that index. `S_additive` is `rfl` for `S_hist h + s.move.fresh`. Neither field is a witnessed collection of glyphs. `Q-10` records this certified-step kernel as abstract response-cost accounting, not as witnessed glyph admission. `SnAntiAdmission.Spec` is a separate declared finite calculus. No third accounting system is added here.

`Feasible` requires `Preserves`: `report' a = report' b` implies `P.report a = P.report b`. `step_no_merge` is that statement in contrapositive form. [`Aleph.ReportCapacity.LawfulLift`](../../fm/lean/Aleph/0.1.5.0.0.ReportCapacity.lean) additionally requires `addedGlyphs`, `countLaw`, `glyphEmbed`, `glyphEmbed_inj`, `embed`, `retract`, `retract_iff`, `zeroCost_surj`, `forget`, and `forget_rep`. `Aleph.LiftSchedules.lawfulLift_preservesPrior` uses `forget_rep` to keep a supplied lift's old report values apart. The two contracts are not identified. No theorem in `SnKernel.lean` or `0.1.5.0.0.ReportCapacity.lean` states that `Feasible` yields a `LawfulLift`, so the converse is not claimed.

In this formalization, histories are indexed externally using `Nat`, glyph slots are counted using `Fin`, the operational obstruction calculus is specialized to equality (`EqO`, alongside general `RelO` and `relO_blocks_respecting_factor`), and grammar/operation-preservation policies remain explicit inputs rather than derived structures. Those are metatheoretic modeling decisions rather than admissions of arithmetic or global identity into the native Cosmos. Compiling [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) (`lake build SnKernel`, exit `0`) discharges `Q-10` (`30` `#print axioms` lines: `23` `[]`, `6` `[propext]`, `1` `[propext, Quot.sound]`; `0 sorryAx`; the log contains no `Classical.choice`) while targeting `Q-01` through `Q-03` without closing them:

| Component | Status |
|---|---|
| Comparison (`C`) and witnessed non-sameness (`¬S(C(·,·))`) | Compiled in `SnKernel` (`Same`, `distinct_of_receipts`, `apart_without_diagonal_no_distinct`, `[]`), `MirrorWitnessTransport`, & `Aleph.Teaching` / `Aleph.RelationLabels` |
| Report obstruction (`RelO`, `EqO`, `O`) and failed descent | Compiled in `SnKernel` (`relO_blocks_respecting_factor`, `eqO_blocks_factor`, `[]`) & `Aleph.Obstruction` (`O`, `RelWitness`, `O_blocks_factors`) |
| Local presentation, demand, sufficiency/necessity/priority (`Step`), `S_additive`, finite `History` | Compiled in `SnKernel` (`lake build SnKernel`, `[]`; `first_minimal_lift_step` `[propext]`; targets `Q-01..Q-03`). `Q-10` is discharged as this abstract accounting. `fresh` and `g` are not a witnessed glyph collection. `Preserves` is not `LawfulLift` |
| Countermodel to necessary continuation (`separated_no_obstruction`, `separated_no_step`) | Compiled in `SnKernel` (`[]` axioms) |
| Image-gap bound on advances (`history_advances_le_image_gap`) | Compiled in `SnKernel` (`[propext]`). With `ReportDec h`, `History.initialSeparated h reps`, and `card` bounding every `List.Nodup` list of `P.Case`, `History.advances h + reps.length ≤ card`, including zero-glyph advances. `image_full_blocks_advance` is the case `card = reps.length`. `no_step_of_full_separation` (`[propext]`) is the one-step form and does not replace `separated_no_step`. `History` does not retain image cardinalities and `Rep` is an arbitrary type, so this is not a bare `\|X\| - \|im r_0\|` on every history. |
| Endogenous renewal (`Q-08`) | Compiled in [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) & [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean). `(Tower, LengthSeparating, TowerExpressible)` is a sufficient package for `NovelSummary ∧ RenewAt` and unbounded `FreshChain`, with omission countermodels; it is not claimed to be necessary. On a `Tower`, `NovelSummary` only needs the current summary to differ from the constructor-prefix summaries given by `tower_mem_prefix`. `LengthSeparating` is stronger and is still assumed by `tower_novel`. `consecutive_prefix_renews_without_pairwise_length_separation` (`[propext, Quot.sound]`) shows pairwise `LengthSeparating` is not necessary for the `List.range` tower. That example does not replace the hypothesis. Derivation from `<>` stays `OPEN` |
| General anti-admission calculus (`Q-09`) | Formalized for one declared finite calculus in [`fm/lean/Aleph/Core/1.9.ErasureLedger.lean`](../../fm/lean/Aleph/Core/1.9.ErasureLedger.lean) (`withdrawal_reversible_prohibition_permanent`, `run_preserves_closed`, `run_keeps_protected`, `run_accounting`, `demand_erasure_is_not_satisfaction`; 2026-12-12 receipt, file not rebuilt here) |

##### 1.7 Origin of the Generator, Countermodel to Continuation, Candidate Renewal, and Anti-Admission

Suppose we have admitted two distinguishable presentations $A$ and $B$ and a witnessed irreflexive relation $R(A, B)$. Does $A, B \rightsquigarrow A, B, C$ follow? Consider a two-case presentation:

$$
X = \{A, B\}, \qquad r = \operatorname{id}_X.
$$

For every need $q : X \to Q$, $r(a) = r(b) \implies a = b \implies q(a) = q(b)$, so:

$$
\boxed{\forall q,\quad \nexists a, b : O_{r, q}(a, b).}
$$

The presentation has witnessed difference yet has no report obstruction for any need on those same cases. In [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) (`[]` axioms):

```lean
-- Compiled in fm/lean/Aleph/Core/1.8.CapacityGenerator.lean (formerly lean4/SnKernel.lean; does not depend on any axioms)
theorem separated_no_obstruction (N : Demand separated) :
    ¬ ∃ a b, O N a b := by
  rintro ⟨a, b, h⟩
  exact h.2 (congrArg N.need h.1)
```

Primitive difference does not entail indefinite continuation, nor does removing an obstruction automatically produce another obstruction (`separated_no_step`, `self_containing_repertoire_halts`). `step_extends_separated` (`[propext]`, requiring `DecidableEq` of `P.Rep` and of `s.move.Rep'`) says one `Step` adds a case to any list pairwise separated by the old report: `Preserves` keeps distinct old classes from merging, and the obstruction witness with `Resolves` forces `s.move.report' s.a ≠ s.move.report' s.b` (`step_splits_witness`, `[]` axioms). `Response.target` keeps `Case`. `history_separated_growth` and `history_advances_le_image_gap` (both `[propext]`) lift that one-step fact to a `History` whose report carriers carry `DecidableEq` through `ReportDec`: if `reps` is separated by the starting report and every duplicate-free list of cases has length at most `card`, then `History.advances h + reps.length ≤ card`. Zero-glyph advances count, because `History.advances` does not read `fresh`. A shorter `reps` makes the bound looser. `History` does not retain image cardinalities and `Rep` is an arbitrary type, so the compiled bound is not a bare `|X| - |im r_0|` on every history. On a fixed finite case type this is the handoff from `Q-03` to `Q-08`: continuation past that gap requires the cases or the obligations to change. `SnRenewal` grows a retained repertoire inside a supplied report carrier. There is no certified account of how that growth changes the next stage's cases or obligations. That bridge is missing, and `Q-03` stays open. `History` is not extended here. Either a further consequence of the primitive commitments is derived or a renewal principle is explicitly admitted.

**Candidate origin of natural numbers & `Q-08` narrowing (reporting the retained repertoire):** Begin with no admitted report, require a report of that absence, admit $A$, and retain $A$. Because the repertoire being reported has changed, require an adequate report of the changed repertoire. Under appropriate retention, distinguishability, and renewal terms:

$$
\langle\rangle \rightsquigarrow \langle A\rangle \rightsquigarrow \langle A, B\rangle \rightsquigarrow \cdots
$$

Here the act of reporting changes what must subsequently be reported. Against [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) (`FirstAdmission`), [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) and [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) establish the following `Q-08` chain. The `lake build SnKernel` and `lake build SnRenewal` logs for this pass contain no `sorryAx` and no `Classical.choice`:

1. **Pre-renewal collision boundary (`SnKernel.lean`, `[]` axioms):** `first_admission_forces_eqO_on_constant_report` shows that any `FirstAdmissionSystem` satisfying `T_report ∧ T_retain ∧ T_distinct ∧ T_renew` induces an `EqO` obstruction against a 1-slot constant report (`first_admission_four_term_independence_bundle` packages the four single-term omission countermodels). In an abstract `EndogenousRegime` (with no `Nat` in `R` or `M`), `minimal_renewal_forces_fresh_report` shows `NovelSummary E L ∧ RenewAt E L` forces `r_new ∉ L`, `minimal_renewal_forces_obstruction_on_collapse` yields `EqO` upon report collision, and `cm_drop_novel_summary_self_containing` drops `NovelSummary` on `[0, 1, 3]`.
2. **A sufficient renewal package (`SnRenewal.lean`):** (1) `Tower E L` (retention coherence: each admitted element denotes the summary of the prefix at admission), (2) `LengthSeparating E` (the summary tells repertoires of different lengths apart; the predicate quantifies over every pair of lists), and (3) `TowerExpressible E` (`∀ L, Tower E L → RenewAt E L`) are a sufficient package. `NovelSummary E L` says that no retained element already denotes `summary L`. On a `Tower`, `tower_mem_prefix` sends each retained element to a strictly shorter constructor prefix whose summary equals that element's value, so novelty on a tower only needs the current summary to differ from those prefix summaries. `LengthSeparating` quantifies over every pair of lists and is stronger. `tower_novel` still assumes it. That hypothesis was not replaced, and no new theorem was added. `renewal_package_forces_novel_and_renew` yields `NovelSummary E L ∧ RenewAt E L` at every tower stage from all three, `renewal_unbounded` yields pairwise-distinct `FreshChain` towers of every finite `Nat` length, and `package_supplies_first_admission` constructs a `FirstAdmissionSystem` meeting all four terms of `SnArithmetic`. Sufficiency is not necessity.
3. **Omission countermodels, and one tower that renews without pairwise length separation (`SnRenewal.lean`):** On any subsingleton carrier—and specifically on the `Unit` mark presentation (`mark_carrier_blocks_renewal`, `subsingleton_blocks_renewal`)—`LengthSeparating` and `TowerExpressible` cannot both hold. Three witness regimes omit one term while the other two hold: `mark_sustains_first_step_only` drops `TowerExpressible`, `mark_const_renews_without_novelty` drops `LengthSeparating`, and `cm_drop_tower` on `[0, 1, 3]` drops `Tower`. Separately, `consecutive_prefix_renews_without_pairwise_length_separation` (`[propext, Quot.sound]`) uses `prefixSummaryRegime` with `val = id`: a list equal to `List.range` of its length summarizes to that length, and every other list summarizes to `0`. It states `summary [] = summary [1]`, hence `¬ LengthSeparating`, and for every `n` the tower `List.range n` satisfies `Tower`, `NovelSummary`, and `RenewAt`. Pairwise `LengthSeparating` is therefore not necessary for this tower. The example is not a weaker hypothesis from which `tower_novel` is derived. Therefore `<>` / `Unit` alone does not supply the sufficient package, uniqueness of that package is not shown, and deriving renewal from bare $\langle\rangle$ stays `OPEN` (`Q-08`).

**Anti-admission, prohibition/withdrawal/readmission calculus (`Q-09`), and the additive law:** If anti-admission can erase previously admitted glyphs, surviving glyph counts need not be additive; we must distinguish $g_{\mathrm{admitted}}$ from $g_{\mathrm{surviving}}$:

$$
g_{\mathrm{surviving}}' = g_{\mathrm{surviving}} + g_{\mathrm{new}} + g_{\mathrm{readmitted}} - g_{\mathrm{erased}}.
$$

`SnKernel.surviving` remains the three-argument function `surviving g_curr g_new g_erased`. A readmission is not a fourth parameter. `readmit_live` in [`fm/lean/Aleph/Core/1.9.ErasureLedger.lean`](../../fm/lean/Aleph/Core/1.9.ErasureLedger.lean) states that a successful `readmit` has `live Sp L' = surviving (live Sp L) 1 0` and `L'.fresh = L.fresh`: live stock increases by one and cumulative fresh admissions stay unchanged. `admit_live` uses the same `surviving (live) 1 0` live update and has `L'.fresh = L.fresh + 1`. The readmission term is that live increase. The additive $S^n$ law above covers the retention-preserving branch (`retention_branch_additive` in `SnKernel.lean`, `erasure_breaks_monotonicity`). For one declared finite universe of glyphs (`Spec G`), [`fm/lean/Aleph/Core/1.9.ErasureLedger.lean`](../../fm/lean/Aleph/Core/1.9.ErasureLedger.lean) formalizes the four-status (`absent`, `admitted`, `withdrawn`, `prohibited`), four-event (`admit`, `withdraw`, `prohibit`, `readmit`) ledger with typed refusals (`Refusal`, leaving the ledger unchanged on refusal), establishing on those declared rules:
- `withdrawal_reversible_prohibition_permanent` and `readmit_zero_fresh`: a withdrawn glyph with admitted dependencies can be readmitted at zero fresh-glyph cost, whereas a prohibited glyph remains prohibited across every `Event` sequence.
- `run_preserves_closed` and `run_keeps_protected`: every admitted glyph keeps its dependencies admitted, and an admitted protected glyph stays admitted.
- `admit_live`, `withdraw_live`, `readmit_live`, `prohibit_live`, and `run_accounting`: per-event `live` counts obey `SnKernel.surviving`, and `live + retired ≤ fresh` holds across every run.
- `demand_erasure_is_not_satisfaction` and `satisfaction_needs_admitted_witness`: withdrawing a demand (`DemandState.withdrawn`) never satisfies it, and satisfaction requires an admitted glyph witness (`bool_run_receipt` and `bool_refusals` check a 2-glyph dependent trace). This formalizes one declared finite calculus (`Q-09`) without claiming uniqueness across alternative erasure rules.

**Complete proposed generative cycle:**

$$
\boxed{
\begin{gathered}
\text{Admission}\\
\downarrow\\
\text{Comparison } (C)\\
\downarrow\\
\text{Witnessed non-sameness } (\neg S(C(\cdot,\cdot)))\\
\downarrow\\
\text{Demand and obstruction } (O)\\
\downarrow\\
\begin{cases}
\text{Remove obstruction},\\
\text{Minimally extend structure},\\
\text{Stuck}.
\end{cases}
\end{gathered}
}
$$

Alongside these three outcomes sits the distinct epistemic state **unresolved**: failing to find a lawful response does not establish that none exists. Neither indefinite progression nor an initial numerical sequence is assumed, and the formal construction introduces successive local presentations with witnessed transitions rather than a completed totality.

**Remaining foundational problem (`Q-08`):**

$$
\boxed{\text{Under what minimal terms does an admission generate an unavoidable new demand?}}
$$

---

#### 2. Stepwise Transitions (`Terms` Stated at First Need)

Every transition below states **(1) old report, (2) failed demand, (3) counterexample exposing failure, (4) proposed change with extra `Terms` at first need, and (5) argument that the change works**.

| Transition | (1) Old Report | (2) Failed Demand | (3) Counterexample Exposing Failure | (4) Proposed Change (`Terms` at First Need) | (5) Argument That the Change Works |
| --- | --- | --- | --- | --- | --- |
| **T1. First Reports & Empty Stage** (`SnArithmetic.FirstAdmission`) | Single report on an empty repertoire (`cZero`) or empty starting expression type `Empty`. | Retain the initial report with its original meaning while simultaneously reporting a renewed count (`cOne`) on the retained repertoire, or lift `Empty` into an inhabited `Expr` via `LawfulLift`. | `cm_fa_drop_report_only_singleton` (one-element carrier fails only `Report`; `Retain`, `Preserve & Distinguish`, and `Renew` hold). `cm_fa_drop_report_empty` (empty carrier fails both `Report` and `Renew`). `cm_fa_drop_retain_external` fails only `Retain` and does not state that `T_report` of the empty carrier equals itself. `ch03_empty_stage_blocks_zero_cost_to_unit` blocks a zero-cost total forgetting map from an inhabited `Expr'` into `Empty`. | **First-need `Terms`:** All four first-admission terms (`Report`, `Retain`, `Preserve & Distinguish`, `Renew`) on a supplied carrier; separate initial-admission contract replacing total `Expr' -> OldExpr` forgetting from `Empty`. | Under all four terms, `first_four_terms_force_second_distinct_report` forces two distinct reports `r1 ≠ r0`, with the retained report still labelled `cZero` and the renewed report labelled `cOne`. |
| **T2. Consecutive Counting Tower** (`Counting`) | Arbitrary finite repertoire `R : List Tally` and its count `repCount R`. | Guarantee that every repertoire's count `repCount R` lies outside `R`, forcing continual growth. | The repertoire `{0, 1, 3}` has `repCount {0, 1, 3} = 3`, which is already a member of `{0, 1, 3}`. | **First-need `Terms`:** Consecutive preserved construction (`tower n` containing `{0, ..., n - 1}`) and natural-number structure (`empty`, `extend`, separation, injectivity, generation). | `repCount_tower`, `tower_mem_iff`, and `not_mem_tower` show `n ∉ tower n` for the consecutive preserved tower while `{0, 1, 3}` remains an explicit boundary witness against unrestricted growth claims. |
| **T3. Stage Capacity & `SubsetSchedule` Fence** (`Framework`, `TowerPolicies`) | Unconstrained numerical field `glyphCount : Nat` or uncapacitated `Expr` with arbitrary schedule counts. | Certify an exact minimum added-glyph cost when resolving `Fin (n + 2)` distinctions from `n + 1` glyphs, or bound arbitrary schedules by `2^S - S`. | `zeroGlyphStage` resolves `Bool` identity at `glyphCount := 0`; `oracle_sum_cheat_blocked_by_zeroCost_surj` shows `E -> E ⊕ (E × Y)` cheats without `zeroCost_surj`; arbitrary schedules fail `2^S - S` outside the subset-naming rule. | **First-need `Terms`:** `(task = Fin (n + 2) separation, allowed reports = injective codes into Fin (cap g), comparison class = LawfulLift with zeroCost_surj & cap(g) = g, cost = addedGlyphs)`; restrict `SubsetSchedule` explicitly to its declared subset-naming family. | `ch03_counting_forces_minimal_lift` attains cost `1` on `Fin (n + 1) -> Fin (n + 2)` under `cap(g) = g` via pigeonhole; `SubsetSchedule` bounds hold cleanly inside its declared subset-naming family (`TowerPolicies.lean`) without overclaiming general `S(n)` schedules. |
| **T4. Arithmetic Carrier Ladder** (`Integers`, `GaussianIntegers`, `GaussianRationals`) | `Tally` (`N`), then `BalInt` (`Z`), then `SnGauss` (`Z[i]`), then `SnGaussRat` (`Q(i)`). | Solve `a + x = b` (`-1` missing from `N`), `x^2 + 1 = 0` (`i` missing from `Z`), `2z = 1` (`1/2` missing from `Z[i]`), or `x^2 = 2` / Heron contraction (`sqrt(2)` missing from `Q(i)`). | `neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image`, `snGaussRat_no_sqrt_two`, and Heron `x = 1/10 -> H(x) = 201/20` (residual grows from `199/100` to `39601/400`). | **First-need `Terms`:** Quotient equivalence `(a, b) ~ (c, d) ↔ a + d = c + b` with explicit inverse data in `bInt_sufficient` (rather than `I_inv` alone); chosen root `i^2 + 1 = 0`; nonzero denominators (`SnGauss` integral domain); explicit norm/order/completion terms left outside `Q(i)`. | Each extension supplies the missing algebraic solution while 2-glyph prefix encodings (`Counting`, `Integers`, `GaussianIntegers`, `GaussianRationals`) show that carrier extension alone does not force larger glyph alphabets without a restricted syntax policy. |
| **T5. Report Collisions vs. Witness-Carrying Decoders** (`ReportBoundary`, `TowerPolicies`) | 1-bit colliding report `q : X -> Bool` (`q(x) = q(y) = 0`) while `A(x) != A(y)`. | Recover `A` by post-processing `q` alone (`d ∘ q`), or mistake `SigmaRepImage` for report-only recovery. | Running pair `(x, y)` embedded in `ReportBoundary` (`q(x) = q(y) = 0`, `A(x) != A(y)`); `witness_carrying_image_has_decoder` decodes only because `SigmaRepImage` stores the original input witness. | **First-need `Terms`:** Equality kernel fiber constancy (`∀ x y, q x = q y -> A x = A y`) or an explicit separating coordinate `(q, c)` separating `{x, y}` (`ReportBoundary.lean`). | `ReportBoundary` gives constructive factorization through the equality kernel iff `A` is constant on every `q`-fiber; `witness_carrying_image_has_decoder` is fenced as a stronger input package rather than report-only recovery. |

---

#### 3. Running Discriminating Example `(x, y)` at `S(n)`

Transporting the Pre-Genesis pair `(x, y)` from [`ANA-000-PREGEN`](#part-vi-pre-genesis-ana-000-pregen) into `ANA-001-SN`:

- **Embedding into `ReportBoundary`:** Map `x` (licensed/live) and `y` (unlicensed/servo) to two inputs colliding under a 1-bit report `q(x) = q(y) = 0`, while the protected answer requires `A(x) != A(y)`.
- **Shared Old Report `R`:** `q(x) = q(y) = 0` (also invariant under swapping `{x, y}` in `CarrierBoundary.lean`).
- **Obstruction (`ReportBoundary.lean`):** Any post-processing `d ∘ q` returns `d(0)` on both `x` and `y`, failing `A(x) != A(y)`. Coarsening `q` cannot remove the collision, and storing `(q x, x)` (`SigmaRepImage.witness_carrying_image_has_decoder`) alters the input interface rather than decoding from `q` alone.
- **Required Repair (`Terms`):** Either add a separating coordinate `c` with `c(x) != c(y)` (for `cap(g) = g` and one-glyph-per-answer `g1_exact_threshold`, distinguishing `n` answers requires `>= n` glyph types) or switch to a declared multi-occurrence word policy (`2`-glyph delimited encoding, costing extra word length instead of fresh glyph types).

---

#### 4. Explicit `(Task, Allowed Reports, Comparison Class, Cost Measure)` Bounds & Five-Field Claim Cards

Every minimum or lower bound in `ANA-001` carries its full quadruple:

| Bound / Result | Task | Allowed Reports | Comparison Class | Cost Measure |
| --- | --- | --- | --- | --- |
| `first_four_terms_force_second_distinct_report` | Report empty repertoire then retained-repertoire count | Supplied report carrier under the 4 `FirstReports` terms | Carriers satisfying `Report`, `Retain`, `Preserve & Distinguish`, `Renew` | Distinct report elements (`>= 2`) |
| `ch03_counting_forces_minimal_lift` | Separate `Fin (n + 2)` from `Fin (n + 1)` | Injective codes under `HasCapacity cap` (`cap(g) = g`) | Admissible `LawfulLift`s with `zeroCost_surj` & `Resolves` | `addedGlyphs : Nat` (`= 1`, attained) |
| `g1_exact_threshold` (prose source `docs/ANA-001_Sn.md` §7 Policy 1 is absent) | Distinguish `n` distinct answers | Exactly one glyph per answer (`word length = 1`) | Total injections `Fin n -> Alphabet` | Alphabet size `|Alphabet| >= n` |
| `g3_binary_width_lower_bound` (`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`, formerly `lean4/SnArithmetic.lean`) | Distinguish `n` answers at fixed width `L` | Fixed-width binary words `Fin L -> Bool` (2-glyph alphabet) | Injections `Fin n -> (Fin L -> Bool)` | Word length `L >= ceil(log_2 n)` (lower bound; matching encoder constructs optimum) |
| `listRep_injective` / `one_glyph_words_exceed_identity_capacity` ([StageCapacityControls](../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean)) | Distinguish `m` values by length | Length-distinguished 1-glyph words (`a, aa, aaa`) | Unary word encoders (excluded from `HasCapacity id`) | Alphabet size `1` (word length unbounded) |
| `faithful_iff_proper`, `single_edge_minimum_two`, `c5_minimum_three` ([FiniteReportWidth](../../fm/lean/Aleph/0.2.1.3.0.FiniteReportWidth.lean)) | Separate demanded pairs `D(x, y)` | Finite proper colorings of demand graph `D` | Report maps satisfying `D(x, y) -> q(x) != q(y)` | Chromatic number (`2` on edge, `3` on 5-cycle `C5`) |
| Canonical coarsest refinement `q*(x) = (q(x), nu(x))` | Preserve fixed start `q` and resolve `nu` | Quotient-factoring reports `r` (`q = f o r`, `nu = g o r`) | Refinements anchored at the actual starting `q` | Realized image size `|im r| >= |im(q, nu)|` |
| 2-glyph prefix encoders (prose source `docs/ANA-001_Sn.md` §7 Policies 2, 5, 7, 9 is absent) | Injectively encode `Tally`, `BalInt`, `SnGauss`, `SnGaussRat` | Variable-length delimited words | Prefix-free encoders over `{0, 1}` | Alphabet size `2` (word length unbounded) |
| `SubsetSchedule` (`TowerPolicies.lean`) | Track backlog on subset-naming family | Declared initial seed `S_0` and subset-naming transitions | `SubsetSchedule` family only (fails arbitrary schedules) | Backlog `2^S - S` |

##### Five-Field Claim Cards (`ANA001-DEF-01`, `ANA001-FR-01`, `ANA001-FRM-01`, `ANA001-CNT-01`, `ANA001-ALG-01`, `ANA001-RB-01`)

###### Canonical `(C, S)` Obstruction-Guided Definition & Separated-Carrier Countermodel (`ANA001-DEF-01`)
- **Statement:** Under the `(C, S)` comparison-and-sameness discipline, $S(C(a, a)) \land \neg S(C(a, b)) \Longrightarrow a \neq b$ (`distinct_of_receipts`), and `RelO` / `EqO` block descent (`relO_blocks_respecting_factor`, `eqO_blocks_factor`). Defining $S^n := g(P_n)$ with $S^{n+1} = S^n + k_n$ (`S_additive`) under glyph retention separates glyph stock from structural growth (`zero_glyph_growth_step`, $k_n = 0 \not\Longrightarrow P_{n+1} = P_n$), while $X = \{A, B\}, r = \operatorname{id}_X$ supplies a countermodel showing witnessed difference does not generate an obstruction for every need (`separated_no_obstruction`, `separated_no_step`). `same_repair_different_rule` separates Rule I from a zero-glyph new operation on one `Bool` identity repair. `history_advances_le_image_gap` bounds `History.advances` by a supplied nodup card minus the length of a supplied initially separated list, under `ReportDec`. Under `EndogenousRegime` (`SnKernel`, `SnRenewal`), `(Tower, LengthSeparating, TowerExpressible)` is a sufficient package for `NovelSummary ∧ RenewAt` and unbounded `FreshChain` towers (`renewal_package_forces_novel_and_renew`, `renewal_unbounded`), not a necessary one; subsingleton/`Unit` carriers block `LengthSeparating ∧ TowerExpressible` (`mark_carrier_blocks_renewal`), and `consecutive_prefix_renews_without_pairwise_length_separation` renews `List.range` while `summary [] = summary [1]`. On a declared finite glyph universe (`SnAntiAdmission`), withdrawal is reversible at zero fresh cost while prohibition is permanent, `readmit_live` increases live stock by `surviving (live) 1 0` and leaves `fresh` unchanged, dependencies/protected glyphs are preserved, `live + retired ≤ fresh`, and demand erasure is not satisfaction.
- **Holds On (Terms):** Declared comparison `C`, sameness `S`, report `r`, need `q`, permitted response class $\mathcal A$, protection commitments, retention-preserving transitions (or declared finite `Spec G` event rules for prohibition/withdrawal/readmission), and `(Tower, LengthSeparating, TowerExpressible)` when invoking the sufficient `SnRenewal` package. The image-gap bound additionally requires `ReportDec`, an initially separated list, and a nodup card.
- **Extends / Discharges:** Unifies `ANA-000` `(C, S)` vocabulary with `ANA-001`'s $(P_n, g_n, \delta_n, m_{\mathcal A, c})$ formulation, discharges `Q-10` via [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean), narrows `Q-08` via [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean), and formalizes one declared finite `Q-09` calculus via [`fm/lean/Aleph/Core/1.9.ErasureLedger.lean`](../../fm/lean/Aleph/Core/1.9.ErasureLedger.lean).
- **Counterexamples / Excluded Scope:** `separated_no_obstruction`, `separated_no_step`, `mark_carrier_blocks_renewal`, `mark_sustains_first_step_only`, `mark_const_renews_without_novelty`, and `cm_drop_tower` / `cm_drop_novel_summary_self_containing` refute automatic continuation from `<>` / `Unit` or when any term of the sufficient package fails; `consecutive_prefix_renews_without_pairwise_length_separation` shows pairwise `LengthSeparating` is not necessary for one tower and does not replace the hypothesis of `tower_novel`; `apart_without_diagonal_no_distinct` blocks `a ≠ b` without `Same C S a a`; `Q-08` (deriving renewal terms from bare `<>`) stays `OPEN`; the case/obligation bridge from a renewed repertoire to the next stage is missing; and `SnAntiAdmission` does not assert uniqueness across alternative erasure calculi.
- **Proof and Receipt Pointers:** Compiled [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) (`lake build SnKernel`, exit `0`: `23` `[]`, `6` `[propext]`, `1` `[propext, Quot.sound]`), [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) (`lake build SnRenewal`, exit `0`: `2` `[]`, `1` `[propext]`, `13` `[propext, Quot.sound]`), and the 2026-12-12 [`fm/lean/Aleph/Core/1.9.ErasureLedger.lean`](../../fm/lean/Aleph/Core/1.9.ErasureLedger.lean) receipt (`22` `[]`, `7` `[propext, Quot.sound]`; file not rebuilt here) under `leanprover/lean4:v4.35.0` (`Init`-only). The two new logs contain `0 sorryAx` and no `Classical.choice`. `SnTheorems.old_image_base` reports `[propext]`. This is not a package-wide zero-`Classical.choice` count. [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) (`FirstAdmission`); [`fm/lean/Aleph/Core/5.5.CarrierAndMirror.lean`](../../fm/lean/Aleph/Core/5.5.CarrierAndMirror.lean) (`presentation_ne_of_receipts`); `Aleph.Teaching.related` / `Aleph.RelationLabels.ne_of_noSameness`, `Aleph.Obstruction.{O, O_blocks_factors}`, and `StageCapacityControls.{one_glyph_words_exceed_identity_capacity, zeroCost_can_gain_report_information}`; [`paper_claim_ledger.md`](paper_claim_ledger.md) (`ANA001-DEF`).

countermodel: The two-case presentation $X = \{A, B\}$ with $r = \operatorname{id}_X$ admits witnessed difference yet satisfies $\forall q, \nexists a, b : O_{r, q}(a, b)$ (`separated_no_obstruction`, `separated_no_step`). On the `Unit` mark carrier (`mark_carrier_blocks_renewal`), `LengthSeparating` and `TowerExpressible` cannot both hold; dropping any one of the three renewal terms yields `cm_drop_tower` (`[0, 1, 3]`), `mark_const_renews_without_novelty`, or `mark_sustains_first_step_only`.
obstructs: Inferring unconditional continuation or indefinite generation from bare `<>` / witnessed difference alone, equating zero fresh-glyph cost ($k_n = 0$) with unchanged presentation structure ($P_{n+1} = P_n$), or treating demand withdrawal as satisfaction.

###### First-Report Separation & Empty-Stage Lift Obstruction (`ANA001-FR-01`)
- **Statement:** Under all four first-admission terms on a supplied carrier, `first_four_terms_force_second_distinct_report` forces two distinct reports `r1 ≠ r0`, with the retained report still labelled `cZero` and the renewed report labelled `cOne`. The one-element carrier `cm_fa_drop_report_only_singleton` fails only the report term; retain, distinct, and renew hold. The empty carrier `cm_fa_drop_report_empty` fails both the report term and the renew term. The retain omission `cm_fa_drop_retain_external` fails only retain and does not state that `T_report` of the empty carrier equals itself. A zero-cost `LawfulLift` does not carry an empty expression stage to `Unit` (`ch03_empty_stage_blocks_zero_cost_to_unit`).
- **Holds On (Terms):** Supplied report and label carriers with `cZero ≠ cOne`, in [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) namespace `FirstAdmission`.
- **Extends / Discharges:** Keeps the empty carrier as the double failure of report and renew, and uses the one-element carrier to isolate the report term; hands off initial-admission specification to Open Question 1.
- **Counterexamples / Excluded Scope:** Does not construct the initial carrier from nothing (`ANA-000` `OWE-05` stays `OPEN`) and does not claim the 4-term bundle is globally shortest across alternative formulations.
- **Proof and Receipt Pointers:** `first_four_terms_force_second_distinct_report`, `cm_fa_drop_report_only_singleton`, `cm_fa_drop_report_empty`, `cm_fa_drop_retain_external`, and `ch03_empty_stage_blocks_zero_cost_to_unit` in [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean); [`paper_claim_ledger.md`](paper_claim_ledger.md) (`ANA001-FR`, `ANA001-FRM`). `docs/ANA-001_Sn.md` is absent.

countermodel: A one-element carrier emitting no initial report satisfies `Retain`, `Preserve & Distinguish`, and `Renew` (`cm_fa_drop_report_only_singleton`). The empty carrier fails both report and renew (`cm_fa_drop_report_empty`). Any inhabited `Expr'` blocks a zero-cost forgetting map into `Empty` (`ch03_empty_stage_blocks_zero_cost_to_unit`).
obstructs: Reading `FirstReports` as constructing a carrier from emptiness, or reusing `LawfulLift`'s total-forgetting map unchanged for initial admission.

###### Attained Cost-One Stage Lift & `SubsetSchedule` Boundary (`ANA001-FRM-01`)
- **Statement:** Under `cap(g) = g` and `zeroCost_surj`, `ch03_counting_forces_minimal_lift` attains exact added glyph cost `1` for lifting `Fin (n + 1)` to `Fin (n + 2)` while preserving prior expressions. Separately, `SubsetSchedule` bounds (`2^S - S`) apply only within the declared subset-naming family (`TowerPolicies.lean`).
- **Holds On (Terms):** Task = resolve `Fin (n + 2)`; allowed reports = `HasCapacity (fun g => g)`; comparison class = admissible `LawfulLift`s with `zeroCost_surj`; cost = `addedGlyphs` (and `SubsetSchedule` assumptions for `2^S - S`).
- **Extends / Discharges:** Separates `Framework.lean` stage capacity from `MSS-N` (`ANA-002-MSSN`) and keeps `ch03_bridge_tower_exact_obstruction`'s arbitrary-to-canonical transport explicitly open (Open Question 2).
- **Counterexamples / Excluded Scope:** `oracle_sum_cheat_blocked_by_zeroCost_surj` blocks smuggled `E ⊕ (E × Y)` capacity; `zeroGlyphStage` resolves `Bool` at `glyphCount = 0` when `HasCapacity` is absent; `SubsetSchedule` fails for arbitrary schedules outside its subset-naming family.
- **Proof and Receipt Pointers:** [`fm/lean/Aleph/0.8.3.1.0.PacketProfiles.lean`](../../fm/lean/Aleph/0.8.3.1.0.PacketProfiles.lean) and [`fm/lean/Aleph/0.1.5.5.0.LiftSchedules.lean`](../../fm/lean/Aleph/0.1.5.5.0.LiftSchedules.lean). `docs/ANA-001_Sn_Suite.zip` and `docs/ANA-001_Sn.md` are absent.

countermodel: Without `HasCapacity`, `glyphCount = 0` resolves `Bool` (`zeroGlyphStage`); without `zeroCost_surj`, `E ⊕ (E × Y)` resolves demands at cost `0`; outside the subset-naming family, schedules need not follow `2^S - S`.
obstructs: Promoting `ch03_counting_forces_minimal_lift` to arbitrary uncapacitated stages or promoting `SubsetSchedule` (`S(n+1) <= 2^{S(n)}`) to a general law for all symbol systems.

###### Consecutive Counting Tower vs. Arbitrary Repertoires (`ANA001-CNT-01`)
- **Statement:** In the consecutive preserved `Tally` construction (`tower n`), `repCount (tower n) = n` and `n ∉ tower n` (`repCount_tower`, `not_mem_tower`). For arbitrary repertoires, self-membership of the count can already hold (`{0, 1, 3}` has `repCount = 3 ∈ {0, 1, 3}`).
- **Holds On (Terms):** `Tally` inductive type (`empty`, `extend`), `Nodup` repertoire lists, and consecutive preserved admission (`Counting.lean`).
- **Extends / Discharges:** Refutes unrestricted "self-counting always forces growth" claims; establishes `g1_exact_threshold` for 1-glyph-per-answer encodings alongside 2-glyph variable-length encoders.
- **Counterexamples / Excluded Scope:** `{0, 1, 3}` refutes unrestricted non-membership; 2-glyph prefix coding refutes any assumption that growing value domains automatically force larger glyph alphabets.
- **Proof and Receipt Pointers:** [`fm/lean/Aleph/0.1.5.1.0.GeneratedTallyLaws.lean`](../../fm/lean/Aleph/0.1.5.1.0.GeneratedTallyLaws.lean). `docs/ANA-001_Sn_Suite.zip` and `docs/ANA-001_Sn.md` are absent.

countermodel: `{0, 1, 3}` has count `3` already inside `{0, 1, 3}`; variable-length unary prefix coding encodes all of `Tally` using only `2` glyph types.
obstructs: Inferring unbounded alphabet growth or forced new distinctions from arbitrary repertoires or value extensions without fixing syntax and capacity policies.

###### Arithmetic Extension Ladder & Heron Non-Contraction (`ANA001-ALG-01`)
- **Statement:** The constructive ladder `Tally -> BalInt -> SnGauss -> SnGaussRat` adjoins additive inverses, `i` (`i^2 + 1 = 0`), and nonzero inverses (`1/2`), with `neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image`, and `snGaussRat_no_sqrt_two` witnessing carrier absences, and `heron_step_residual` proving `(H(x))^2 - 2 = (x^2 - 2)^2 / (4 x^2)` for `x != 0`.
- **Holds On (Terms):** Explicit quotient constructions (`Integers.lean`, `GaussianIntegers.lean`, `GaussianRationals.lean`, and [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean)), explicit inverse data in `bInt_sufficient` (separate from `I_inv`), and nonzero `x ∈ Q(i)`.
- **Extends / Discharges:** Replaces overbroad zero-new-glyph impossibility names with exact image-absence theorems; separates algebraic identity from analytic convergence.
- **Counterexamples / Excluded Scope:** At `x = 1/10`, `H(1/10) = 201/20` and `|H(x)^2 - 2|` increases from `199/100` to `39601/400`; `Q(i)` contains no `sqrt(2)` and does not supply `R_Cauchy` or `C`; `TowerProfiles.zetaAt` is an arbitrary integer map with zero analytic/RH content.
- **Proof and Receipt Pointers:** [`fm/lean/Aleph/0.1.5.2.0.BalanceCompletion.lean`](../../fm/lean/Aleph/0.1.5.2.0.BalanceCompletion.lean), [`fm/lean/Aleph/0.1.5.3.0.GaussianIntegers.lean`](../../fm/lean/Aleph/0.1.5.3.0.GaussianIntegers.lean), [`fm/lean/Aleph/0.1.5.4.0.GaussianLocalization.lean`](../../fm/lean/Aleph/0.1.5.4.0.GaussianLocalization.lean), [`fm/lean/Aleph/0.8.3.1.0.PacketProfiles.lean`](../../fm/lean/Aleph/0.8.3.1.0.PacketProfiles.lean), and [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean). `docs/ANA-001_Sn_Suite.zip` and `docs/ANA-001_Sn.md` are absent.

countermodel: `x = 1/10` yields `H(1/10) = 201/20`, increasing the residual from `199/100` to `39601/400`; 2-glyph prefix encodings represent `BalInt`, `SnGauss`, and `SnGaussRat` without adding glyph types.
obstructs: Reading `heron_step_residual` as convergence, reading `I_inv` as already providing constructive inverse data, or conflating carrier extension with fresh glyph necessity.

###### Report Factorization & Running Pair `(x, y)` Collision (`ANA001-RB-01`)
- **Statement:** On `ReportBoundary.lean`, a decoder `d` with `A = d ∘ q` on the realized image exists iff `A` is constant on every `q`-fiber (`q(x) = q(y) -> A(x) = A(y)`). On the transported running pair `(x, y)` with `q(x) = q(y) = 0` and `A(x) != A(y)`, no post-processing of `q` recovers `A`.
- **Holds On (Terms):** Realized `q`-fibers and equality kernel of `q` (`ReportBoundary.lean`); separated from `SigmaRepImage` (`witness_carrying_image_has_decoder`) and swap-invariant readers (`CarrierBoundary.lean`).
- **Extends / Discharges:** Removes missing legacy shadow-factorization wrappers via six direct self-contained proofs; passes the `(x, y)` collision directly to `ANA-002-MSSN` and `ANA-003-GEN`.
- **Counterexamples / Excluded Scope:** `SigmaRepImage` stores `x` inside the input and therefore does not solve report-only decoding; swap-invariance blocks swap-invariant classifiers (`CarrierBoundary.lean`) while leaving equivariant targets admissible.
- **Proof and Receipt Pointers:** [`fm/lean/Aleph/Core/5.5.CarrierAndMirror.lean`](../../fm/lean/Aleph/Core/5.5.CarrierAndMirror.lean), [`fm/lean/Aleph/Core/5.5.CarrierAndMirror.lean`](../../fm/lean/Aleph/Core/5.5.CarrierAndMirror.lean), and [`fm/lean/Aleph/0.1.5.5.0.LiftSchedules.lean`](../../fm/lean/Aleph/0.1.5.5.0.LiftSchedules.lean). `docs/ANA-001_Sn_Suite.zip` and `docs/ANA-001_Sn.md` are absent.

countermodel: Running pair `(x, y)` with `q(x) = q(y) = 0` and `A(x) != A(y)` fails every decoder `d ∘ q`; bundling `x` in `SigmaRepImage` bypasses the report-only interface rather than solving it.
obstructs: Recovering dropped distinctions by post-processing `q` or treating `witness_carrying_image_has_decoder` as report-only recovery.

---

#### 5. Disposition of Earlier & Suite Results

| Result / Item | Status | Notes |
| --- | --- | --- |
| `OWE-05` external semantic license (`ANA-000`) | `OPEN` | `ANA-001` begins from supplied carriers/terms and does not derive them from `<>`. |
| `DER-04` (`MirrorNonIdentification`) | `QUALIFIED` | Two supplied assignments compared; `CarrierBoundary.lean` keeps invariant vs. equivariant readers distinct. |
| `TFQ-0520` (Postnikov `S(n)` identification) & `SnCarrier` formula | `REFUTED` | `snPi0 0 != snPi0 1` and `SnCarrier` mismatch against `1 + g + 3g^2` (tracked in [`ANA-003-GEN`](#part-ix-genesis-atlas-ana-003-gen) §3.3). |
| `SubsetSchedule` (`2^S - S`) | `QUALIFIED` | Bounded strictly to the declared subset-naming family (`TowerPolicies.lean`); fails for arbitrary schedules. |
| `heron_step_residual` | `QUALIFIED` | Algebraic identity only; `x = 1/10` witnesses non-contraction. |
| `neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image` | `QUALIFIED` | Renamed to reflect carrier absence rather than general glyph impossibility (2-glyph prefix codes exist). |
| `cm_fa_drop_report_only_singleton`, `cm_fa_drop_report_empty`, `cm_fa_drop_retain_external` | `PRESERVED` | Integrated in [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean). The one-element carrier fails only the report term. The empty carrier fails both report and renew. The retain omission fails only retain and does not state that `T_report` of the empty carrier equals itself. |
| `ANA001-DEF-01` certified-step `(C, S)` kernel, renewal terms, and anti-admission calculus (`SnKernel.lean`, `SnRenewal.lean`, `SnAntiAdmission.lean`) | `COMPILED` (`Q-10` `DISCHARGED`; `Q-09` `FORMALIZED` for declared `Spec G`; `Q-08` `OPEN` from `<>`) | `lake build SnKernel` exit `0` (`30` prints: `23` `[]`, `6` `[propext]`, `1` `[propext, Quot.sound]`; log has `0 sorryAx` and no `Classical.choice`). `lake build SnRenewal` exit `0` (`16` prints: `2` `[]`, `1` `[propext]`, `13` `[propext, Quot.sound]`; same). `SnAntiAdmission` remains the 2026-12-12 receipt (`22` `[]`, `7` `[propext, Quot.sound]`). |
| `ANA-001` Open Questions `Q-01..Q-07` | `OPEN` | `Q-01` is two questions. A weaker-map extension of an empty carrier can be expressed with supplied host structure. Whether `<>` itself generates the initial admission stays open. `Q-03` stays the missing bridge from repertoire growth to the next case population; the compiled bound is `history_advances_le_image_gap`, not a bare `\|X\| - \|im r_0\|` on every history. `Q-06` names the decoder constructions in §6.1 and still lacks constructive representative selection when no section, complete listing, or source witness is supplied. The other open items are arbitrary-stage transport in `ch03_bridge_tower_exact_obstruction`, multi-stage assembly, rival grammar lower bounds, `bInt_sufficient` vs `I_inv`, and analytic completion. `docs/ANA-001_Sn.md` is absent. |
| `ANA-001` Open Questions `Q-08..Q-10` | `OPEN` (`Q-08`); `FORMALIZED (DECLARED FINITE CALCULUS)` (`Q-09`); `DISCHARGED` (`Q-10`) | `Q-08` stays open from `<>`. The three-term package is sufficient, with omission countermodels, and pairwise `LengthSeparating` is not necessary for `prefixSummaryRegime`'s `List.range` tower. `Q-03` has the image-gap handoff `history_advances_le_image_gap` and still lacks a certified bridge from repertoire growth to the next stage's cases or obligations. `Q-09` remains the declared finite `Spec G` calculus. `Q-10` is discharged by [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean). |

---

#### 6. Verification Summary & Next Priorities

`docs/ANA-001_Sn_Suite.zip` is absent from this tree, so `verification/receipt.json` is not a live file. A historical note recorded a Lean `4.33.0` pass; this pass does not recheck that receipt. Do not unpack a missing zip into `code/`. Present code entry points are [`src/aleph/src/sn_kernel.rs`](../../src/aleph/src/sn_kernel.rs) and [`src/aleph/tests/ported_sn_kernel.rs`](../../src/aleph/tests/ported_sn_kernel.rs). Separately, [`fm/lean/lakefile.toml`](../../fm/lean/lakefile.toml) integrates the 9-module `SnPresentation` Lake package (`SnSyntax.lean`, `SnCarrier.lean`, `SnTheorems.lean`, `SnOffImage.lean`, `MirrorWitnessTransport.lean`, [`SnArithmetic.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean), [`SnKernel.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean), [`SnRenewal.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean), and [`SnAntiAdmission.lean`](../../fm/lean/Aleph/Core/1.9.ErasureLedger.lean)) under `leanprover/lean4:v4.35.0` (`Init`-only for §§1–6). This pass does not claim that the whole package has zero `Classical.choice`. The audits actually run are: `lake build SnKernel` exit `0` (`30` `#print axioms` lines: `23` `[]`, `6` `[propext]`, `1` `[propext, Quot.sound]`; `0 sorryAx`; the log, which replays `SnArithmetic`, contains no `Classical.choice`); `lake build SnRenewal` exit `0` (`16` lines: `2` `[]`, `1` `[propext]`, `13` `[propext, Quot.sound]`; `0 sorryAx`; no `Classical.choice` in that log); and the `SnTheorems` / `SnOffImage` replay, where `SnTheorems.old_image_base` reports `[propext]` after the `decide_eq_true` proof, and the `SnOffImage` prints are `old_image_base'` `[propext]`, `sectionLift_injective` `[propext]`, and `accepted_only_from_section`, `nonDescent_iff_off_image`, `retraction_stage_strict`, `inImage_iff` `[propext, Quot.sound]`. `SnAntiAdmission` was not rebuilt; its 2026-12-12 receipt remains `29` declarations (`22` `[]`, `7` `[propext, Quot.sound]`). `docs/ANA-001_Sn_Suite.zip` is absent. Do not unpack it into `code/`. Present code entry points are [`src/aleph/src/sn_kernel.rs`](../../src/aleph/src/sn_kernel.rs) and [`src/aleph/tests/ported_sn_kernel.rs`](../../src/aleph/tests/ported_sn_kernel.rs).

**Next Mathematical Slice Targets** (`docs/sn_definition_and_review_notes.md` is absent):
1. Keep `(P_n, g_n, delta_n, m_{A,c})` notation aligned with the integrated header of [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean), which assigns `ANA-001` to `S(n)` on `leanprover/lean4:v4.35.0`.
2. Define a single certified demand-response record (starting presentation, demand, permitted responses, preservation terms, resolving witness, and lower-bound certificate).
3. Connect obstructed starting stages directly to their canonical repairs (`Q-02`).
4. Assemble a finite multi-stage development tracking domain transport and retained obligations (`Q-03`). `history_advances_le_image_gap` bounds advances on a fixed case type, including zero-glyph advances. The missing piece is a certified account of how `SnRenewal`'s repertoire growth changes the next stage's cases or obligations. The local optimality form remains: *"This obstruction, at this presentation, is resolved by this lawful extension, and every cheaper permitted response fails."*
5. `Q-08` remains open from bare `<>`. `(Tower, LengthSeparating, TowerExpressible)` is a sufficient package with omission countermodels. `consecutive_prefix_renews_without_pairwise_length_separation` shows that full pairwise `LengthSeparating` is not necessary for one tower; it does not replace the hypothesis of `tower_novel`. Integrating `SnAntiAdmission.Spec` events with `SnKernel.Step` histories stays future work beyond the declared finite `Q-09` model.

---

#### 6.1 Canonical scope for the arithmetic and the grammar

`S(n)` in this paper is the obstruction-guided development of presentations. `P_n` is the stage presentation. `S^n = g(P_n)` is its glyph stock, and `k_n` is the fresh-glyph increment when a feasible response exists. Inside that development, how many distinctions the task demands, how many glyph types the alphabet allows, and how many glyph occurrences a word uses stay separate counts. `S(n)` is not `MSS-N`. A local minimum fixes the starting presentation, the permitted responses, the comparison, and the cost. When no permitted response resolves the demand, `m_{A,c} = +∞`, and that infimum does not supply a `k_n`. An encoder that leaves the need unchanged is not a repair, and a repair is not thereby minimal. `EvolutionStep.minimalLift` requires `0 < k`, which is narrower than the zero-glyph identity repair in §1.3.

`empty_expr_no_lawful_lift_to_unit` says an `Empty` expression stage has no `LawfulLift` onto a stage whose expression type is `Unit`, because `forget` would have to send `()` into `Empty`. That is the first-admission boundary of this contract. It is not a glyph-cost lower bound.

`Q-01` is two questions. A weaker-map extension of an empty carrier can be expressed with supplied host structure: `Empty.elim` sends `Empty` into a supplied inhabited host, and a map into `Option Empty` can be constantly `none`. That description is host structure. It is not a theorem that `<>` generates the initial admission. In [`0.1.5.0.0.ReportCapacity.lean`](../../fm/lean/Aleph/0.1.5.0.0.ReportCapacity.lean), `empty_expr_no_lawful_lift_to_unit` refuses every `LawfulLift` from `{ glyphCount := 0, Expr := Empty, rep := id }` to `{ glyphCount := 1, Expr := Unit, rep := Empty.elim }`, because `forget` would send `()` into `Empty`. The file comment calls this a limitation of the transition contract, not a glyph-cost lower bound. [`Aleph.EmptyCarrier.no_report_in_empty_expr`](../../fm/lean/Aleph/0.0.0.0.0.Mark.lean) says there is no map `Unit → Empty`. `Aleph.EmptyCarrier.Presentation` is `Empty` and `Aleph.Mark.Presentation` is `Unit`. `presentation_not_empty_carrier` says those carriers are not equal, and the module comment says no declaration in that file identifies them or sends one to the other. [`lawfulLift_retract_off_image_none`](../../fm/lean/Aleph/0.1.5.5.0.LiftSchedules.lean) says a supplied `LawfulLift`'s `retract` is `none` off the embed image. [`drop_report_only_boundary`](../../fm/lean/Aleph/0.2.0.1.4.InitialReportBoundary.lean) is a one-point `Unit` system on which `T_report` fails while `T_retain`, `T_distinct`, and `T_renew` hold. [`SnOffImage`](../../fm/lean/Aleph/Core/5.4.SnSyntaxDescent.lean) concerns retraction off `sectionLift` images. None of these declarations says that `<>` generates the initial admission. That second question stays open.

`ch03_counting_forces_minimal_lift` takes one `n` and one `repS : Fin (n + 2) → Fin (n + 1)` and, under `HasCapacity id`, exhibits one `EvolutionStep.minimalLift` with `k = 1`. It does not say that every policy has added glyph cost 1.

On the declared grammar, `L_item_minimum` and `F_item_minimum` attain item count 2, and `L_lex_minimum` and `F_lex_minimum` attain lex cost `(2, 1)`. `L_tied_minimum` attains item count 2 at every positive form arity, and those regimes are not one isomorphism class. The sealed count of three `L` classes and five `F` classes is a bounded executable result under `max_items = 2` and `max_arity = 2`. It was not replayed in this session. It is not an unrestricted Lean enumeration, and it is not a consequence of the S(n) arithmetic ladder.

`neg_one_not_in_tally_image` says this tally embedding misses minus one. It is not a lower bound over all encoders. `heron_step_residual` is the identity `(H(x))^2 - 2 = (x^2 - 2)^2 / (4 x^2)` for `x ≠ 0` in this `Q(i)`. Its docstring records that identity and the example `x = 1/10`, where `H(x) = 201/20` and the absolute residual grows from `199/100` to `39601/400`. It does not claim contraction or convergence. Questions `Q-01` through `Q-07` stay `OPEN`. `Q-01`'s foundational half and `Q-06`'s remaining selection problem stay open with them. The signed-prime-sum appendix below is external to the ladder. Its cited replay files are not in this checkout.

`Q-06` already has these constructions. [`realized_fiber_decode_iff`](../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) says a decoder on `RealizedReportFiber pi` recovers `need` if and only if `need` is constant on report fibers. The reverse direction uses `Quotient.lift`. [`subtype_decoder_of_section`](../../fm/lean/Aleph/0.2.1.3.2.ImageFactorBridge.lean) builds a `SubtypeImage` decoder from a supplied section and fiber constancy, with no choice. [`subtype_decoder_iff_fiber_constant`](../../fm/lean/Aleph/0.2.1.3.2.ImageFactorBridge.lean) is that biconditional; the reverse uses `Classical.choose`, and the file comment says it is not a total decoder on the report codomain. [`Aleph.Obstruction.Factors`](../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) is existence of a total `d : R → Q`. [`factor_implies_constant_not_converse`](../../fm/lean/Aleph/0.2.1.3.2.ImageFactorBridge.lean) shows fiber constancy of `emptyReport` into `Unit` does not yield `Factors`. [`PreMssnListed.listed_factor_exists`](../../fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean) and the `listed_factor_exists` in section `ListedHistory` of [`Aleph.LicensedFrames`](../../fm/lean/Aleph/0.4.2.1.0.LicensedFrames.lean) each build `factor : ReportImage report → S` from a complete listing, `DecidableEq`, and fiber constancy, with no choice. [`witness_carrying_image_has_decoder`](../../fm/lean/Aleph/0.1.5.5.0.LiftSchedules.lean) decodes `SigmaRepImage`, whose input already contains the source witness, so the file comment says fiber constancy is not required. The constructive selection problem that remains is a representative for an arbitrary realized report when no section, no complete listing, and no source witness is supplied. `Q-06` is not closed.

Aleph is the located owner of these files, which exist: [`0.2.0.0.0.ReportTerms.lean`](../../fm/lean/Aleph/0.2.0.0.0.ReportTerms.lean), [`0.2.0.1.4.InitialReportBoundary.lean`](../../fm/lean/Aleph/0.2.0.1.4.InitialReportBoundary.lean), [`0.1.5.0.0.ReportCapacity.lean`](../../fm/lean/Aleph/0.1.5.0.0.ReportCapacity.lean), [`0.1.1.0.0.GeneratedCounting.lean`](../../fm/lean/Aleph/0.1.1.0.0.GeneratedCounting.lean), [`0.1.1.1.0.TallyArithmetic.lean`](../../fm/lean/Aleph/0.1.1.1.0.TallyArithmetic.lean), [`0.1.5.1.1.FreeAdditiveTally.lean`](../../fm/lean/Aleph/0.1.5.1.1.FreeAdditiveTally.lean), [`0.1.5.2.0.BalanceCompletion.lean`](../../fm/lean/Aleph/0.1.5.2.0.BalanceCompletion.lean), [`0.1.5.3.0.GaussianIntegers.lean`](../../fm/lean/Aleph/0.1.5.3.0.GaussianIntegers.lean), [`0.1.5.4.0.GaussianLocalization.lean`](../../fm/lean/Aleph/0.1.5.4.0.GaussianLocalization.lean), [`0.1.5.5.0.LiftSchedules.lean`](../../fm/lean/Aleph/0.1.5.5.0.LiftSchedules.lean), [`0.1.5.5.1.StageCapacityControls.lean`](../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean), and [`0.0.0.0.3.Obstruction.lean`](../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean). Located ownership is not declaration-by-declaration equivalence. The `namespace SnCarrier` body in [`fm/lean/Aleph/Core/5.4.SnSyntaxDescent.lean`](../../fm/lean/Aleph/Core/5.4.SnSyntaxDescent.lean) matches the body in [`0.4.4.0.123.SnCarrier.lean`](../../fm/lean/Aleph/0.4.4.0.123.SnCarrier.lean) (93 lines). The `namespace SnPresentation` body in [`fm/lean/Aleph/Core/5.4.SnSyntaxDescent.lean`](../../fm/lean/Aleph/Core/5.4.SnSyntaxDescent.lean) matches the body in [`0.4.4.0.124.SnSyntax.lean`](../../fm/lean/Aleph/0.4.4.0.124.SnSyntax.lean) (128 lines). The files are not byte-identical: the Aleph copies add import banners. Paper-local [`SnTheorems.old_image_base`](../../fm/lean/Aleph/Core/5.4.SnSyntaxDescent.lean) uses `decide_eq_true`. [`0.4.4.0.125.SnTheorems.lean`](../../fm/lean/Aleph/0.4.4.0.125.SnTheorems.lean) still uses `beq_self_eq_true` in that proof. The proof is not ported here.

The running obstruction pattern is equal report and unequal need. The counting lift above is a different contract. It is not the Pre-Genesis indexed pair.

#### 7. A signed prime sum at modulus one

The Gaussian-smoothed signed prime sum in this section is not derived from $S(n)$. It is a downstream application.

*(Separate classical analytic appendix. It does not extend the `#print axioms` audits of §6, and it does not restore a package-wide `0 Classical.choice` claim for the integrated §§1–6 library.)*

**Statement** The centered prime sum at modulus one is uniformly bounded for every real cutoff $u\ge0$. With $G(v)=e^{-v^2/4}/\sqrt{4\pi}$ the result is

$$
D(u)=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}G(u-\log n)
-\int_1^\infty \frac{G(u-\log x)}{\sqrt x}\,dx,
\qquad \sup_{u\ge0}|D(u)|<\infty .
$$

**Holds On (Terms)** We use the zeta specialization of Alpöge’s proof of Dirichlet GRH, in Sernau’s compact edition (Lean `4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, endpoints `riemannHypothesis` and `riemannZeta_eq_zero_re` in `grh-compact/src/Main.lean`, standard axioms `propext`, `Classical.choice`, and `Quot.sound`). This classical analytic scope is separate from the archived §§1–6 `ANA-001` `S(n)` suite (`0 Classical.choice`). The imported conclusion places every nontrivial zeta zero on $\Re s=1/2$. The remaining analytic inputs are the Gaussian explicit formula and the classical zero count with multiplicity.

The arithmetic saving in the imported proof enters earlier. Two estimates of the same Gram covolume cancel a common height and give `star_inequality`, $m\,\mathrm{remainder}\le (\log b)^2\,\mathrm{budget}$. The choice of scale and an estimate on a window turn this into a one-sided bound $x^{-1/2+8\varepsilon}$ for the proof’s normalized `primeError` at all sufficiently large $x$, for its admissible parameters and $0<\varepsilon<1/100$. The analytic criterion converts that bound into nonvanishing to the right of $1/2$. We use its zeta consequence here. [Covolume comparison, scale and nonvanishing in Lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L117-L204)

**Discharges / Extends** Write each distinct nontrivial zero as $\rho=1/2+i\gamma$ with multiplicity $m_\rho$. The explicit formula gives, uniformly for $u\ge0$,

$$
D(u)=-\sum_{\rho}m_\rho e^{-\gamma^2}e^{i\gamma u}+O(e^{-u}).
$$

Each phase has modulus one. The number of zeros up to height $T$, counted with multiplicity at both signs, is $O(T\log(2+T))$ for $T\ge2$. Hence $\sum_\rho m_\rho e^{-\gamma^2}<\infty$, which gives the uniform bound. In particular $\int_N^{N+1}|D(u)|^2\,du=O(1)$ on **every** integer window $N\ge0$. The appendix derives the corresponding bounds for the signed additive shifts and the Möbius sum.

**Counterexamples / Excluded Scope** The laboratory’s independent route asks whether a direct estimate from the prime weights recovers boundedness without invoking the critical-line theorem. A finite divisor test cannot establish such an estimate.

countermodel: Beyond any finite set of probed primes, replace $\log p$ by $2^{-p}\log p$ at each power of $p$. All probed divisor identities survive, while the prime-only mass stays bounded.

obstructs: Agreement on finitely many probes cannot identify the genuine weights throughout an unbounded range of cutoffs.

**Lean / Rust / Receipt Pointers** Separate scope from the §§1–6 `S(n)` archive receipt above; the recorded Rust kernel comparison checks the five public critical-line endpoints against Mathlib (`propext`, `Classical.choice`, `Quot.sound`). The Gaussian formula and its window consequences are derived here in prose. Checked theorem and terms: `experiments/riemann_hypo/docs/grh-replay.md` (not present in this checkout); Rust kernel receipt: `experiments/riemann_hypo/docs/grh-rust-replay.json` (not present in this checkout). `docs/signed_sum_audit.md` is absent. Present code entry points elsewhere in this package are [`src/aleph/src/sn_kernel.rs`](../../src/aleph/src/sn_kernel.rs) and [`src/aleph/tests/ported_sn_kernel.rs`](../../src/aleph/tests/ported_sn_kernel.rs). They are not this analytic appendix.

---

#### 8. Claim-Hygiene Summary

1. **What it supports:** The Aleph statements named in [`../canonical_aleph_claim_crosswalk.tsv`](../documentation/anomalon_cosmos/canonical_aleph_claim_crosswalk.tsv) for empty-expression refusal, one counting lift under `HasCapacity id`, the declared grammar minima, the tally-image gap, and the Heron identity, together with the compiled `(C, S)` certified-step kernel in [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) (`30` `#print axioms` lines, discharging `Q-10`), the sufficient `Q-08` renewal package and the prefix-summary example in [`fm/lean/Aleph/Core/1.8.CapacityGenerator.lean`](../../fm/lean/Aleph/Core/1.8.CapacityGenerator.lean) (`16` `#print axioms` lines: `2` `[]`, `1` `[propext]`, `13` `[propext, Quot.sound]`), `history_advances_le_image_gap` under `ReportDec` and a supplied separated list, and the `Q-09` declared finite prohibition/withdrawal/readmission calculus in [`fm/lean/Aleph/Core/1.9.ErasureLedger.lean`](../../fm/lean/Aleph/Core/1.9.ErasureLedger.lean) (2026-12-12 receipt: `29` audited declarations: `22` `[]`, `7` `[propext, Quot.sound]`; not rebuilt here). The new `SnKernel` and `SnRenewal` logs have `0 sorryAx` and no `Classical.choice`. `SnTheorems.old_image_base` reports `[propext]`. `MSS-N` stays a different track. §7 stays an external appendix.
2. **What it does not support:** Derivation of `ANA-000` carriers from emptiness, the claim that `<>` generates the initial admission, general positive-glyph lower bounds across unrestricted encodings, `SubsetSchedule` bounds outside its subset-naming family, convergence of Heron iteration, a package-wide `0 Classical.choice` claim for the integrated §§1–6 library, constructive `0 Classical.choice` status for §7, unpacking the absent `docs/ANA-001_Sn_Suite.zip` into `code/`, any derivation of `(Tower, LengthSeparating, TowerExpressible)` or `NovelSummary`/`RenewAt` from bare `<>` (`Q-08`), necessity or uniqueness of that 3-term package, replacement of `tower_novel`'s `LengthSeparating` hypothesis, a bare `|X| - |im r_0|` bound on every `History`, a certified bridge from repertoire growth to the next stage's cases or obligations, closure of `Q-06`, identification of `SnKernel` feasibility with `LawfulLift`, or uniqueness of the declared `SnAntiAdmission` calculus across alternative erasure rules.
3. **Narrowest defensible claim:** The crosswalk gives the canonical Lean statements and their declared terms. Under `leanprover/lean4:v4.35.0` (`Init`-only), `SnArithmetic.lean` establishes the first-report countermodels, `SnKernel.lean` establishes the `(C, S)` certified-step kernel, the two-policy Rule I example, the separated countermodel, and `history_advances_le_image_gap` (`Q-10` discharged; `Q-03` still open), `SnRenewal.lean` establishes the sufficient `(Tower, LengthSeparating, TowerExpressible)` implications, the omission countermodels, and one tower that renews without pairwise `LengthSeparating` (`Q-08` still open from `<>`), and `SnAntiAdmission.lean` establishes the declared finite `Spec G` prohibition/withdrawal/readmission properties, including `readmit_live` (`Q-09`); `Q-01` through `Q-08` remain open, and the identification `MSS-2 = S(2)` remains refuted.
4. **Next test needed:** `docs/ANA-001_Sn_Suite.zip` is absent. Do not unpack it into `code/`. Present code entry points are [`src/aleph/src/sn_kernel.rs`](../../src/aleph/src/sn_kernel.rs) and [`src/aleph/tests/ported_sn_kernel.rs`](../../src/aleph/tests/ported_sn_kernel.rs). `Q-01` stays two questions: a weaker-map extension of an empty carrier can be expressed with supplied host structure, and whether `<>` itself generates the initial admission stays open. `Q-02` (stage-to-canonical repair transport), `Q-03` (the repertoire-growth bridge), `Q-06` (constructive representative selection without a supplied section, listing, or source witness), and `Q-08` (derivation from `<>`) stay open.


## Part VIII: MSS-N (ANA-002-MSSN)

Historical source: `papers/mssn.md` (consolidated from `ANA-002-MSSN`; original claim statuses preserved without promotion; `AuthorityEffect: None`).

### ANA-002: MSS-N — Atlas Grammars, Circulation Rows, Horizon Stabilization, and Endogenous Limits

- **Level ID:** `ANA-002`
- **Status:** `ACTIVE / SOURCE-POPULATED` (synthesized from `dag/derivations/05_mssn_sn/tfq_0528..0535` and `ANA-003-GEN/lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean` (historical path, retired -> `fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean`). `education/README.md` is absent. Canonical targets are [`fm/lean/lakefile.toml`](../../fm/lean/lakefile.toml), [`src/aleph/src/grammar_codec.rs`](../../src/aleph/src/grammar_codec.rs), [`src/aleph/Cargo.toml`](../../src/aleph/Cargo.toml), and ``docs/mssn_levels.md`` (historical path `docs/mssn/mssn_levels.md`, absent at `HEAD`). The 101-row catalogue is not compressed here.)
- **Depends On:** None as a proof. Previous papers are [`ANA-000-PREGEN`](#part-vi-pre-genesis-ana-000-pregen) and [`ANA-001-SN`](#part-vii-sn-ana-001-sn). Reading order is not a proof dependency. Reusable mathematics is `fm/lean/Aleph`. This atlas does not become that owner by specifying a row.
- **Canonical Reading Path:** [Cosmos Index](../documentation/anomalon_cosmos/README.md) · Previous: [`ANA-001-SN`](#part-vii-sn-ana-001-sn) · Next: [`ANA-003-GEN`](#part-ix-genesis-atlas-ana-003-gen) · Ledger: [`paper_claim_ledger.md`](paper_claim_ledger.md)
- **Holds On (Terms):** Explicitly bounded finite horizons, declared EBNF starts over `Gamma38`/`Sigma36`, eight-dimension grammar/semantic separation, Ascent Triad tags (`declared successor`, `candidate lift`, `licensed lift`), and `Ch04` `DynamicSystem` / `ReplySystem` contracts; grammar recognition, decoding and semantic validity are separate obligations
- **Education Strand:** `education/README.md` is absent. Canonical entry points are [`src/aleph/src/grammar_codec.rs`](../../src/aleph/src/grammar_codec.rs) (consolidated from historical `code/check_mssn.py`) and [`fm/lean/Aleph/Core/6.0.MssnAlgebraAndQuantum.lean`](../../fm/lean/Aleph/Core/6.0.MssnAlgebraAndQuantum.lean).
- **AuthorityEffect:** None.

---

#### 1. Core Scope: Why `MSS-N` Is Separate from `S(n)` (`MSS-2 != S(2)`)

`ANA-001-SN` studies **`S(n)`**: stage capacity, counting, `ReportBoundary` collisions, and algebraic carrier extensions (`Tally -> BalInt -> SnGauss -> SnGaussRat`). **`ANA-002-MSSN` houses `MSS-N` (Minimum Symbol System)** as a strictly separate track:

1. **External Specification Atlas (`TFQ-0528`):** `MSS-N` is an externally designed 101-row specification atlas (`MSS-0`..`MSS-100`), a side branch and not the next Genesis stage. The theorem that exists is `mss2_ne_s2_base` in [`Ch03_SnMssnCapacity.lean`](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean): for every `g`, `carrierCard 2 ≠ baseCard g`, where `carrierCard 2 = 2` and `baseCard g = 1 + g + 3 * g * g`. That refutes this cardinality identification. It does not refute every mathematical realization called MSS-2 against every presentation called `S(2)`. Atlas coverage `C(N)` counts specified rows; licensed depth `D(k)` counts an unbroken chain of machine-checked lift records. Until a licensed lift is attested, `D = 0` regardless of `C(100)`. No row-to-certificate proof was found in this reconciliation, so `D = 0` stays.
2. **Ascent Triad (`TFQ-0529`):** Three evidence states stay strictly separate: `declared successor != candidate lift != licensed lift`. [`evaluate_two_boxed_laws_gate`](../../src/aleph/src/cochain_obstruction.rs) (consolidated from historical `code/rust/src/obstruction_detector.rs`, retired 2026-12-27) counts `targeted_obstructions` for which `state.obst_p` is true on the supplied old state, and, when `verified_retraction` has already passed, returns `retraction_verified: true`. It does not receive a resulting presentation. It is a metadata checker. Fields were not renamed. A `licensed lift` requires exhausted repairs, a minimized extension, a verified retraction, and a passing host replay.
3. **Four-Layer Separation:**
   - *Formal distinction:* `Gamma38`/`Sigma36`, `SameReportTree`, `obsTrajectory`, `MssnObstructionDetector` (`obstP_factors`), and `d0` circulation vanishing.
   - *Structural obstruction:* `MSS-2 != S(2)`, `no_scalar_potential_for_unit_flux`, `strict_horizon_separation`, `no_adaptive_strategy_recovers_both_complementary_bits`, `disturb_no_xor_recovery`, `structural_limit_B_survives_all_self_improvement`, and `mirror_pooling_cannot_recover_handedness`.
   - *Operational specification:* 8 declared grammar/semantic dimensions (`TFQ-0530`), 22 explicit EBNF starts (`TFQ-0531`), lexical vs. context-free vs. semantic side conditions (`TFQ-0532`), Rows 1–6 (`TFQ-0533`), and `MSS-8` / `MSS-18` exact verifier targets (`TFQ-0535`).
   - *Performed witnessing:* [`src/aleph/src/grammar_codec.rs`](../../src/aleph/src/grammar_codec.rs) (consolidated from historical `code/check_mssn.py`) is built and tested in `src/aleph`. `education/` is absent. [`fm/lean/Aleph/Core/6.0.MssnAlgebraAndQuantum.lean`](../../fm/lean/Aleph/Core/6.0.MssnAlgebraAndQuantum.lean) and [`7.1.GenesisCapacityAndHorizon.lean`](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) are the canonical Lean locations named here.

---

#### 2. Stepwise Transitions (`Terms` Stated at First Need)

| Transition | (1) Old Report | (2) Failed Demand | (3) Counterexample Exposing Failure | (4) Proposed Change (`Terms` at First Need) | (5) Argument That the Change Works |
| --- | --- | --- | --- | --- | --- |
| **T1. Atlas Coverage vs. Ascent Triad** (`TFQ-0528`–`0529`) | Row count `C(100)` or `CandidateLift` / `COMPUTED` level flag. | Treat row enumeration (`MSS-0..100`) or candidate metadata as an attested lift (`D >= 1`) or identify `MSS-2` with `S(2)`. | `MSS-2 != S(2)` (post hoc crosswalks disagree between `S(2)` and `S(3)`), and `D = 0` holds across all `101` rows despite `C(100)`. | **First-need `Terms`:** Ascent Triad tags (`declared successor`, `candidate lift`, `licensed lift`) requiring exhausted repairs + minimized extension + verified retraction + passing host replay for `licensed`. | Separates specification targets from verified lifts (`D = 0` stays honest), preventing `C(N)` or `snImport`/`mssnImport` (`sn_import_does_not_derive_apart`) from masquerading as derived lifts. |
| **T2. Alphabet, 22 Starts & Recognition != Decoding** (`TFQ-0530`–`0532`) | Unqualified glyph string `"<>"` or unlabelled parse `"a:1/0>b:2"`. | Treat syntactic acceptance as unique decoding or semantic validity (`1/0` well-defined, balanced brackets required in `raw_glyphs`). | `a>b>c>a` passes `raw_glyphs`/`label_path`/`glyph_path` and fails `suffix_path`; `a0>b2>c1>a0` passes `suffix_path` and fails `glyph_path`; `MSSN_020` (`a:1/0>b:2`) parses in `scalar_path` despite division by zero; `MSSN_023` (`a>2<b`) fails `edge_weight_path`. | **First-need `Terms`:** Separate `Gamma38` (`26` lowercase + `10` digits + `<`, `>`) from `Sigma36`; declare all `8` grammar/semantic dimensions; name explicit public start (`22` starts); classify side conditions as lexical, context-free, or semantic. | Naming the explicit start removes multi-reading collisions, and separating recognition/AST/decoding/evaluation keeps `a:1/0` syntax acceptance from certifying arithmetic validity. |
| **T3. Rows 1–6, Circulation Obstruction & `l^1` vs. `l^2` Hodge** (`TFQ-0533`–`0535`) | Single-stage packet or unsigned `PState` observation list without circulation audit or norm distinction. | Claim scalar potential repair on a 3-cycle flux `x = (1, 0, 0)`, conflate `l^1` cut with `l^2` Hodge split, or credit unimplemented evaluator labels. | `Aleph.CyclePeriod.period_comp_d0_zero` says `period (d0 f) = 0` for the three-edge maps. `nonzero_period_not_exact` says `twistedOneCochain` has nonzero period and is not exact. That is not an H¹ theorem and not a license for an MSS row. `MSS-8` (`l^1`) and `MSS-18` (`l^2`) stay `NOT_PORTED` and are not the same row. | **First-need `Terms`:** The cycle maps `d0` and `period` on `Fin 3`. Rows 1–6, `MSS-8`, and `MSS-18` still need their own certificates. | The printed axioms of those two cycle theorems are `propext` and `Quot.sound`. `ConcentricDispatcher` and `HodgeProjector` stay unimplemented. |
| **T4. Static Lookahead -> Finite Horizon `T+1` & One-Copy Disturbance** (`Ch04` `GCA-C4-01..04`) | Depth-`1` or depth-`T` `SameReportTree` / 1-copy `ReplySystem` readout. | Predict next state from current report (`no_static_next_predictor`), distinguish `(false, 0)` from `(true, 0)` on `horizonSys T` in depth `<= T`, or recover `x_0 XOR x_1` from one copy of `disturbSys`. | `SameReportTree (horizonSys T) (T+1) (false, 0) (true, 0)` blinds every depth-`<= T` adaptive strategy (`strict_horizon_separation`); `compSys` erases complementary bit; every fixed `ReplyTree` meets a colliding XOR pair `(zeroPair, lostInput s)` (`disturb_no_xor_recovery`). | **First-need `Terms`:** `(task = separate (false, 0) vs (true, 0) on horizonSys T, allowed reports = DynamicSystem.rep, comparison class = AdaptiveStrategy Unit Bool Bool d, cost = query depth d)`; non-erasing multi-copy supply for joint/XOR recovery. | Depth `T + 1` (`runUnitsAndRead (T + 1)`) strictly separates `(false, 0)` and `(true, 0)` (`strict_horizon_separation`); `SameReportTree <-> obsTrajectory` characterizes exact finite-horizon equivalence without hidden lookahead. |
| **T5. Passive Probe -> Endogenous Calibration vs. Structural Blind Spots** (`Ch04` `GCA-C4-05..06`) | Passive `NoBuildAction` policy on `ambientSys`, or `k`-copy pooling of `mirrorInv`-invariant `echoRep`. | Recover `targetA` without calibration, recover `targetB` via internal build actions, or recover handedness `s.2` by pooling `echoRep`. | `present_arrangement_blind_to_A` blocks `NoBuildAction`; `structural_limit_B_survives_all_self_improvement` collapses `targetB` across all finite `ambientSys` `ReplyTree`s; `mirror_pooling_cannot_recover_handedness` collapses `s.2`. | **First-need `Terms`:** Legal internal action `buildInstrument` (`calibrateAndInspectA`) for `targetA`; external `inspectB` / transverse channel `asymRep` for `targetB` and handedness `s.2`. | Legal internal calibration unlocks `targetA` (`endogenous_self_improvement_unlocks_A`), while `targetB` and `MirrorState` show that internal calibration and copy-pooling still require external transverse channels for invariant blind spots. |

---

#### 3. Running Discriminating Example `(x, y)` in `MSS-N`

Carrying the unified running pair `(x, y)` (`R(x) = R(y)`, `A(x) != A(y)`) from `ANA-001-SN` into `ANA-002-MSSN`:

1. **Grammar / Start Level (`TFQ-0530`–`0532`):** `a:1/0>b:2` is accepted by `scalar_path` even though the denominator is zero. This separates recognition from semantic validity; it is not by itself an `O` certificate. To claim a decoding collision, first supply a common report map, a demand map, and two inputs with equal reports and unequal demands. Declaring the public start and semantic checks remains a separate grammar obligation.
2. **Horizon / Disturbance Level (`Ch04_HorizonAndEndogenous.lean`):** Embedding `(x, y)` as `((false, 0), (true, 0))` in `horizonSys T` yields identical depth-`T` report trees `R(x) = R(y)` (`SameReportTree`) while `A(x) = false != true = A(y)`; separating them requires increasing adaptive depth to `T + 1` (`strict_horizon_separation`). Similarly, embedding `(x, y)` as `(zeroPair, lostInput s)` in `disturbSys` gives identical `ReplyTree` trace `R(x) = R(y)` under any fixed strategy with opposite parity `A(x) != A(y)`, requiring either a non-erasing channel or a second copy.

The education inventory classifies materials by path. [Classification script](../documentation/anomalon_cosmos/classify_ana_education.py)

---

#### Aleph crosswalk and limits

| Band | Checked connection | Boundary |
| --- | --- | --- |
| Grammar and ascent | [Obstruction](../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean): `O_blocks_factors` applies to a supplied equal-report, unequal-demand pair; [Refinement](../../fm/lean/Aleph/0.0.0.0.4.Refinement.lean): `Joint` retains both supplied coordinates. | Neither produces a grammar ambiguity, validates the 22 starts, or licenses a lift. A parse accepted with an undefined denominator is a recognition/validity distinction, not automatically an `O` pair. |
| Circulation and gates | [CyclePeriod](../../fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean): `period_comp_d0_zero` and `nonzero_period_not_exact` prove the same oriented three-edge integer calculation as the detector's tuple formulation. [`MssnObstruction.zeroP`](../../fm/lean/Aleph/Core/6.0.MssnAlgebraAndQuantum.lean) is shared-column membership. [`PrimitivePassage.zeroP`](../../fm/lean/Aleph/0.3.3.0.0.Passage.lean) is failure of separation. | The detector's four gates are one Boolean conjunction on supplied stores and columns. They are not four proved failures of `Factors`; an `O` instance needs an actual report, demand and unequal-demand pair. The cycle non-exactness does not itself supply such a pair. The two `zeroP` relations are not the same. The packet-to-passage correspondence stays open. |
| Horizon | [HorizonCertificates](../../fm/lean/Aleph/0.3.6.0.0.HorizonCertificates.lean): for `d ≤ T`, `horizonCert T d` stores `(false, 0)` and `(true, 0)`, all unit-action trajectories of length at most `d`, and the first-bit demand; `bounded_report_blocks_decoder` rules out a decoder. `next_depth_separates` reuses Ch04 at depth `T + 1`. [`WitnessedDifference.BehavioralQuotient`](../../fm/lean/Aleph/1.1.0.0.204.BehavioralQuotient.lean) defines `BehavioralEq` and `BoundedBehavioralEq`. [`FiniteMoore::behavioral_quotient`](../../code/rust/math/category_theory/finite_moore.rs) refines a finite Moore partition to a fixed point. | This is the Ch04 unit-action system. `SameReportTree` depth `0` is `True` and does not test the current report. Depth `t + 1` requires the current reports to agree and every one-step successor tree of depth `t`. `BoundedBehavioralEq` at depth `0` is immediate readout equality. A `SameReportTree (d + 1)` correspondence with `BoundedBehavioralEq d` is not proved here. The certificate does not assert a bound for arbitrary systems or channels. |
| Endogenous and transverse | [Obstruction](../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) supplies the conditional decoder obstruction once the report and demanded bit are specified and an `O` pair is proved. | Ch04 remains the source of the actual one-copy, endogenous and mirror witnesses. No general decoder or physical implementation is added by this crosswalk. |
| Cost and implementation | [Refinement](../../fm/lean/Aleph/0.0.0.0.4.Refinement.lean) is a retention construction without a cost order. `solve_exact_phi1` in [`solver_lp_phi1_quotient.rs`](../../code/rust/solvers/solver_lp_phi1_quotient.rs) returns `VerifiedExactPhi1` only after the shared verifier. [`fenchel_duality.rs`](../../code/rust/wdp/fenchel_duality.rs) imports that function and stores the receipt. [`DiscreteHodgeSplit.lean`](../../fm/lean/Math/WitnessedDifference/DiscreteHodgeSplit.lean) proves integer orthogonality and uniqueness for supplied splits, including `nilpotent_d`, `exact_perp_harmonic`, `three_way_orthogonal`, and `split_unique`. | `TFQ-0514` stays open. MSS-8 stays `NOT_PORTED`: the remaining gap is the row adapter, not a new `ℓ¹` solver, and the solver does not establish a categorical adjunction. MSS-18 stays `NOT_PORTED`: the remaining gap is which of those integer certificate facts generalize to rational weighted complexes. Dispatcher and projector labels are not implementations. |

[RestrictionTransport](../../fm/lean/Aleph/0.2.3.3.0.RestrictionTransport.lean) proves that a supplied restriction commuting with both report and demand preserves `O` exactly on the image pair. Its Bool/Unit counterexample shows that an obstruction outside that image need not lift. `joint_has_no_own_obstruction` shows that adjoining the demand itself makes it recoverable immediately. These results do not define a sheaf, a higher cochain, a repair-cost law, or an arithmetic local-to-global theorem. In particular, absence of a `Cert` is not itself a finite certificate of universal vanishing. No sheaf-theoretic characterization of licensed depth is asserted.

The new horizon certificate and the restriction-transport equivalence use `propext`; the Ch04 horizon bridge also reports `Quot.sound`. The joint and non-surjective-restriction controls have no axiom dependencies in the pinned Lean check.

`MssnObstruction.zeroP` is `cols.any` of a column that `contains` both indices. `PrimitivePassage.zeroP` is the negation of `sepP`, and `sepCol` is unequal membership. On `Nat` lists, with `contains` read as membership, the checked pairs are: `[[0, 1]]` at `(0, 1)` makes both true; `[[0, 1], [0]]` makes the detector true and Aleph false, so a separating column has been added and shared membership still holds; `[[2]]` makes the detector false and Aleph true; the empty family makes the detector false and Aleph true; `[[0], [1]]` makes both false. The detector can still report a shared-membership obstruction after a separating column has been added. Neither definition was changed. Aleph owns passage observation, `obstP_strict_factors`, `obstP_factors` (the file comment says the factorization alone is near-definitional), and `obst_conditions_independent` together with `gate_zero_independent`, `gate_declared_independent`, `gate_protection_independent`, and `gate_retention_independent`. ANA-002 owns the packet representation in [`fm/lean/Aleph/Core/6.0.MssnAlgebraAndQuantum.lean`](../../fm/lean/Aleph/Core/6.0.MssnAlgebraAndQuantum.lean). Its local `obstP_factors` factors that shared-membership predicate. The packet-to-passage correspondence stays open.

Historical [`smith_normal_form`](../../src/normal_forms/src/cochain/hodge_zfnf.rs) (historical source `code/rust/src/smith_normal_form.rs` retired 2026-12-27; canonical SNF/integral cochain owner is `src/normal_forms/src/cochain/hodge_zfnf.rs`) started `min_abs` at `i64::MAX` and chose a pivot only when `val > 0 && val < min_abs` after `abs()`. An entry whose absolute value is `i64::MAX` is never chosen. The `None` arm comment says the remaining entries are `0`, which that comparison does not check. A later loop still emits a positive current diagonal. Tracing that control flow without elimination: the `1×1` matrix `[i64::MAX]` still emits `[i64::MAX]`; `1×2` `[0, i64::MAX]` and `2×2` `[[0, i64::MAX], [0, 0]]` return no factors. The implementation was not replaced. `i64::MIN.abs()` overflow was not executed.

---

#### 4. Five-Field Claim Cards (`ANA002-GRAM` .. `ANA002-ENDO`)

###### `MSS-N` Atlas Separation & Ascent Triad (`ANA002-GRAM-01`)
- **Statement:** `MSS-N` (`MSS-0`..`MSS-100`) is an externally specified 101-row atlas distinct from `S(n)` (`MSS-2 != S(2)`), with coverage `C(N)` strictly separated from licensed depth `D(k) = 0` and with every transition tagged by the Ascent Triad (`declared successor != candidate lift != licensed lift`).
- **Holds On (Terms):** Externally supplied `MSS-N` 101-row specification (`TFQ-0528`), Ascent Triad acceptance rules (`TFQ-0529`), and inert `ImportBox` depth `D = 0` (`Ch03_SnMssnCapacity.lean`: `mss2_ne_s2_base`, `sn_import_does_not_derive_apart`).
- **Extends / Discharges:** Consolidates [`tfq_0528`](../../dag/derivations/05_mssn_sn/tfq_0528_mssn_atlas_not_derivation.md) and [`tfq_0529`](../../dag/derivations/05_mssn_sn/tfq_0529_mssn_ascent_triad.md); leaves `TFQ-0514` (`Item`-cost `(2, 1)` to glyph-count `g(m)` bridge) explicitly `OPEN`.
- **Counterexamples / Excluded Scope:** `C(100)` rows and `COMPUTED` catalog flags give `D = 0`; `evaluate_two_boxed_laws_gate` `PASS` is a candidate check only, not a licensed lift.
- **Proof and Receipt Pointers:** [`tfq_0528`](../../dag/derivations/05_mssn_sn/tfq_0528_mssn_atlas_not_derivation.md), [`tfq_0529`](../../dag/derivations/05_mssn_sn/tfq_0529_mssn_ascent_triad.md); [`Ch03_SnMssnCapacity.lean`](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) (`mss2_ne_s2_base`, `sn_import_does_not_derive_apart`).

countermodel: `MSS-2` crosswalks inconsistently against `S(2)` and `S(3)`, and an `.openStatus` import box holds on a 1-point model with empty apartness (`sn_import_does_not_derive_apart`).
obstructs: Inferring `MSS-2 = S(2)` or reading row count `C(N)` / `CandidateLift` metadata as a licensed lift (`D >= 1`).

###### `MSS-N` Alphabet, 22 Public Starts & Syntax-vs-Decoding Separation (`ANA002-GRAM-02`)
- **Statement:** `MSS-N` operates on `Gamma38` (`26` letters, `10` digits, `<`, `>`) and `Sigma36` (`word`), requires declaring eight separate model dimensions (`TFQ-0530`) and an explicit public start among `22` starts (`TFQ-0531`), and separates syntactic recognition from semantic decoding (`TFQ-0532`).
- **Holds On (Terms):** `mssn.ebnf` grammar declarations (`Gamma38`, `Sigma36`, `22` starts), explicit start selection per case, and three-way side-condition partition (lexical, context-free, semantic); an `O` claim additionally requires an explicit report, demand and pair.
- **Extends / Discharges:** Consolidates [`tfq_0530`](../../dag/derivations/05_mssn_sn/tfq_0530_mssn_alphabet_declarations.md)–[`tfq_0532`](../../dag/derivations/05_mssn_sn/tfq_0532_mssn_syntax_not_decoding.md); keeps Lean recognizer/parser-correspondence proofs `OPEN`.
- **Counterexamples / Excluded Scope:** `a>b>c>a` vs `a0>b2>c1>a0` split `suffix_path` and `glyph_path`; `MSSN_020` (`a:1/0>b:2`) parses in `scalar_path` despite zero denominator; `MSSN_023` (`a>2<b`) is refused in `edge_weight_path`; `22` starts are syntax profiles, not `22` semantic adapters.
- **Proof and Receipt Pointers:** [`tfq_0530`](../../dag/derivations/05_mssn_sn/tfq_0530_mssn_alphabet_declarations.md)–[`tfq_0532`](../../dag/derivations/05_mssn_sn/tfq_0532_mssn_syntax_not_decoding.md); `education/` `check_mssn.py` (`39` conformance cases).

countermodel: `a:1/0>b:2` passes `scalar_path` syntax check (`MSSN_020`) while failing numeric division; `a0>b2>c1>a0` passes `suffix_path` and fails `glyph_path`.
obstructs: Treating syntactic acceptance under an implicit start as unique decoding or semantic validity.

###### `MSS-N` Rows 1–6, Circulation Obstruction & `l^1`/`l^2` Norm Separation (`ANA002-ROW-01`)
- **Statement:** Rows `MSS-1`..`MSS-4`, `MSS-6` (`TFQ-0533`) remain unlicensed specification targets; `MssnObstructionDetector` (`TFQ-0534`) factors `obstP` into four gates (`obstP_factors`, `obst_of_gates`) and establishes in this model that `I(1, 0, 0) = 1` admits no integer scalar potential `d_0 g` (`no_scalar_potential_for_unit_flux`); `MSS-8` (`l^1` primal-dual cochain cuts over `Q`) and `MSS-18` (rational `l^2` Hodge splits) remain distinct specification targets (`TFQ-0535`).
- **Holds On (Terms):** Declared `PState` witness/protected/column lists, `d_0` over `Z` on the 3-cycle, `Q`-weights `w_e` (`MSS-8`), and SPD `M_k` weights (`MSS-18`).
- **Extends / Discharges:** Consolidates [`tfq_0533`](../../dag/derivations/05_mssn_sn/tfq_0533_mssn_rows_1_to_6_specified.md)–[`tfq_0535`](../../dag/derivations/05_mssn_sn/tfq_0535_mssn_l1_cuts_hodge_rows.md); keeps `ConcentricDispatcher`, `HodgeProjector`, and Lean `MSS-1..6`/`8`/`18` row formalizations `OPEN` (while full `l^1` duality lives in `ANA-004-WDP`).
- **Counterexamples / Excluded Scope:** `candidateLiftCondition` consumes a supplied Boolean without verifying repair or authorization; `l^1` cut (`MSS-8`) is not an `l^2` Hodge orthogonal decomposition (`MSS-18`) nor a smooth de Rham-Hodge theorem.
- **Proof and Receipt Pointers:** [`tfq_0533`](../../dag/derivations/05_mssn_sn/tfq_0533_mssn_rows_1_to_6_specified.md)–[`tfq_0535`](../../dag/derivations/05_mssn_sn/tfq_0535_mssn_l1_cuts_hodge_rows.md); [`Ch01_GroundAndDiff.lean`](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean); [Aleph CyclePeriod](../../fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean) (`period_comp_d0_zero`, `nonzero_period_not_exact`) for the corresponding finite function representation.

countermodel: Cycle cochain `x = (1, 0, 0)` has `I(x) = 1` while `I(d_0 g) = 0` for all `g`; `l^1` minimum representative modulo `im(d_0)` differs from `l^2` Hodge component projection.
obstructs: Solving unit cycle flux by scalar potentials, identifying `l^1` cuts with `l^2` Hodge splits, or crediting proposed evaluator names as verified implementations.

###### Finite-Horizon Stabilization & Strict `T + 1` Depth Separation (`ANA002-HOR-01`)
- **Statement:** On a deterministic `DynamicSystem X A P`, depth-`(t + 1)` report trees agree iff open-loop `obsTrajectory` agrees on all action words of length `<= t` (`sameReportTree_iff_obsTrajectory`). On `horizonSys T`, separating `(false, 0)` from `(true, 0)` has exact adaptive depth minimum `T + 1` (`strict_horizon_separation`).
- **Holds On (Terms):** **Task:** separate `(false, 0)` vs `(true, 0)` on `horizonSys T`; **Allowed reports:** `DynamicSystem.rep`; **Comparison class:** `AdaptiveStrategy Unit Bool Bool d`; **Cost measure:** query depth `d`.
- **Extends / Discharges:** Consolidates `GCA-C4-01..02` from [`Ch04_HorizonAndEndogenous.lean`](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean); separates static 1-step prediction from finite-horizon adaptive depth.
- **Counterexamples / Excluded Scope:** `no_static_next_predictor`, `sameReportTree_blinds_strategy`, and `strict_horizon_separation` (`T = 0..4` verified in Python); unbounded/infinite horizon limits stay out of scope.
- **Proof and Receipt Pointers:** [`Ch04_HorizonAndEndogenous.lean`](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean); [HorizonCertificates](../../fm/lean/Aleph/0.3.6.0.0.HorizonCertificates.lean) (`horizonCert`, `bounded_report_blocks_decoder`, `next_depth_separates`); [`ANA-003-GEN/paper.md`](#part-ix-genesis-atlas-ana-003-gen) §§4.1–4.2.

countermodel: Every adaptive strategy of depth `d <= T` sees identical `SameReportTree` on `(false, 0)` and `(true, 0)` in `horizonSys T` (`strict_horizon_separation`).
obstructs: Predicting next-step transitions or hidden states from depth-`1` or depth-`<= T` report trees alone.

###### Core Boundary-Copy Complementarity, Endogenous Calibration & Transverse Channels (`ANA002-ENDO-01`)
- **Statement:** One-copy `compSys` prevents any finite adaptive strategy from recovering `(z, x)` jointly; one-copy `disturbSys` allows 1-action pairwise separation while every fixed `ReplyTree` hits an XOR collision (`disturb_no_xor_recovery`). Legal internal calibration (`buildInstrument`) unlocks `targetA` (`endogenous_self_improvement_unlocks_A`), while `targetB` and mirror handedness (`mirror_pooling_cannot_recover_handedness`) survive all internal moves until an external transverse channel (`asymRep`) is supplied.
- **Holds On (Terms):** Single-copy `compSys` / `disturbSys`, `ambientSys` action set `{probe, buildInstrument, inspectA}`, and `MirrorState = Bool × Bool` under `mirrorInv`.
- **Extends / Discharges:** Consolidates `GCA-C4-03..06` from [`Ch04_HorizonAndEndogenous.lean`](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean); connects endogenous instrument upgrades to external observation limits.
- **Counterexamples / Excluded Scope:** `(zeroPair, lostInput s)` collides under any fixed `ReplyTree` in `disturbSys` (`0/128` depth-2 XOR solvers); pooling `k` copies of `echoRep` collapses `s.2` despite `k` repetitions.
- **Proof and Receipt Pointers:** [`Ch04_HorizonAndEndogenous.lean`](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean); [`ANA-003-GEN/paper.md`](#part-ix-genesis-atlas-ana-003-gen) §§4.3–4.6.

countermodel: Every `ReplyTree` on `disturbSys` fails `x_0 XOR x_1` on `(zeroPair, lostInput s)`; `k`-fold pooling of `echoRep` collapses `MirrorState` handedness; `targetB` remains collapsed under every `ambientSys` policy.
obstructs: Claiming pairwise distinguishability yields joint recovery under erasure, or claiming internal calibration removes structural blind spots requiring external channels.

---

#### 5. Disposition of Earlier & Cross-Track Results

| Result / Item | Status | Notes |
| --- | --- | --- |
| `MSS-2 = S(2)` crosswalk | `REFUTED` for `mss2_ne_s2_base` | `mss2_ne_s2_base` says `carrierCard 2 ≠ baseCard g` for every `g`. That is the cardinality identification named in `Ch03`. It is not every realization called MSS-2. `D = 0` stays. |
| `snImport` / `mssnImport` derive apartness | `REFUTED` | `sn_import_does_not_derive_apart` (`Ch03_SnMssnCapacity.lean`); inert metadata at `D = 0`. |
| `TFQ-0514` (`Item`-cost `(2, 1)` to glyph-count `g(m)` bridge) | `OPEN` | Converting `(2, 1)` item minimum to fresh glyph types `k >= 1` requires explicit spelling/reader `Terms` ([`tfq_0514`](../../dag/derivations/05_mssn_sn/tfq_0514_sn3_cost_two_unary_mark.md)). |
| `MssnObstructionDetector` (`TFQ-0534`) | `PRESERVED` | `obstP_factors`, `obst_of_gates`, `no_scalar_potential_for_unit_flux` verified in Lean; `candidateLiftCondition` remains metadata-only. |
| `MSS-1..6`, `MSS-8`, `MSS-18` native evaluators | `OPEN` / `NOT_PORTED` | `MSS-8` and `MSS-18` stay unintegrated. `solve_exact_phi1` is the existing `ℓ¹` owner; the remaining gap is the MSS-8 row adapter. `DiscreteHodgeSplit.lean` is the existing integer-split owner; the remaining gap is the rational weighted complex. `ConcentricDispatcher` and `HodgeProjector` labels remain unimplemented. |
| `Ch04_HorizonAndEndogenous.lean` (`17` theorems) | `PRESERVED` | Init-only Lean `4.33.0` (`0 sorry`, `0 Classical.choice`) + Python finite sweeps in `ANA-003-GEN`. |

---

#### 6. Claim-Hygiene Summary

1. **What it supports:** Complete separation of `MSS-N` (`ANA-002-MSSN`) from `S(n)` (`ANA-001-SN`), covering `TFQ-0528`..`0535` (Ascent Triad, `Gamma38`/`Sigma36` + `22` starts + syntax-vs-decoding, Rows 1–6, `MssnObstructionDetector` circulation, `l^1` vs `l^2` Hodge norm split) together with the `17` compiled Lean `4.33.0` theorems in `Ch04_HorizonAndEndogenous.lean` (finite-horizon `T + 1` separation, one-copy disturbance, endogenous calibration vs blind spots, mirror parity).
2. **What it does not support:** reading `mss2_ne_s2_base` as every MSS-2 versus every `S(2)`, identifying `MssnObstruction.zeroP` with `PrimitivePassage.zeroP`, a proved `SameReportTree` correspondence with `BoundedBehavioralEq`, `D >= 1` licensed lifts from atlas row counts, closing `TFQ-0514`'s item-to-glyph bridge, integrating the `MSS-8` or `MSS-18` rows, or treating `education/` as a present tree. `education/README.md` is absent. Canonical Rust implementations live in [`src/aleph/src/grammar_codec.rs`](../../src/aleph/src/grammar_codec.rs) and [`src/aleph/Cargo.toml`](../../src/aleph/Cargo.toml) (historical `code/check_mssn.py` and `code/rust/` retired 2026-12-27).
3. **Narrowest defensible claim:** Under the declared grammar, Ascent Triad, circulation, and finite-horizon `Terms`, `ANA-002-MSSN` establishes why syntactic recognition, row coverage `C(N)`, one-step lookahead, and internal calibration fail to certify decoding, licensed lifts (`D >= 1`), or transverse distinctions without their explicitly named extra `Terms`.
4. **Next test needed:** [`fm/lean/lakefile.toml`](../../fm/lean/lakefile.toml) and [`src/aleph/src/grammar_codec.rs`](../../src/aleph/src/grammar_codec.rs) are compiled and tested in `fm/lean` and `src/aleph`. `education/` is absent. The open packet-to-passage correspondence, the unproved `SameReportTree` correspondence, the MSS-8 row adapter, the MSS-18 rational-weight gap, and `TFQ-0514` remain.


## Part IX: Genesis Atlas (ANA-003-GEN)

Historical source: `papers/gen.md` (consolidated from `ANA-003-GEN`; original claim statuses preserved without promotion; `AuthorityEffect: None`).

### Omega Codex Cosmos Atlas: From `Unpointed` Ground and Primitive Difference to the Witnessed Difference Programme

**AuthorityEffect:** None.
**Status:** Steady-State Unified Manuscript (post-cutover recomposition; Chunks 0–6 merged and legacy subtrees retired with SHA-1 pin at `10f3346a48`).
**Baseline Revision:** `origin/main` at `10f3346a48` (retired baseline in docs/provenance_crosswalk.tsv (historical; not in current tree)); steady-state cutover executed off `d0dd225b6e`.
**Pinned Lean Toolchain:** `leanprover/lean4:v4.33.0` (`Init`-only; checked identically under `v4.33.0` and `v4.35.0` with `-DwarningAsError=true`).

**Canonical Reading Path:** [Cosmos Index](../documentation/anomalon_cosmos/README.md) · Level `ANA-003` · Previous: [`ANA-002-MSSN`](#part-viii-mss-n-ana-002-mssn) · Next: [`ANA-004-WDP`](../ANA-004-WDP/README.md) · Ledger: [`claim_ledger.md`](paper_claim_ledger.md) · Aleph register: [`../CANONICAL_ALEPH_ALIGNMENT.md`](../documentation/anomalon_cosmos/CANONICAL_ALEPH_ALIGNMENT.md)

Reading order is not a proof dependency. `fm/lean/Aleph` owns reusable mathematics. This manuscript explains a historical GenesisAtlas package. The historical 255 theorems and 48 claim rows are not automatic Aleph owners.

---

#### Abstract

This document recomposes the Omega Codex Genesis arc — from pre-differential ground `Unpointed` and Primitive Difference `(X, D, Z)` through Pre-Genesis report fibers, endpoint-marking separation (`markedAlpha`/`markedOmega`), `S(n)` / `MSS-N` witness towers, Finite Obstruction Calculus, Signed Bell bounds, and Authorization Incompleteness into the typed handoff boundary of the Witnessed Difference Programme (`06_wdp` / [`ANA-004-WDP`](../ANA-004-WDP/README.md)). Every result carries force only on its explicitly declared `Terms` (`holds_on` / `supplies_terms`), separates formal distinction, structural obstruction, operational specification, and performed witnessing, and states **(task, comparison class, cost measure)** on every minimum or lower bound.

**Cosmos Slot & Active Foundation vs. Deferred Scope:** Within the reconciled Cosmos ladder, this steady-state 8-chapter package occupies **`ANA-003-GEN`**, sitting downstream of [`ANA-000-PREGEN`](#part-vi-pre-genesis-ana-000-pregen), [`ANA-001-SN`](#part-vii-sn-ana-001-sn) (`S(n)`), and [`ANA-002-MSSN`](#part-viii-mss-n-ana-002-mssn) (`MSS-N`), and handing off directly to [`ANA-004-WDP`](../ANA-004-WDP/README.md). Internally, Chapters 1–3 form the active core foundation (conditional boundary lemmas, report obstruction, `S(n)` / `MSS-N` stage machinery, and the conditional finite-capacity appendix), while Chapters 4–8 compile cleanly in-tree and remain deferred from the active core foundation (none is required to compile Chapters 1–3; this is a scope boundary, not a dismissal of the deferred mathematics). Working distinction: **`MSS-N`** names the external 101-row system of grammars, horizons, and specifications (`ANA-002-MSSN`), whereas **`S(n)`** names the stage sequence (`ANA-001-SN`); that bridge (`TFQ-0514` / `glyphSpellingBridge`) stays explicitly `OPEN`. Chapters 1-3 active in the historical GenesisAtlas package are the former active core. Chapters 4-8 deferred there remain deferred. The count of 255 public theorems is a historical receipt for that package, not a transfer of ownership into Aleph. Where an Aleph declaration matches a narrow statement, the crosswalk names it. Where it does not, the row is `HISTORICAL`, `NOT_PORTED`, `REFUTED`, or `OPEN`. Inherited open obligations stay `OPEN` in docs/refuted_and_open_register.md (historical; not in current tree) and [claim_ledger.md](paper_claim_ledger.md). The WDP frontier, including `GCA-C8-06`, stays open. Refutations, including `MSS-2 = S(2)` and the rejected Postnikov identification, stay refuted.

---

#### Executive Architecture Map (Active Core Ch. 1–3; Deferred Scope Ch. 4–8)

| Chapter | Title & Scope | Chunk | Status |
| --- | --- | --- | --- |
| **Chapter 1** | Containerless Ground, `Unpointed` Cut & Primitive Difference `(X, D, Z)` (`GCA-C1-01..06`) | `Chunk 1` | `ACTIVE_CORE` ([Ch01_GroundAndDiff.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean)) |
| **Chapter 2** | Pre-Genesis Report Fibers, Homology & Endpoint-Marking Separation (`GCA-C2-01..06`) | `Chunk 1` | `ACTIVE_CORE` ([Ch02_FibersAndU1.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean)) |
| **Chapter 3** | `S(n)` Witness Tower, `MSS-N` Grammar & Conditional Capacity (`GCA-C3-01..06`) | `Chunk 2` | `ACTIVE_CORE` ([Ch03_SnMssnCapacity.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean)) |
| **Chapter 4** | Dynamic Horizon, One-Copy Complementarity & Endogenous Self-Improvement (`GCA-C4-01..06`) | `Chunk 2` | `DEFERRED_SCOPE` ([Ch04_HorizonAndEndogenous.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean)) |
| **Chapter 5** | Finite Obstruction Calculus, Multi-Observer Gluing & Cyclic Monodromy (`GCA-C5-01..06`) | `Chunk 3` | `DEFERRED_SCOPE` ([Ch05_ObstructionAndGluing.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean)) |
| **Chapter 6** | Signed Bell Reconstructions & Negative-Mass Bounds (`GCA-C6-01..06`) | `Chunk 3` | `DEFERRED_SCOPE` ([Ch06_SignedBell.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean)) |
| **Chapter 7** | Authorization Incompleteness, Capability Triad & Open-Terms Depth (`GCA-C7-01..06`) | `Chunk 4` | `DEFERRED_SCOPE` ([Ch07_AuthTriadOpenTerms.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean)) |
| **Chapter 8** | Direct Typed Handoff into Witnessed Difference Programme (`06_wdp`) (`GCA-C8-01..06`) | `Chunk 4` | `DEFERRED_SCOPE` ([Ch08_WdpInterface.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean)) |

---

#### Cosmos Reading Path Transitions, Unified Running Pair `(x, y)`, and Disposition Matrix

##### Stepwise Chapter Transitions (`Terms` at First Need)

| Transition | (1) Old Report | (2) Failed Demand | (3) Counterexample Exposing Failure | (4) Proposed Change (`Terms` at First Need) | (5) Argument That the Change Works |
| --- | --- | --- | --- | --- | --- |
| **Ch. 1 (`<>` -> `(X, D, Z)` & `D2`/`S2`)** | Raw `<>` (`parseMark`), or reflexive/symmetric `Z(D x y)` without transitivity or `Irrefl`. | Inhabit endpoints, derive `x = y` from `Z(D x y)`, quotient `G3`/`nearCm` (`10, 11, 12` cm), or treat `D2` and `S2` as isomorphic. | `bare_literal_no_carrier_element`; `sameness_does_not_entail_eq`; `0/27` quotient maps on `G3`; `S2_aut_swap` vs `D2_aut_rigid`; `missed_right_switch`. | **First-need `Terms`:** `HostInput α` (`declaredCarrier a`), `(X, D, Z)` + local diagonal zero, `Irrefl r`, and pointed endpoints `(D2)`. | `noSameness_ne_local` and `irrefl_witness_ne` isolate exactly what diagonal zero and `Irrefl` buy without inflating `<>` or `Unpointed` quiet `"I am"` (`OPEN`). |
| **Ch. 2 (`Report` Fibers -> `R2L` `(2, 1)` & `BypassContact`)** | Coarsened report (`markCount`), `R2L` with `0` or `1` edit item, or `OrbitCovered` grip alone. | Decode `fst` on `Bool × Bool`, separate `(0, 1)` on `R2L` in `<= 1` item, conflate `markedAlpha`/`markedOmega` with `U_0 -> U_1` or `(3, 2)` exchange, or warrant `Answered` from `OrbitCovered`. | `first_lost` (`(true, false)` vs `(false, true)`); `cost1_insufficient_R2L`; `uniform_rule_erases_separation`; `tapped`, `cueStroke`, `replay`, `disjoint` (`orbit_coverage_does_not_entail_answered`). | **First-need `Terms`:** `FactorsOnImage` / `[DecidableEq V]` on `Fin n`, 2-item `(mu1, aritySum)` `(2, 1)` on `R2L`, and `ContactHistory` (`bypassReported`, `namedPeer`, `currentSample`, `releasedByChoice`). | `finite_fiber_constant_factors` replaces `Classical.choice` extraction constructively; `mu2_unary_unique_R2L` and `warrants_answered_iff` give exact necessary/sufficient criteria. |
| **Ch. 3 (`S(n)` / `MSS-N` Capacity & Tower Fences)** | `UnrepairedCarrier`, arbitrary `glyphCount`, `Postnikov` / `SnCarrier` claims, or `.openStatus` `ImportBox`. | Lift with `repCompat` intact, derive positive glyph bounds without `HasCapacity`, or treat `WitnessTower` as forced progress. | `repCompat_blocks_obstruction_resolution`; `zero_glyph_stage_resolves_bool_identity`; `blind_tower_never_resolves`; `postnikov_preserves_pi0_refutes_sn_tower`; `mss2_ne_s2_base`. | **First-need `Terms`:** `HasCapacity cap`, `LawfulLift` (`zeroCost_surj`, `retract_off_image_none`), `EvolutionStep` (`eliminate | minimalLift | stuck`), and `Resolves need S'`. | `minimalLift_cost_unique` and `capacity_lower_bound_of_resolves` establish exact bounds while fencing `glyphCount` spelling (`glyphSpellingBridge`) and folding (`OPEN`). |
| **Ch. 4 (Horizon, Disturbance & Endogenous Calibration)** | Depth-`<= T` `SameReportTree`, one-copy `compSys`/`disturbSys`, `NoBuildAction`, or `echoRep` pooling. | Predict next state statically, solve `horizonSys T` at depth `<= T`, recover XOR from one copy, or recover `targetB`/`s.2` internally. | `strict_horizon_separation`; `no_adaptive_strategy_recovers_both_complementary_bits`; `disturb_no_xor_recovery`; `structural_limit_B_survives_all_self_improvement`; `mirror_pooling_cannot_recover_handedness`. | **First-need `Terms`:** Depth `T + 1` (`AdaptiveStrategy`), multi-copy/non-erasing channel, `buildInstrument` for `targetA`, and transverse `asymRep` for `MirrorState`. | Separates what internal calibration can unlock (`targetA`) from structural limits requiring external channels (`targetB`, `asymRep`). |
| **Ch. 5–6 (FOC Gluing, Monodromy & Signed Bell)** | Local edge/pairwise consistency, `ViewConflict` with `2` tags, `twistedBundle`, or nonnegative CHSH tables. | Glue globally without `NoDrift` / cochain exactness, solve `(2, 2, 2)` by `d_0 g`, or realize PR-box `(M, M, M, -M)` with nonnegative weights. | `triangle_local_edges_valid_but_no_global_2coloring`; `sender_view_k2_needs_three_tags`; `triple_monodromy_no_inhabited_carrier`; `int_cycle3_222_not_coboundary`; `pr_box_no_global_distribution`. | **First-need `Terms`:** Mutual `Coherent` partial translations, `NoDrift T`, `cycle3Delta`, signed mass `v : Assign -> Int` (task `(W, W, W, -W)`, class signed maps, cost negative mass `N`). | `faithful_iff_noDrift` and `pr_box_signed_negative_mass_lower_bound` (`W <= 2*N`, attained by `codexSignedPR` at `W = 16, N = 8`) give sharp algebraic criteria while keeping Hilbert/Tsirelson attainment `OPEN`. |
| **Ch. 7–8 (Auth Incompleteness & WDP Handoff)** | `selfReceipt` (`Unit`), insufficient `(n, gate, slots, t)`, open address protocols, unanchored `verify`, or `TFQ-0570` constant-true digests. | Authorize from verification alone, bypass `(3, true, 2, 1)` agent limits, certify exhaustion without depth bound `D`, or conflate digest equality with jurisdiction. | `self_receipt_blocks_authorization`; `agent_replay_no_grant`; `witness_cannot_certify_exhaustion`; `know_without_certify_gap`; `action_coupled_self_certification_blocked`; `receipt_verification_independent_of_jurisdiction`. | **First-need `Terms`:** `AuthorizationTerminal`, `(2 < n, gate, 2 <= slots, 1 <= t)`, cutoff `D`, `anchoredCheck`, 5-tuple `AuthorityPacket`, and linear covering `L <= N*(2*eps)` (`TFQ-0581`). | Cleanly hands off finite `MooreMachine` (`WD2`), `GEN-WDP-73` (`29,771`), `TFQ-0581`, `TFQ-0555`, and the `13` `.openObligation` frontier items directly to [`ANA-004-WDP`](../ANA-004-WDP/README.md). |

##### Unified Running Discriminating Example `(x, y)` in Genesis

Carrying the single running pair `(x, y)` from [`ANA-000-PREGEN`](#part-vi-pre-genesis-ana-000-pregen), [`ANA-001-SN`](#part-vii-sn-ana-001-sn), and [`ANA-002-MSSN`](#part-viii-mss-n-ana-002-mssn) through `ANA-003-GEN`:
- **History Encoding:** `x` maps to `hist_x` (retaining datum `"a"`) and `y` maps to `hist_y` (datum `"a"` forgotten/absent). Under collapsed `Report::Forgotten`, both produce `R(x) = R(y)`, while `ProtectedQuestion::HasDatum("a")` requires `A(x) = true != false = A(y)` — blocked by `no_decoder_of_collision` (`Ch02`) and `unfactored_report_splits_r0` (`Ch08`) until a fact-preserving report column is supplied (`finite_fiber_constant_factors`, `factored_report_preserves_related`).
- **Gluing & Authorization:** Embedding `(x, y)` into multi-observer overlaps (`Ch05`) shows pairwise agreement can fail global gluing (`twisted_no_faithful_carrier`, `int_cycle3_222_not_coboundary`), and feeding the collision or an unanchored `w.1` into `Ch07` blocks total authorization (`split_fiber_blocks_total_authorization`, `know_without_certify_gap`) and separates witness status from standing (`four_step_authority_refusal_chain` in `Ch08`), handing `(x, y)` directly to WDP's `C^0` anchor, `DER-52` presheaf, `Layer8Fda`, and source-bound replay in [`ANA-004-WDP`](../ANA-004-WDP/README.md).

##### Disposition Summary (`Preserved`, `Qualified`, `Refuted`, `Open`)

- **Preserved:** All `255` compiled Lean `4.33.0` theorems (`Ch01`–`Ch08`, `0 sorry`, `0 Classical.choice`, `0` custom axioms) and `16` Python chunk controls; `four_step_authority_refusal_chain`; `pr_box_signed_negative_mass_tight`; `exact` `TFQ-0581` linear bound `L <= N*(2*eps)`.
- **Qualified:** `DER-04` (`MirrorNonIdentification`: compares two supplied models, one referent or two; does not construct external observation, per `GENESIS.md` (`../../../../experiments/0_u0_u1_genesis_results/GENESIS.md`, historical; not in current tree)); `markedAlpha`/`markedOmega` (`Ch02`: two marked alternatives of `R2L`, not foundational `U_0 -> U_1`); `NonZeroHomology1` (`Ch02`: function-diagram predicate only); `glyphCount` & `WitnessTower` (`Ch03`: declared accounting without spelling/progress bridge).
- **Refuted:** `TFQ-0520` (`postnikov_preserves_pi0_refutes_sn_tower`), `MSS-2 = S(2)` (`mss2_ne_s2_base`), `SnCarrier` table formula (`table_ne_base_stage_zero`), unrestricted 3-point quotienting (`non_transitive_blocks_quotient`), `TFQ-0581` quadratic/ceiling claims, and withdrawn items in docs/refuted_and_open_register.md (historical; not in current tree) Table A.
- **Open:** All `13` typed `.openObligation` frontier items (`owe05`, `glyphSpellingBridge`, `seeds15Partial`, `genWdpO01..O05`, `owe06Window`, `owe4264`, `tfq0330`, `owe350`, `r7Img10`) plus the `ANA-000` admission/folding contract and Hilbert/Tsirelson attainment in Chapter 6.

---

#### Chapter 1 — The Containerless Ground, `Unpointed` Cut & Primitive Difference `(X, D, Z)`

Chapter 1 separates raw byte ingress (`<>`), relational comparison `(X, D, Z)`, quotient obstruction under non-transitivity, minimal pointed irreflexivity (`D2` vs. `S2`), and the prose-only `Unpointed` origin boundary. Formal claims compile in [fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) (`33` public theorems, `0 sorry`, `0` custom `axiom` declarations, `0 Classical.choice`), paired with finite Python controls in [src/aleph/src/chapter_controls.rs](../../src/aleph/src/chapter_controls.rs).

##### 1.1 `<>` Byte Ingress vs. Four-State Grammar (`GCA-C1-01`)

- **`Claim ID` & `Status`:** `GCA-C1-01` — `DERIVED_CONSTRUCTIVE` (four-state separation); `OWE-05` carrier-floor converse stays `OPEN`.
- **`Holds On (Terms)`:** The caller supplies `HostInput α`. Its constructors are `missing`, `emptyWord`, `literalMark`, and `declaredCarrier a`. Only the last supplies a value of type `α`.
- **`Lean / Code Receipt`:** [Ch01_GroundAndDiff.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) — `missing_ne_emptyWord` (`[]`), `literalMark_ne_emptyWord` (`[]`), `bare_literal_no_carrier_element` (`[]`); Python witness in [test_chunk1_rungs01.py](../../src/aleph/tests/ported_chapter_controls.rs) (`test_angle_bracket_four_states_separate`).
- **`Obstructed Inference / Countermodel`:** Reading raw `<>` bytes as automatically inhabiting a pair or occurrence carrier is blocked; `parse_angle_bracket_four_states("<>")` returns `("literal_mark", ())` with an empty occurrence tuple.
- **`Provenance & Boundary Link`:** Reconstructs `WDP-P000-001` / `CLAIM-MSSN-001` / `PGM-001` and respects the active `OWE-05` (`inscription_underdetermines_floor`) fence in docs/refuted_and_open_register.md (historical; not in current tree).

`parseMark` assigns a separate token to each constructor. The literal yields `markPacket`. The theorem `bare_literal_no_carrier_element` pairs that equation with the fact that any two values of `Unit` are equal. The Python parser checks the raw-string interface.

##### 1.2 Local Relational `(X, D, Z)` Vocabulary (`GCA-C1-02`)

- **`Claim ID` & `Status`:** `GCA-C1-02` — `DERIVED_CONSTRUCTIVE` (conditional boundary lemmas; ANA-000 μ/κ admission/folding contract stays `OPEN`).
- **`Holds On (Terms)`:** Parties supply `(X : Type)`, difference map `D : X -> X -> R`, zero predicate `Z : R -> Prop` (a predicate, not an erasing operation), and an offer predicate `against : X → Prop` for `Somethingness` and `Nothingness`. The separation lemma requires diagonal zero at the named endpoint `x`.
- **`Lean / Code Receipt`:** [Ch01_GroundAndDiff.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) — `noSameness_ne_local` (`[]`), `unadmitted_input_comparable` (`[]`), `singleton_nonzero_self` (`[propext]`), `sameness_does_not_entail_eq` (`[]`), `distinct_results_can_count_as_nothing` (`[]`), `empty_offer_yields_neither` (`[]`), `alternatives_change_verdict` (`[propext]`), `nothingness_pairwise_of_symm_trans` (`[]`), `nothingness_iff_no_somethingness_of_stable` (`[]`).
- **`Obstructed Inference / Countermodel`:**
  1. Dropping diagonal zero leaves non-sameness without `x ≠ y` (`singleton_nonzero_self`).
  2. Diagonal zero at `x` gives `¬ Sameness D Z x y → x ≠ y` (`noSameness_ne_local`). The Boolean example `sameness_does_not_entail_eq` gives distinct endpoints that count as the same.
  3. Empty `against` yields neither `Nothingness` nor `Somethingness` (`empty_offer_yields_neither`); the reverse implication uses an inhabited offer and double-negation stability to derive `Nothingness` from `¬ Somethingness` (`nothingness_iff_no_somethingness_of_stable`).
  4. `(X, D, Z)` carries no built-in admission gate (`unadmitted_input_comparable` separates `HostInput.missing` from `HostInput.declaredCarrier ()`): these results are conditional boundary lemmas proved after the host supplies types, functions, logic, equality, and comparison data, not derived from `<>`. The ANA-000 μ/κ admission-and-folding contract stays `OPEN`.
- **`Provenance & Boundary Link`:** Mirrors active `fm/lean/DifferenceVocabulary.lean` and Tables B & E of docs/refuted_and_open_register.md (historical; not in current tree).

Keeping the zero predicate `Z : R -> Prop` explicit isolates what sameness does and does not license. Even under diagonal zero, symmetry, and transitivity of `Sameness`, raw values `D x y` can still differ (`distinct_results_can_count_as_nothing`), and the offer predicate controls whether `Nothingness` or `Somethingness` holds at the same point (`alternatives_change_verdict`).

##### 1.3 Non-Transitive Indiscernibility & Black-Wall Five-Mode Boundary (`GCA-C1-03`)

- **`Claim ID` & `Status`:** `GCA-C1-03` — `STRUCTURAL_OBSTRUCTION` & `FINITE_CONTROL`.
- **`Holds On (Terms)`:** Finite 3-point indiscernibility models (`G3` / `ind3` and tolerance measurement `nearCm` at `10, 11, 12` cm with tolerance `1`), switch-pair product `(Bool × Bool)` (the projections `Prod.fst` and `Prod.snd`), and Q12 update `g = (0, 2, 1)`.
- **`Lean / Code Receipt`:** [Ch01_GroundAndDiff.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) — `ind3_refl`, `ind3_symm`, `ind3_not_trans`, `non_transitive_blocks_quotient`, `nearCm_refl`, `nearCm_symm`, `nearCm_not_trans`, `nearCm_blocks_label_quotient`, `horizontal_sameness_independent_of_target`, `fixed_input_zero_can_separate_alternatives` (all `[propext]`), `missed_right_switch` (`[]`); Python finite checks in [test_chunk1_rungs01.py](../../src/aleph/tests/ported_chapter_controls.rs) (`test_non_transitive_quotients_blocked_and_mutation_restores`, `test_grok_l6_map_invalidation_exact_six_of_twenty_seven`).
- **`Obstructed Inference / Countermodel`:**
  1. Single-label quotienting fails on reflexive symmetric non-transitive relations: `non_transitive_blocks_quotient` and `nearCm_blocks_label_quotient` rule out any exact quotient map (`0` of `27` maps in `Fin 3 → Fin 3` pass in Python; mutating tolerance to `2` cm restores `3` valid maps).
  2. Drop transitivity in `nothingness_pairwise_of_symm_trans` and `fixed_input_zero_can_separate_alternatives` holds `Nothingness` at `2` against `[0, 1]` while `0` and `1` stay `NoSameness`.
  3. On `Bool × Bool`, `(false, false)` and `(false, true)` match under `Prod.fst` while differing under `Prod.snd` (`missed_right_switch`).
  4. On Q12 (`g = (0, 2, 1)`), the coarse map `(0, 0, 1)` separates `(1, 2)` yet breaks `g`-congruence on `(0, 1)`; exhaustive search finds `6` of `27` maps satisfying both conditions, all `6` bijective.
- **`Provenance & Boundary Link`:** Reconstructs Grok Pass `grok_passes_0-4_results.md` §1 Five-Mode Black-Wall Audit, Q12/sandcastle (`L6`), and `Rhythm` controls without adding any carrier not supplied by `Terms`.

##### 1.4 Minimal Self-Contained Irreflexivity & Quotient vs. Pair Separation (`GCA-C1-04`)

- **`Claim ID` & `Status`:** `GCA-C1-04` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Supply a relation `r : X → X → Prop`, an edge `r a b`, and `Irrefl r` to derive `a ≠ b`. The one-point factorization result takes just `a b : X`.
- **`Lean / Code Receipt`:** [Ch01_GroundAndDiff.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) — `irrefl_witness_ne` (`[]`), `selfdiff_consistent` (`[]`), `symm_selfdiff_consistent` (`[]`), `meta_diff_without_assertion` (`[]`), `factors_through_point_iff` (`[]`), `no_witness_on_subsingleton` (`[]`).
- **`Obstructed Inference / Countermodel`:** Self-difference (`selfdiff_consistent`, `symm_selfdiff_consistent`) stays inhabited until `Irrefl` is explicitly supplied (`irrefl_witness_ne`); subsingletons admit no irreflexive witness (`no_witness_on_subsingleton`); one map `p : Unit → X` takes its sole argument to both `a` and `b` exactly when `a = b` (`factors_through_point_iff`).
- **`Provenance & Boundary Link`:** Reconstructs `003_u1_genesis/lean4/Derivation/PrimDiff.lean` (`no_witness_on_subsingleton`, `factors_through_point_iff`).

##### 1.5 `D2` Initial Pointed Pairs vs. `S2` $C_2$-Torsor Symmetry & Local Refusal (`GCA-C1-05`)

- **`Claim ID` & `Status`:** `GCA-C1-05` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Symmetric `Bool` apartness (`S2`) vs. distinguished ordered pair `(D2)` with base/target roles fixed by the endpoint equations in `D2_unique_morphism`.
- **`Lean / Code Receipt`:** [Ch01_GroundAndDiff.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) — `D2_aut_rigid` (`[]`), `S2_aut_swap` (`[propext]`), `D2_unique_morphism` (`[]`), `local_refusal_without_global_irrefl` (`[]`).
- **`Obstructed Inference / Countermodel`:** Treating `D2` and `S2` as isomorphic objects fails: `S2` admits a nontrivial swap automorphism (`S2_aut_swap`), whereas `D2` forces every endomorphism to be the identity (`D2_aut_rigid`, `D2_unique_morphism`). Separately, the Boolean relation `R x y := y = true` refuses `(false, false)` and accepts both `(false, true)` and `(true, true)` (`local_refusal_without_global_irrefl`).
- **`Provenance & Boundary Link`:** Reconstructs `PrimDiff.lean` (`D2_initial_pointed`) and `FourStartingPoints.lean` (`ne_of_local_refusal`).

##### 1.6 `Unpointed` Quiet `"I am"` Boundary & Decision-Memory Census (`GCA-C1-06`)

- **`Claim ID` & `Status`:** `GCA-C1-06` — `FINITE_CONTROL` (decision-memory census) + `OPEN` (phenomenological origin / quiet `"I am"`).
- **`Holds On (Terms)`:** Committed artifacts [receipt.json](docs/gen/decision_memory/receipt.json) (`15` prior histories) and [reference_review.json](docs/gen/decision_memory/reference_review.json) (`wrong_reference` added, `16` total), classifying write effects by `effect ∈ {"APPLIED", "ACK_MISSING"}`.
- **`Lean / Code Receipt`:** Python census [chunk1_rungs01_controls.py](../../src/aleph/src/chapter_controls.rs) `check_decision_memory_census` verified by [test_chunk1_rungs01.py](../../src/aleph/tests/ported_chapter_controls.rs) (`test_decision_memory_real_census_and_sensitivity`): `16` histories total, `13` `"Verified"`, `4` Verified writes (`concern_only`, `current`, `liv_reendorses`, `missing_ack`), `9` Verified non-writes (`question_revision` stays `REVISION_REQUIRED`), yielding `36` unordered disagreeing Verified pairs (`4 × 9`).
- **`Obstructed Inference / Countermodel`:** Reclassifying `ACK_MISSING` drops Verified writes to `3` and disagreeing pairs to `30` (`test_decision_memory_real_census_and_sensitivity`). Separately, writing `0` already adds a comparison, so any formal cut inside unwritten awareness (`Unpointed` quiet `"I am"`) oversteps this formal layer and remains `OPEN`.
- **`Provenance & Boundary Link`:** Reconciles Grok Pass `grok_passes_0-4_results.md` §2 Pass 1 (`Decision memory census` and `Quiet "I am"` rows) directly against on-disk JSON bytes.

---

#### Chapter 2 — Pre-Genesis Report Fibers, Function-Diagram Retraction & Endpoint-Marking Separation

Chapter 2 formalizes when an answer descends through a report (`FactorsOnImage`), replaces historical `Classical.choice` extraction on finite domains with constructive search, records the function-diagram `ChainComplex1` retraction results alongside an explicit fence blocking `NonZeroHomology1` from being read as ordinary nonzero homology, establishes the constructive cost-2 unary item minimum `(2, 1)` on the 5-field `(D, F, I, U, Q)` endpoint-marking regime (`markedAlpha` / `markedOmega`), separates asymmetric `(2, 1)` from symmetric `(3, 2)` exchange, and pins `BypassContact` occasion-bound warranting. All `35` Lean theorems live in [fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) with zero `Classical.choice` and zero `sorry`.

##### 2.1 Report Fibers, Collisions & Choice-Free Finite Factorization (`GCA-C2-01`)

- **`Claim ID` & `Status`:** `GCA-C2-01` — `DERIVED_CONSTRUCTIVE` (with explicit historical `Classical.choice` note).
- **`Holds On (Terms)`:** Arbitrary `report : H -> V` and `answer : H -> S` for forward uniqueness and collision refutation; finite indexed domain `Fin n` with `[DecidableEq V]` for constructive factorization (`finite_fiber_constant_factors`).
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) — `factors_implies_fiber_constant` (`[]`), `no_decoder_of_collision` (`[]`), `history_factor_unique` (`[Quot.sound]`), `factor_not_unique_off_image` (`[]`), `findRepPair_complete` (`[propext]`), `evalFromRep_some` (`[]`), `finite_fiber_constant_factors` (`[propext]`), `first_lost` (`[]`), `doubled_descends` (`[]`); Python finite test `test_finite_fiber_factorization_and_collision` in [test_chunk1_rungs01.py](../../src/aleph/tests/ported_chapter_controls.rs).
- **`Obstructed Inference / Countermodel`:**
  1. Legacy `GenesisPaper.history_report_criterion` and `PreMssn.history_report_criterion` used `[Classical.choice]` to invert general `report : H -> V`; on finite `Fin n` domains `[DecidableEq V]`, `findRepPair` constructs `evalFiniteFactor` without `Classical.choice`.
  2. Off the realized `ReportImage report`, extensions are unconstrained (`factor_not_unique_off_image`).
  3. On `Bool × Bool` with `markCount`, slips `(true, false)` and `(false, true)` share `markCount = 1` while differing on `.fst`, blocking every total decoder (`first_lost`), whereas `2 * markCount` stays fiber-constant and descends constructively (`doubled_descends`).
- **`Provenance & Boundary Link`:** Reconstructs `WDP-P000-004`, `WDP-P000-005`, `WDP-P001-018` (`001_pregenesis_mssn/lean4/Paper.lean`), and Table D of docs/refuted_and_open_register.md (historical; not in current tree).

##### 2.2 Pre-Genesis 1-Complex Chain Retraction vs. Attachment Erasure (`GCA-C2-02`)

- **`Claim ID` & `Status`:** `GCA-C2-02` — `DERIVED_CONSTRUCTIVE` (function-diagram results only; fenced against ordinary nonzero-homology reading).
- **`Holds On (Terms)`:** Two `ChainComplex1` records have maps `d2` and `d1` with `d1 (d2 b) = zero0` (types and functions only, without additive chain-group structure). Both maps in `ChainRetraction1` commute with the boundaries and preserve the specified zeros. Their composite is the identity in degree one.
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) — `retraction_injective_on_cycles` (`[]`), `retraction_preserves_nonzero_homology` (`[]`), `attachment_kills_cycle_keeping_names` (`[]`), `zero_is_nonzero_homology_on_open_loop` (`[]`).
- **`Obstructed Inference / Countermodel`:** A degree-one cycle outside the image of `d2` retains that property under inclusion. In `openLoopComplex`, degree two is `Empty`. In `filledLoopComplex`, degree two is `Int` and `d2` is the identity, making `1` a boundary. **Interpretation fence:** because `ChainComplex1` lacks additive chain-group structure and `openLoopComplex.C2 = Empty`, even `0 : Int` satisfies `NonZeroHomology1 openLoopComplex 0` (`zero_is_nonzero_homology_on_open_loop`); do not import `NonZeroHomology1` into `ANA-000` as an ordinary nonzero-homology claim.
- **`Provenance & Boundary Link`:** Reconstructs `E-07`, `WDP-P001-007..013`, and Table E of docs/refuted_and_open_register.md (historical; not in current tree).

##### 2.3 Endpoint-Marking 5-Field `(D, F, I, U, Q)` Regime & Cost-1 Insufficiency on `R2L` (`GCA-C2-03`)

- **`Claim ID` & `Status`:** `GCA-C2-03` — `DERIVED_CONSTRUCTIVE` (exact item minimum under bounded comparison class; does not count generation of the two starting endpoints).
- **`Holds On (Terms)`:**
  - **Task:** Separate the already-present pair `(0, 1)` on `R2L = ⟨data := 2, forms := [], insts := [], rules := [], reqs := [(0, 1)]⟩`.
  - **Comparison Class:** Sequences `δ : List Item` over `{newDatum, newForm a (a ≥ 1), newInst f args, newRuleAll f}` valid under `validResponse R2L 0 1 δ`.
  - **Cost Measure:** Item count `mu1 δ = δ.length`.
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) — `no_insts_no_separation` (`[propext]`), `applyDelta_single` (`[propext]`), `applyDelta_pair` (`[propext, Quot.sound]`), `cost1_insufficient_R2L` (`[propext]`), `validResponse_R2L` (`[propext]`), `reversed_order_fails` (`[propext]`); Python check over the bounded item menu in [test_chunk1_rungs01.py](../../src/aleph/tests/ported_chapter_controls.rs) (`test_u1_r2l_minimality_and_mutation_controls`).
- **`Obstructed Inference / Countermodel`:** Zero 1-item deltas yield a separable state on `R2L` (`cost1_insufficient_R2L`), because `newInst` cannot precede `newForm` (`reversed_order_fails`), and states with `insts = []` cannot separate `(0, 1)` (`no_insts_no_separation`). The dependency census for `applyDelta_pair` lists `propext` and `Quot.sound`.
- **`Provenance & Boundary Link`:** Reconstructs `E-03` / `WDP-P000-007` and `003_u1_genesis/lean4/Derivation/Minimality.lean`.

##### 2.4 Cost-2 Unary Item Minimum `(2, 1)`, `markedAlpha`/`markedOmega` Swap Iso, Binary Responses `(2, 2)` & Erasure (`GCA-C2-04`)

- **`Claim ID` & `Status`:** `GCA-C2-04` — `DERIVED_CONSTRUCTIVE` (item minimum only; `S(2) -> S(3)` glyph-spelling bridge kept `OPEN`).
- **`Holds On (Terms)`:**
  - **Task:** Separate `(0, 1)` on `R2L` (which already contains two data and a separation requirement) with minimal secondary arity cost among length-2 responses.
  - **Comparison Class:** Valid 2-item sequences `δ = [a, b]` under `validResponse R2L 0 1 δ`.
  - **Cost Measure:** Lexicographic `(mu1 δ, aritySum δ)` — two construction items (`newForm`, `newInst`) and unary arity; does not count generation of the original endpoints.
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) — `deltaMarkedAlpha_valid`, `deltaMarkedOmega_valid`, `deltaBL_valid`, `deltaBD_valid`, `mu2_unary_unique_R2L`, `markedAlpha_markedOmega_datum_swap_iso` (all `[propext, Quot.sound]`), `uniform_rule_erases_separation` (`[propext]`); Python check `test_u1_r2l_minimality_and_mutation_controls` in [test_chunk1_rungs01.py](../../src/aleph/tests/ported_chapter_controls.rs).
- **`Obstructed Inference / Countermodel`:**
  1. Requiring `aritySum [a, b] ≤ 1` isolates the two endpoint-marking responses `deltaMarkedAlpha` and `deltaMarkedOmega` (`(2, 1)`, formerly named `deltaU0`/`deltaU1`) uniquely via constructive pattern elimination (`mu2_unary_unique_R2L`). Their resulting regimes `markedAlpha` and `markedOmega` (formerly `Unpointed`/`Genesis`) are two marked alternatives related by datum swap (`markedAlpha_markedOmega_datum_swap_iso`), NOT the foundational passage from `U₀` to `U₁`. `RegimeIso` checks inverse data equations and instance membership in both directions; the swap reverses the ordered requirement `(0,1)`. Relaxing arity sum to `2` admits binary responses `deltaBL` and `deltaBD` at `(2, 2)`.
  2. Appending `newRuleAll 0` after `deltaMarkedAlpha` collapses separation while keeping data/insts intact (`uniform_rule_erases_separation`, `TFQ-0385` / `WDP-P000-017`).
  3. As logged in Tables A, C, and E of docs/refuted_and_open_register.md (historical; not in current tree), this `(2, 1)` item minimum does **not** settle `k ≥ 1` fresh glyph types without a separate spelling/reader term (`S(2) -> S(3)` remains `OPEN`).
- **`Provenance & Boundary Link`:** Reconstructs `WDP-P000-008`, `mu2_unique`, `isoU1U0`, `TFQ-0385` (`UniformRuleErasesSeparation`), and Table E (`markedAlpha`/`markedOmega` rename).

##### 2.5 Asymmetric `(2, 1)` vs. Distinct Symmetric Endpoint-Exchange Task `(3, 2)` (`GCA-C2-05`)

- **`Claim ID` & `Status`:** `GCA-C2-05` — `DERIVED_CONSTRUCTIVE` (upper witness `(3, 2)` on separate task; no lower-bound identification with `(2, 1)`).
- **`Holds On (Terms)`:**
  - **Task:** Populate one binary form instantiated in **both** orientations `(0, 1)` and `(1, 0)` on `R2L`.
  - **Comparison Class:** Valid item sequences under `validResponse R2L 0 1 δ`.
  - **Cost Measure:** Pair `(item count, aritySum) = (3, 2)`.
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) — `exchange_delta_cost_3_2` (`[propext]`) computes the cost and resulting instance list. Python checks `valid_response` for that list of edits in [test_chunk1_rungs01.py](../../src/aleph/tests/ported_chapter_controls.rs).
- **`Obstructed Inference / Countermodel`:** Conflating the asymmetric `(2, 1)` one-pair minimum (`mu2_unary_unique_R2L`) with symmetric endpoint exchange `(3, 2)` fails because they solve different tasks under different instance requirements. No Lean minimality theorem for the `(3, 2)` task is asserted here.
- **`Provenance & Boundary Link`:** Reconstructs Grok Pass `grok_passes_0-4_results.md` §2 Pass 3 row `Endpoint exchange (3,2)`.

##### 2.6 `BypassContact`: Occasion-Bound `Answered` Warrant vs. Orbit Coverage (`GCA-C2-06`)

- **`Claim ID` & `Status`:** `GCA-C2-06` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** `ContactHistory` records `covered`, `bypassLoaded`, `bypassReported`, `namedPeer`, `currentSample`, `releasedByChoice`, and `selectedPresent`. `Answered` requires coverage, reporting any loaded bypass, and all four occasion-specific fields. Who supplies routing and peer identity externally stays `OPEN`.
- **`Lean / Code Receipt`:** [Ch02_FibersAndU1.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) — `liveWired_answered`, `warrants_answered_iff`, `list_warrants_answered_iff_dec`, `defeat_tapped_motor`, `defeat_public_cue`, `defeat_earlier_replay`, `defeat_disjoint_pair`, `orbit_coverage_does_not_entail_answered` (all `[]`, zero `propext`); Python single-bit sensitivity test `test_bypass_contact_defeats_and_single_bit_sensitivity` in [test_chunk1_rungs01.py](../../src/aleph/tests/ported_chapter_controls.rs).
- **`Obstructed Inference / Countermodel`:** Every single defeat mode (`tapped`, `cueStroke`, `replay`, `disjoint`) retains `covered = true` while failing `Answered` (`orbit_coverage_does_not_entail_answered`). Orbit coverage alone does not license occasion-bound `Answered`.
- **`Provenance & Boundary Link`:** Reconstructs `experiments/0_u0_u1_genesis_results/reading_path/02_whose_answer_reached_me.md` (`BypassContact` / `003` Pass 3 row `Reciprocal credit`).

---

#### Chapter 3 — `S(n)` Witness Tower, `MSS-N` Grammar & Conditional Capacity

Chapter 3 enforces a three-way boundary between Sense (a) wire section–retraction maps, Sense (b) symmetric actions and alphabet-size separation, and `S(n)` witness-tower glyph accounting, pins mandatory `Table B` refutations (`TFQ-0520`, `MSS-2 ≠ S(2)`, inert `snImport`), and formalizes `LawfulLift`, external `Resolves`, three-way `EvolutionStep`, constructive `fin_pigeonhole`, conditional capacity `HasCapacity`, and exponential `pow2` backlog growth — together with explicit boundary witnesses showing that `glyphCount` is currently declared accounting and `WitnessTower` does not yet force progress. All `51` public theorems compile in [fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) (`0 sorry`, `0 Classical.choice`, `0` custom `axiom` declarations), paired with Python finite controls in [src/aleph/src/chapter_controls.rs](../../src/aleph/src/chapter_controls.rs).

##### 3.1 Sense (a) Section–Retraction, Demand Accounting & Pre-Repair Defects (`GCA-C3-01`)

- **`Claim ID` & `Status`:** `GCA-C3-01` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Parties supply subset lists `W, D, B : List Nat` with `Nodup` invariants for `demand_accounting`, section–retraction maps `u, r` preserving the old image `r (u a) = Sum.inl a`, and explicit pre-repair `SnPresentation` vs. tagged repair maps.
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) — `removeAll_nil` (`[]`), `removeAll_cons` (`[]`), `nodup_subset_length` (`[propext]`), `removeAll_nodup` (`[propext]`), `removeAll_length` (`[propext]`), `demand_accounting` (`[propext, Quot.sound]`), `supplied_tag_separates` (`[]`), `old_image_injective` (`[]`), `off_image_not_implied` (`[propext, Quot.sound]`), `observation_not_implied` (`[propext]`), `repair_not_implied` (`[]`), `refusal_token_round_trip_changes_input` (`[propext]`), `refusal_token_not_recovered` (`[propext]`), `carrier_card_table_disagrees_with_higher` (`[]`), `answer_transport_free_bits` (`[propext]`); Python check `test_sense_three_way_separation_and_table_b_refutations` in [test_chunk2_sn_endogenous.py](../../src/aleph/tests/ported_chapter_controls.rs).
- **`Obstructed Inference / Countermodel`:** Inverting `u` on its old image leaves off-image elements, new-stage observations, and obstructions unconstrained (`off_image_not_implied`, `observation_not_implied`, `repair_not_implied`); `unconstrainedSectionLift` drops `.nonDescent` to `.ground` (`refusal_token_not_recovered`); `UnrepairedCarrier.higher 0 0` inhabits stage `0` against `carrierCard 0 = 0`; and extending from `|A| = 1` to `|B| = 3` over `Bool` leaves `|Q|^{|B|-|A|} = 4` free extensions (`answer_transport_free_bits`).
- **`Provenance & Boundary Link`:** Reconstructs `E-06`, `WDP-P001-005..010`, `014`, `019` (`SnCarrierDischarge.lean`), and `002_sn_mssn/lean4/Paper001.lean`.

##### 3.2 Sense (b) Symmetric Actions & Choice-Free Alphabet Separation (`GCA-C3-02`)

- **`Claim ID` & `Status`:** `GCA-C3-02` — `DERIVED_CONSTRUCTIVE` (replaces historical `Classical.choice` in `unequal_finite_alphabets_not_iso`).
- **`Holds On (Terms)`:** Finite alphabets `Fin n`, word monoid isomorphisms `MonoidIso`, and `Indecomposable` singletons `[a]`.
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) — `indecomposable_singleton` (`[propext, Quot.sound]`), `not_indecomposable_long` (`[propext]`), `indecomposable_iff` (`[propext, Quot.sound]`), `iso_preserves_indecomp` (`[]`), `iso_letters` (`[propext, Quot.sound]`), `fin_pigeonhole` (`[propext, Quot.sound]`), `unequal_fin_monoids_not_iso` (`[propext, Quot.sound]`), `swapFin2_involutive` (`[propext, Quot.sound]`), `fin26_not_inj_into_fin2` (`[propext, Quot.sound]`).
- **`Obstructed Inference / Countermodel`:** No `MonoidIso` exists between `Fin (n + 1)` and `Fin n`, established here constructively via `fin_pigeonhole` and `headFinLetter` with zero `Classical.choice` (`Table D` remediation); discrete `Fin 2` vs. `Fin 26` admits no injective map (`fin26_not_inj_into_fin2`), distinct from the `C_2` involutive swap `swapFin2` on `Fin 2`.
- **`Provenance & Boundary Link`:** Reconstructs `E-07`, `WDP-P001-012..013`, `Paper001.lean`, and Table D of docs/refuted_and_open_register.md (historical; not in current tree).

##### 3.3 Mandatory Refutations & Inert-Import Firewalls (`GCA-C3-03`)

- **`Claim ID` & `Status`:** `GCA-C3-03` — `REFUTED` / `STRUCTURAL_OBSTRUCTION` (`S(2)->S(3)` glyph bridge and `004_genesis_ongoing` 15 partial seeds stay `OPEN`).
- **`Holds On (Terms)`:** Stage table `carrierCard` `(0, 1, 2, 2, 4, 5, 6)`, formula `baseCard g = 1 + g + 3*g^2`, connected components `snPi0`, and `.openStatus` import boxes at licensed lift depth `0`.
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) — `postnikov_preserves_pi0_refutes_sn_tower` (`[]`), `table_ne_base_stage_zero` (`[propext, Quot.sound]`), `mss2_ne_s2_base` (`[propext, Quot.sound]`), `no_alphabet_matches_stages_one_two` (`[propext, Quot.sound]`), `sn_import_does_not_derive_apart` (`[]`); Python bounded sweep `test_sense_three_way_separation_and_table_b_refutations` (`0` matches for stage `0` and stage `2` across `g ∈ [0, 200)`).
- **`Obstructed Inference / Countermodel`:** `snPi0 0 = 0 ≠ 1 = snPi0 1` refutes single-space Postnikov identification (`TFQ-0520`); `MSS-2 ≠ S(2)` and no alphabet size `g` matches stage `0` or stage `2` of `baseCard` (`table_ne_base_stage_zero`, `mss2_ne_s2_base`, `no_alphabet_matches_stages_one_two`); and an `.openStatus` import box holds on a 1-point model with empty apartness (`sn_import_does_not_derive_apart`).
- **`Provenance & Boundary Link`:** Reconstructs `TFQ-0520`, `TFQ-0510`, `TFQ-0528`, `SnCarrierPfp.lean`, and `FINDINGS_AND_ROADMAP.md` (`004_genesis_ongoing` seeds `1–10`, `16`, `22–25` remain `OPEN`).

##### 3.4 `Stage`, `LawfulLift`, Anti-Cheat `zeroCost_surj`, `Resolves` & Declared-Accounting / Tower Boundaries (`GCA-C3-04`)

- **`Claim ID` & `Status`:** `GCA-C3-04` — `DERIVED_CONSTRUCTIVE` (with `glyphCount` spelling/reader and `WitnessTower`-to-`EvolutionStep` connection `OPEN`).
- **`Holds On (Terms)`:** Supplied `Stage X` (`glyphCount : Nat`, arbitrary `Expr`, `rep : X → Expr`), `LawfulLift S S'` carrying `retract_iff`, `zeroCost_surj`, and `forget_rep`, external separation predicate `Resolves need S'`, and `WitnessTower X` carrying `stage` and `liftAt` only.
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) — `not_eliminable_of_obstruction`, `LawfulLift.sectionLaw`, `LawfulLift.embed_inj`, `LawfulLift.retract_off_image_none`, `LawfulLift.preservesPrior`, `no_zeroCost_lift_unit_to_bool`, `oracle_sum_cheat_blocked_by_zeroCost_surj`, `rule1_elimination_nonvacuous`, `repCompat_blocks_obstruction_resolution`, `resolves_blocks_constant_report_on_bool`, `zero_glyph_stage_resolves_bool_identity`, `blind_tower_never_resolves` (all `[]`).
- **`Obstructed Inference / Countermodel`:**
  1. `zeroCost_surj` blocks smuggled `Unit → Bool` or `E → E ⊕ (E × Y)` capacity at zero glyph cost while leaving unused-capacity elimination inhabited (`rule1_elimination_nonvacuous`); forcing `S'.rep x = l.embed (S.rep x)` blocks resolving existing obstructions (`repCompat_blocks_obstruction_resolution`).
  2. `glyphCount` is currently declared accounting with no spelling or reader relating it to `Expr`: `zeroGlyphStage` (`glyphCount := 0, Expr := Bool, rep := id`) resolves Boolean identity (`zero_glyph_stage_resolves_bool_identity`). Before claiming a genuine glyph minimum, `MSS-N` must specify what counts as a glyph, how expressions are formed and read, and which new information an admissible change can obtain (`OPEN`).
  3. `WitnessTower` supplies stages and lawful lifts without attaching demand, admissibility, resolution, minimality, or productivity conditions: `blindTower` inhabits `WitnessTower` yet fails `Resolves id` at every stage (`blind_tower_never_resolves`). Connecting `EvolutionStep` certificates to `WitnessTower` stays `OPEN`.
- **`Provenance & Boundary Link`:** Reconstructs `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/gemini/jeremys_insanity.lean` §3 (`Prompts 5 & 9`) and Table E of docs/refuted_and_open_register.md (historical; not in current tree).

##### 3.5 Three-Way `EvolutionStep` & Unique Minimal Lift Cost (`GCA-C3-05`)

- **`Claim ID` & `Status`:** `GCA-C3-05` — `DERIVED_CONSTRUCTIVE` (folding / erasure / cancellation contract stays `OPEN`).
- **`Holds On (Terms)`:**
  - **Task:** Resolve demand `need : X -> Y` from base stage `S`.
  - **Comparison Class:** All lifts `l : LawfulLift S S'` satisfying `C.Admissible S' l` and `Resolves need S'`.
  - **Cost Measure:** Declared `l.addedGlyphs : Nat` (additive count law `g' = g + addedGlyphs`).
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) — `eliminate_not_minimalLift` (`[propext, Quot.sound]`), `stuck_not_resolvable` (`[]`), `minimalLift_rules_out_zero_cost` (`[propext, Quot.sound]`), `minimalLift_cost_unique` (`[propext, Quot.sound]`).
- **`Obstructed Inference / Countermodel`:** The three `EvolutionStep` branches (`eliminate`, `minimalLift`, `stuck`) are mutually incompatible for one `(S, need, C)`, and any two admissible resolving `minimalLift` witnesses under `C` agree on their minimal `addedGlyphs` (`minimalLift_cost_unique`). **Erasure/folding fence:** `eliminate` means zero added glyphs (`addedGlyphs = 0` under `g' = g + addedGlyphs`) and `LawfulLift.preservesPrior` preserves prior report separations; it cannot reduce the glyph inventory or merge previously distinct reports. Folding, cancellation, or collapse needs its own explicit contract (`OPEN`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §3 (`Jeremy's Two Laws` + explicit `stuck` boundary) and Table E of docs/refuted_and_open_register.md (historical; not in current tree).

##### 3.6 Conditional Capacity Lower Bound, Cantor Diagonal & `pow2` Backlog Growth (`GCA-C3-06`)

- **`Claim ID` & `Status`:** `GCA-C3-06` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:**
  - **Task:** Injectively distinguish `m` elements of `Fin m` (`∀ x y, S'.rep x = S'.rep y → x = y`).
  - **Comparison Class:** Stages `S'` satisfying `HasCapacity cap S'` (injective code into `Fin (cap S'.glyphCount)`).
  - **Cost Measure:** Declared expressive capacity `cap S'.glyphCount`.
- **`Lean / Code Receipt`:** [Ch03_SnMssnCapacity.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) — `bounded_capacity_forces_obstruction`, `capacity_lower_bound_of_resolves`, `pow2_ge_succ`, `backlog_never_zero`, `frugal_delta` (all `[propext, Quot.sound]`), `cantor_no_surjection` (`[propext]`); Python check `test_capacity_pigeonhole_and_frugal_backlog` in [test_chunk2_sn_endogenous.py](../../src/aleph/tests/ported_chapter_controls.rs).
- **`Obstructed Inference / Countermodel`:** Any report map `Fin (n + 1) -> Fin n` forces a static obstruction (`bounded_capacity_forces_obstruction`); no stage of capacity `< m` separates `Fin m` (`capacity_lower_bound_of_resolves`); no `P` parameterizes all predicates `P -> Bool` (`cantor_no_surjection`); and `pow2 s - s ≥ 1` grows by `pow2 n - 1` per frugal stage step (`backlog_never_zero`, `frugal_delta`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §3b (`Prompts 4 & 7`) and `glm/jeremys_insanity.lean` §§0–3.

---

#### Chapter 4 — Dynamic Horizon, One-Copy Complementarity & Endogenous Self-Improvement

Chapter 4 separates one-step lookahead failure from open-loop and adaptive finite-horizon equivalence (`SameReportTree ↔ obsTrajectory`), establishes one-copy complementary bit-erasing and policy-dependent XOR no-go bounds (`compSys`, `disturbSys`), and contrasts internal instrument calibration (`endogenous_self_improvement_unlocks_A`) against structural blind spots and parity-pooled mirror symmetries (`structural_limit_B_survives_all_self_improvement`, `mirror_pooling_cannot_recover_handedness`). All `17` public theorems compile in [fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) (`0 sorry`, `0 Classical.choice`, `0` custom `axiom` declarations), paired with exhaustive depth checks in [src/aleph/src/chapter_controls.rs](../../src/aleph/src/chapter_controls.rs).

##### 4.1 Dynamic Static-Predictor Refusal & Trajectory Equivalence (`GCA-C4-01`)

- **`Claim ID` & `Status`:** `GCA-C4-01` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Deterministic transition system `DynamicSystem X A P` with step map `step : X -> A -> X` and report map `rep : X -> P`.
- **`Lean / Code Receipt`:** [Ch04_HorizonAndEndogenous.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) — `no_static_next_predictor` (`[]`), `no_static_next_need_decoder` (`[Quot.sound]`), `sameReportTree_blinds_strategy` (`[propext]`), `sameReportTree_iff_obsTrajectory` (`[propext]`).
- **`Obstructed Inference / Countermodel`:** Matching depth-`(t + 1)` report trees force identical outputs across every depth-`t` adaptive strategy (`sameReportTree_blinds_strategy`) and coincide iff open-loop observation trajectories agree on all action words of length `≤ t` (`sameReportTree_iff_obsTrajectory`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §2 & §7 (`Self-Prompt 2`).

##### 4.2 Strict Depth-`(T + 1)` Horizon Separation (`GCA-C4-02`)

- **`Claim ID` & `Status`:** `GCA-C4-02` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:**
  - **Task:** Distinguish hidden Boolean coordinate `(false, 0)` from `(true, 0)` on `horizonSys T` (which reveals `s.1` only at `T + 1 ≤ s.2`).
  - **Comparison Class:** All adaptive strategies `AdaptiveStrategy Unit Bool Bool d`.
  - **Cost Measure:** Adaptive query depth `d`.
- **`Lean / Code Receipt`:** [Ch04_HorizonAndEndogenous.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) — `strict_horizon_separation` (`[propext, Quot.sound]`); Python sweep `test_horizon_separation_and_one_copy_disturbance_sensitivity` across `T = 0..4`.
- **`Obstructed Inference / Countermodel`:** Every strategy of depth `≤ T` fails via `SameReportTree (horizonSys T) (T + 1) (false, 0) (true, 0)`, whereas `runUnitsAndRead (T + 1)` resolves the pair at depth `T + 1`.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §7 (`strict_horizon_separation`).

##### 4.3 One-Copy Complementary Bit-Erasing (`compSys`) (`GCA-C4-03`)

- **`Claim ID` & `Status`:** `GCA-C4-03` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Single prepared copy `(z, x, none)` under `compSys`, where `.mZ` reveals `z` and resets `x := false`, while `.mX` reveals `x` and resets `z := false`.
- **`Lean / Code Receipt`:** [Ch04_HorizonAndEndogenous.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) — `no_adaptive_strategy_recovers_both_complementary_bits` (`[propext]`), `compSys_resolves_single_bit_at_horizon_one` (`[propext]`).
- **`Obstructed Inference / Countermodel`:** No finite adaptive strategy of any depth `t` recovers `(z, x)` jointly from one copy, even though depth `1` resolves either single bit (`compSys_resolves_single_bit_at_horizon_one`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §7 (`compSys`).

##### 4.4 Policy-Dependent One-Copy XOR Disturbance vs. Pairwise Separation (`GCA-C4-04`)

- **`Claim ID` & `Status`:** `GCA-C4-04` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** One-copy `ReplySystem` `disturbSys` on `BitPair = Bool × Bool` reading `bitAt x a` while erasing the complementary bit `!a`.
- **`Lean / Code Receipt`:** [Ch04_HorizonAndEndogenous.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) — `disturb_erases` (`[]`), `disturb_pairwise_detectable` (`[]`), `disturb_strategy_collision` (`[propext]`), `disturb_no_xor_recovery` (`[propext]`); Python check `test_horizon_separation_and_one_copy_disturbance_sensitivity` (`0/128` depth-2 solvers under erasure vs. `>0` when erasure is disabled).
- **`Obstructed Inference / Countermodel`:** Every distinct pair of `BitPair` states is separated by some 1-action experiment (`disturb_pairwise_detectable`), yet every fixed `ReplyTree Bool Bool Bool d` meets a policy-dependent colliding pair (`zeroPair`, `lostInput s`) with opposite XOR (`disturb_strategy_collision`, `disturb_no_xor_recovery`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §11 (`Codex Round 2`).

##### 4.5 Endogenous Self-Improvement vs. Invariant Structural Limits (`GCA-C4-05`)

- **`Claim ID` & `Status`:** `GCA-C4-05` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Ambient `ReplySystem` `ambientSys` with legal actions `probe`, `buildInstrument`, `inspectA` over `AmbientState = Bool × Bool × Bool`.
- **`Lean / Code Receipt`:** [Ch04_HorizonAndEndogenous.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) — `present_arrangement_blind_to_A` (`[propext]`), `endogenous_self_improvement_unlocks_A` (`[]`), `structural_limit_B_survives_all_self_improvement` (`[propext]`); Python check `test_endogenous_self_improvement_and_mirror_transversality`.
- **`Obstructed Inference / Countermodel`:** Policies satisfying `NoBuildAction` cannot distinguish `targetA` from uncalibrated state `false` (`present_arrangement_blind_to_A`), whereas legal execution `calibrateAndInspectA` unlocks `s.1` (`endogenous_self_improvement_unlocks_A`); by contrast, `targetB` (`s.2.1`) remains collapsed under every finite `ReplyTree` over `ambientSys` actions until an external `inspectB` channel is supplied.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §14 (`ASI Synthesis`).

##### 4.6 Mirror Parity Pooling vs. Transverse Channel (`GCA-C4-06`)

- **`Claim ID` & `Status`:** `GCA-C4-06` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** `MirrorState = Bool × Bool` with handedness involution `mirrorInv s = (s.1, !s.2)`, invariant channel `echoRep`, and transverse channel `asymRep`.
- **`Lean / Code Receipt`:** [Ch04_HorizonAndEndogenous.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) — `echoRep_inv` (`[]`), `mirror_pooling_cannot_recover_handedness` (`[]`), `mirror_transverse_channel_resolves` (`[]`); Python check `test_endogenous_self_improvement_and_mirror_transversality`.
- **`Obstructed Inference / Countermodel`:** Pooling `k` copies of any `mirrorInv`-invariant `echoRep` collapses handedness `s.2` for every decoder (`mirror_pooling_cannot_recover_handedness`), whereas pairing `(echoRep s, asymRep s)` resolves `s` cleanly.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §14 (`FUGU Mirror witness`).

---

#### Chapter 5 — Finite Obstruction Calculus, Multi-Observer Gluing & Cyclic Monodromy

Chapter 5 formalizes the gap between local consistency and global section gluing: local edge validity vs. global triangle coloring failure, mutual coherence of partial translations, linear-code parity shrinkage vs. sender-view conflict chromaticity (`K = 2` needing `3` tags), multi-observer family adequacy vs. cyclic `+1 mod 3` monodromy, constructive quotient `faithful_iff_noDrift` with cover-refinement invariance (`cover_refinement_preserves_drift`), and discrete `ℤ/2` / `ℤ` cycle cochain obstructions (`(2, 2, 2)`). All `36` public theorems compile in [fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) (`0 sorry`, `0 Classical.choice`, `0` custom `axiom` declarations), paired with finite controls in [src/aleph/src/chapter_controls.rs](../../src/aleph/src/chapter_controls.rs).

##### 5.1 Local Edge Validity, Partial Translations & Mutual Coherence (`GCA-C5-01`)

- **`Claim ID` & `Status`:** `GCA-C5-01` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Local 2-coloring predicate `localEdgeValid` on `Fin 3`, and partial maps `PartialTranslation P₁ P₂` with mutual inverse coherence `Coherent t` and symmetric identification `TransIdent t`.
- **`Lean / Code Receipt`:** [Ch05_ObstructionAndGluing.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) — `triangle_local_edges_valid_but_no_global_2coloring` (`[propext]`), `coherent_r12_inj`, `coherent_r21_inj`, `one_way_round_trip_not_coherent`, `sharedCore_fst_inj`, `sharedCore_snd_inj`, `r12_inj_with_r21_collapse_not_coherent`, `common_carrier_requires_partial_matching`, `coherent_implies_partial_matching`, `asymmetric_collapse_fails_partial_matching` (`[]`), `partial_coherent_non_total_example` (`[propext]`).
- **`Obstructed Inference / Countermodel`:** Local edge validity does not extend to a global 2-coloring on `C₃`; one-sided round trips break injectivity of `SharedCore` and `PartialMatching` (`one_way_round_trip_not_coherent`, `asymmetric_collapse_fails_partial_matching`), whereas mutual `Coherent` forces `PartialMatching (TransIdent t)`.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §4 (`Prompt 8`).

##### 5.2 Linear-Code Fiber Shrinkage & Sender-View Chromaticity (`GCA-C5-02`)

- **`Claim ID` & `Status`:** `GCA-C5-02` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Even-parity subspace of `Bool³`, 3-vertex path differences `pathDiff`, and finite maps `(q : X → P, h : X → H, f : X → Y)` with conflict graph `ViewConflict q h f`.
- **`Lean / Code Receipt`:** [Ch05_ObstructionAndGluing.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) — `even_parity_code_injective_on_first_two` (`[propext]`), `path_cochain_determined_by_diff_and_offset` (`[propext, Quot.sound]`), `validViewTag_iff_proper_coloring` (`[]`), `view_conflict_self_loop_blocks_all_tags` (`[]`), `sender_view_k2_needs_three_tags` (`[propext]`); Python check `test_monodromy_chromaticity_and_cochain_exactness` in [test_chunk3_foc_bell.py](../../src/aleph/tests/ported_chapter_controls.rs) (`0/8` 2-tag maps pass).
- **`Obstructed Inference / Countermodel`:** Even though every `senderQ`-fiber has size bound `K ≤ 2`, the induced `ViewConflict` triangle `{u, v, w}` blocks every 2-tag view encoder while `3` tags resolve `senderF` (`sender_view_k2_needs_three_tags`); a self-loop in `ViewConflict` blocks all finite tag budgets (`view_conflict_self_loop_blocks_all_tags`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §§5–5b (`Prompt 10`).

##### 5.3 Multi-Observer Family Adequacy vs. Cyclic `+1 mod 3` Monodromy (`GCA-C5-03`)

- **`Claim ID` & `Status`:** `GCA-C5-03` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Indexed `ObserverFamily X n P` (`JointRep`, `JointAdequate`) vs. three pairwise `Coherent` partial translations `(t12, t23, t31)` on `Fin 3` with `+1 mod 3` twist on `t31` and inhabited witness `c : C` where stated.
- **`Lean / Code Receipt`:** [Ch05_ObstructionAndGluing.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) — `joint_adequate_while_each_observer_obstructed`, `pairwise_coherent_triple_monodromy_fails`, `triple_monodromy_no_inhabited_carrier` (`[propext, Quot.sound]`), `triple_monodromy_forces_collapse` (`[propext]`), `empty_carrier_vacuously_commutes` (`[]`).
- **`Obstructed Inference / Countermodel`:** Each single observer can fail (`StaticObs`) while `JointRep` succeeds; conversely, pairwise coherent translations can fail `TripleCoherent` and force any inhabited carrier `C` to collapse (`triple_monodromy_no_inhabited_carrier`), whereas `Empty` vacuously satisfies the equations (`empty_carrier_vacuously_commutes`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §6 (`Self-Prompt 1`).

##### 5.4 `BundleTerms` Quotient `faithful_iff_noDrift` & Cover-Refinement Invariance (`GCA-C5-04`)

- **`Claim ID` & `Status`:** `GCA-C5-04` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Observer bundle `BundleTerms X n`, equivalence closure `TokenPath`, `NoDrift T`, structure-preserving embeddings `SubBundle T T'`, `twistedBundle`, and `flatBundle`.
- **`Lean / Code Receipt`:** [Ch05_ObstructionAndGluing.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) — `tokenPath_names`, `subBundle_lifts_path`, `flatBundle_has_faithful_carrier` (`[]`), `tracking_closes` (`[propext]`), `faithful_iff_noDrift`, `cover_refinement_preserves_drift`, `twisted_no_faithful_carrier`, `twisted_refinement_no_faithful_carrier` (`[propext, Quot.sound]`); Python check `test_monodromy_chromaticity_and_cochain_exactness` (`0` twisted global sections vs. `2` flat).
- **`Obstructed Inference / Countermodel`:** A faithful common carrier exists iff all closed token paths satisfy `NoDrift` (`faithful_iff_noDrift`); refining a drifted bundle (`twistedBundle`) with additional observers respecting `SubBundle` cannot restore a faithful carrier (`twisted_refinement_no_faithful_carrier`).
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §10 (`Codex Round 2`).

##### 5.5 Discrete `H¹(C₃; ℤ/2)` & Path Cochain Exactness (`GCA-C5-05`)

- **`Claim ID` & `Status`:** `GCA-C5-05` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** `Bool`-valued (`ℤ/2ℤ`) 0-cochains `Fin 3 → Bool` and coboundary operator `cycle3Delta`.
- **`Lean / Code Receipt`:** [Ch05_ObstructionAndGluing.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) — `cycle3_coboundary_even`, `cycle3_all_true_not_coboundary`, `path_every_1cochain_is_coboundary`, `cycle3_coboundary_iff_even`, `cycle3_single_defect_not_coboundary` (all `[propext]`); Python check `z2_coboundary_count = 4`.
- **`Obstructed Inference / Countermodel`:** Every 1-cochain on the open 3-path integrates (`path_every_1cochain_is_coboundary`), whereas on `C₃` a triple `(d₀, d₁, d₂)` is a coboundary iff its XOR sum vanishes (`cycle3_coboundary_iff_even`), blocking `(true, true, true)` and `(true, false, false)`.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §8 (`C₃` cohomology).

##### 5.6 Integer Cycle `(2, 2, 2)` Non-Exactness & CH11 Boundary (`GCA-C5-06`)

- **`Claim ID` & `Status`:** `GCA-C5-06` — `DERIVED_CONSTRUCTIVE` (Lean non-exactness) + `FINITE_CONTROL` (rational open-path & `ℓ¹` checks; written `(0, 6, 4)` table stays non-Lean per `Table A`).
- **`Holds On (Terms)`:** Integer 0-cochains `g : Fin 3 → Int`, coboundaries `(g 0 - g 1, g 1 - g 2, g 2 - g 0)`, and rational 3-edge weights `w = (2, 2, 2)`.
- **`Lean / Code Receipt`:** [Ch05_ObstructionAndGluing.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) — `int_cycle3_coboundary_sum_zero` (`[propext, Quot.sound]`), `int_cycle3_222_not_coboundary` (`[propext, Quot.sound]`); Python `Fraction` control `test_monodromy_chromaticity_and_cochain_exactness` (`path_tree_residual = 0`, `min_l1_222_over_Z = 6`).
- **`Obstructed Inference / Countermodel`:** Every integer 3-cycle coboundary sums to zero (`int_cycle3_coboundary_sum_zero`), blocking `(2, 2, 2)` (`int_cycle3_222_not_coboundary`) and keeping `ℓ¹ = 6` nonzero even when an open spanning path attains `0`. The archived CH11 `(0, 6, 4)` cost minimum is not credited to `tfq_0588` Lean.
- **`Provenance & Boundary Link`:** Reconstructs `grok_passes_5_plus_results.md` §1 (`Chapter 11 descent` / `WDP-CH11-P02`) & Table A of docs/refuted_and_open_register.md (historical; not in current tree).

---

#### Chapter 6 — Signed Bell Reconstructions & Negative-Mass Bounds

Chapter 6 establishes the nonnegative integer CHSH ceiling `|S| ≤ 2·W`, records PR-box local consistency alongside global non-existence over nonnegative weights, derives the tight signed negative-mass lower bound `W ≤ 2·N` (`N / W ≥ 1/2`) attained by `codexSignedPR` at `(W = 16, N = 8)`, and enforces the five-way separation among distinct `14/5` CHSH objects while keeping Hilbert / Tsirelson attainment explicitly `OPEN`. All `15` public theorems compile in [fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) (`0 sorry`, `0 Classical.choice`, `0` custom `axiom` declarations), paired with exact `Fraction` controls in [src/aleph/src/chapter_controls.rs](../../src/aleph/src/chapter_controls.rs).

##### 6.1 Finite Integer CHSH Inequality `|S| ≤ 2·W` (`GCA-C6-01`)

- **`Claim ID` & `Status`:** `GCA-C6-01` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Arbitrary nonnegative weight map `w : Assign → Nat` over `Assign = Bool⁴` and correlation terms `corrE00..E11`, `chshTerm`.
- **`Lean / Code Receipt`:** [Ch06_SignedBell.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) — `chshTerm_pm_two` (`[]`), `finite_chsh_bound` (`[propext, Quot.sound]`), `sumWeighted_chshTerm_decomp` (`[propext, Quot.sound]`).
- **`Obstructed Inference / Countermodel`:** Every deterministic 4-tuple takes `±2`, bounding any nonnegative linear combination linearly in `[-2·W, +2·W]`.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §8 (`Self-Prompt 3`) & `EmpiricalModel.lean`.

##### 6.2 PR-Box Local Consistency vs. Global Nonnegative Refusal (`GCA-C6-02`)

- **`Claim ID` & `Status`:** `GCA-C6-02` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Positive total nonnegative weight `0 < sumWeights w allAssigns` realizing `(M, M, M, -M)`.
- **`Lean / Code Receipt`:** [Ch06_SignedBell.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) — `pr_box_locally_consistent` (`[]`), `pr_box_no_global_distribution` (`[propext, Quot.sound]`).
- **`Obstructed Inference / Countermodel`:** Each single pair context (`E00..E11`) is individually realizable, yet no nonnegative global table hits `(M, M, M, -M)` because `finite_chsh_bound` forces `4·M ≤ 2·M`.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §8 & `grok_passes_5_plus_results.md` §2.

##### 6.3 Signed Positive/Negative Part Decomposition (`GCA-C6-03`)

- **`Claim ID` & `Status`:** `GCA-C6-03` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Arbitrary signed weight map `v : Assign → Int` split via `intPosPart` and `intNegPart`.
- **`Lean / Code Receipt`:** [Ch06_SignedBell.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) — `int_pos_sub_neg`, `sumInt_eq_pos_sub_neg`, `sumSignedWeighted_eq_pos_sub_neg`, `sumSignedWeighted_chshTerm_decomp` (all `[propext, Quot.sound]`).
- **`Obstructed Inference / Countermodel`:** Signed combinations factor algebraically into two nonnegative CHSH tables (`W_+` and `W_-`) subtracting linearly.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §8.

##### 6.4 Sharp Signed PR Negative-Mass Lower Bound `W ≤ 2·N` (`GCA-C6-04`)

- **`Claim ID` & `Status`:** `GCA-C6-04` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:**
  - **Task:** Realize the PR-box correlators `(W, W, W, -W)` with total signed mass `sumInt v allAssigns = W` (`W : Nat`).
  - **Comparison Class:** All signed weight functions `v : Assign → Int`.
  - **Cost Measure:** Negative mass `N = sumWeights (fun σ => intNegPart (v σ)) allAssigns`.
- **`Lean / Code Receipt`:** [Ch06_SignedBell.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) — `pr_box_signed_negative_mass_lower_bound` (`[propext, Quot.sound]`).
- **`Obstructed Inference / Countermodel`:** Combining `W = W_+ - N` with `4·W ≤ 2·(W_+ + N)` forces `W ≤ 2·N` (`N / W ≥ 1/2`); dropping positivity or signed consistency changes the PR-box task.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §8 (`Codex Prompt 10`).

##### 6.5 Tightness Witness `codexSignedPR` (`W = 16`, `N = 8`) (`GCA-C6-05`)

- **`Claim ID` & `Status`:** `GCA-C6-05` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Explicit signed table `codexSignedPR σ = 1 + chshTerm σ` on `Assign`.
- **`Lean / Code Receipt`:** [Ch06_SignedBell.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) — `pr_box_signed_negative_mass_tight` (`[]`); Python verification `test_signed_bell_negative_mass_and_five_14_5_separation` in [test_chunk3_foc_bell.py](../../src/aleph/tests/ported_chapter_controls.rs).
- **`Obstructed Inference / Countermodel`:** `codexSignedPR` takes `+3` on 8 rows and `-1` on 8 rows, achieving `W = 16`, `N = 8`, `2·N = W`, and PR-box correlators `(16, 16, 16, -16)`, showing the lower bound `W ≤ 2·N` is sharp.
- **`Provenance & Boundary Link`:** Reconstructs `gemini/jeremys_insanity.lean` §8 (`pr_box_signed_negative_mass_tight`).

##### 6.6 Five-Way Separation of `14/5` CHSH Objects & Open Tsirelson Boundary (`GCA-C6-06`)

- **`Claim ID` & `Status`:** `GCA-C6-06` — `DERIVED_CONSTRUCTIVE` (distinctness & integer checks); Hilbert/Tsirelson attainment stays `OPEN`.
- **`Holds On (Terms)`:** Scaled denominator-`10` tuples `q2Tuple10 = (6, 6, 8, -8)`, `isoTuple10 = (7, 7, 7, -7)`, `sec1911Tuple10 = (8, 8, 8, -4)`, `wignerTuple10 = (6, 8, 8, -6)`, plus cleared integer comparisons `14 > 2*5` and `14*14 < 8*25`.
- **`Lean / Code Receipt`:** [Ch06_SignedBell.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) — `chsh_14_5_gt_classical`, `chsh_14_5_lt_tsirelson_sq`, `five_14_5_tuples_share_score`, `five_14_5_tuples_pairwise_distinct` (all `[]`); Python `Fraction` control `test_signed_bell_negative_mass_and_five_14_5_separation` (`16` positive Q2 cells `p = (1 + x*y*E)/4`).
- **`Obstructed Inference / Countermodel`:** Sharing score `14/5` (`28/10`) does not identify the five objects (`five_14_5_tuples_pairwise_distinct`), and scoring below `2√2` does not construct Hilbert operators or discharge Tsirelson attainment (`GEN-WDP-O04` and Chapter 19 remain `OPEN`).
- **`Provenance & Boundary Link`:** Reconstructs `grok_passes_5_plus_results.md` §1 (`Bell and the rational witness`) & Table B of docs/refuted_and_open_register.md (historical; not in current tree).

---

#### Chapter 7 — Authorization Incompleteness, Capability Triad & Open-Terms Depth

Chapter 7 formalizes report-only authorization inadequacy, class-relative terminalization (`AIT-G5c`), the exact four-resource finite-memory agent capability boundary (`2 < n ∧ gate = true ∧ 2 ≤ b.slots ∧ 1 ≤ t`), open-terms unbounded history protocols (`HistoryInterface`), and the three-way separation of `Know`, `Accomplish`, and `Justifiably Certify`. Formal claims compile in [fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) (`46` public theorems: `18` `[]`, `17` `[propext]`, `11` `[propext, Quot.sound]`, `0 sorry`, `0` custom `axiom`s, `0 Classical.choice` under pinned `v4.33.0`), paired with finite Python controls in [src/aleph/src/chapter_controls.rs](../../src/aleph/src/chapter_controls.rs).

##### 7.1 Report-Only Authorization Incompleteness & Class-Relative Terminalization (`GCA-C7-01`)

- **`Claim ID` & `Status`:** `GCA-C7-01` — `DERIVED_CONSTRUCTIVE` (`AIT-G5c`); `OWE-4264` & `TFQ-0330` stay `OPEN`.
- **`Holds On (Terms)`:** Arbitrary `report : Proposal → Report`, `valid : Proposal → Bool` (`FactorsThrough`, `Adequate`) for report factoring; `NoTotalDecider allowed valid`, `allowed (acceptanceBit terminalize)`, `AcceptanceSound`, `RejectionSound`, and `TerminalClosed` for `AuthorizationTerminal` (`authorized | rejected | unresolved`).
- **`Lean / Code Receipt`:** [Ch07_AuthTriadOpenTerms.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) — `total_authorization_requires_adequacy`, `split_fiber_blocks_total_authorization`, `self_receipt_splits_validity`, `self_receipt_blocks_authorization`, `complete_receipt_decides_toy_contract`, `closed_two_sided_terminalization_is_acceptance_complete` (`[]`), `acceptance_bit_true_iff`, `acceptance_bit_decides_of_sound_complete`, `no_total_decider_blocks_sound_complete_authorization`, `no_total_decider_blocks_closed_two_sided_terminalization`, `finite_closed_terminalizer_remains_possible` (`[propext]`); Python witness in [test_chunk4_auth_wdp.py](../../src/aleph/tests/ported_chapter_controls.rs) (`test_auth_incompleteness_exact_agent_grid_and_replay_defeat`).
- **`Obstructed Inference / Countermodel`:** `selfReceipt` collapses `Packet` onto `Unit`, blocking total authorization, while `completeReceipt` separates the toy contract (`finite_closed_terminalizer_remains_possible`); whenever `NoTotalDecider` holds on `allowed`, closed two-sided terminalization is blocked (`no_total_decider_blocks_closed_two_sided_terminalization`).
- **`Provenance & Boundary Link`:** Reconstructs `experiments/0_u0_u1_genesis_results/authorization_incompleteness/` and preserves `OWE-4264` / `TFQ-0330` `OPEN` in docs/refuted_and_open_register.md (historical; not in current tree).

##### 7.2 Exact Four-Resource Agent Capability Boundary & Replay Defeat (`GCA-C7-02`)

- **`Claim ID` & `Status`:** `GCA-C7-02` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:**
  - **Task:** Compute `exactNeed authNeed` (`pubCheck x.1 && x.2`) across all `AgentWorld = BitPair × Bool` states on `agentArena n gate` or `replayArena v n`.
  - **Comparison Class:** Finite-memory scheduled `Candidate (agentArena n gate) b t Bool` programs (equivalently unrolled to `ReplyTree`).
  - **Cost Measure / Resource Tuple:** `(n, gate, b.slots, t)` where `2 < n`, `gate = true`, `2 ≤ b.slots`, and `1 ≤ t`.
- **`Lean / Code Receipt`:** [Ch07_AuthTriadOpenTerms.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) — `padTree_runs`, `drive_bisim`, `same_under_bisim`, `decodeBool_encode`, `idleSched_mem`, `agent_replay_no_grant` (`[]`), `unroll_runs`, `no_call_collision`, `disturb_schedule_no_xor`, `agent_requires_call`, `agent_access_wins` (`[propext]`), `agent_sealed_bisim`, `agent_no_grant`, `agent_requires_memory`, `agent_exact_boundary` (`[propext, Quot.sound]`); Python `16`-cell grid & negative controls in `test_auth_incompleteness_exact_agent_grid_and_replay_defeat`.
- **`Obstructed Inference / Countermodel`:** Dropping any one of `2 < n`, `gate = true`, `2 ≤ b.slots`, or `1 ≤ t` defeats every candidate (`(3, True, 2, 1)` only), and constant-value oracle replay (`replayArena v n`) defeats all candidates (`0` winners across the `16`-cell grid for both `v = false` and `v = true`).
- **`Provenance & Boundary Link`:** Reconstructs `ASI/OpenTerms.lean` (`agent_exact_boundary`, `agent_replay_no_grant`) & `gemini/jeremys_insanity.lean` §11 (`disturb_schedule_no_xor`).

##### 7.3 Open-Terms History Interfaces & Persistent Step-Invariant Inability (`GCA-C7-03`)

- **`Claim ID` & `Status`:** `GCA-C7-03` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Unbounded `HistoryInterface`, `WorldSource I`, `OpenPolicy I Y`, `AgreeDepth E F d h`, and `StepInvariant E F R`.
- **`Lean / Code Receipt`:** [Ch07_AuthTriadOpenTerms.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) — `runOpen_zero`, `runOpen_succ`, `agree_all_depths` (`[]`), `same_decision_of_agree`, `answer_unique`, `persistent_inability` (`[propext]`).
- **`Obstructed Inference / Countermodel`:** Whenever `f x ≠ f y` and `StepInvariant (E x) (E y) R` holds at `h`, no unbounded `OpenPolicy` can terminate differently on `E x` and `E y` at any finite depth (`¬ RecoversAtAnyDepth E h f`).
- **`Provenance & Boundary Link`:** Reconstructs `ASI/OpenTerms.lean` (`persistent_inability`).

##### 7.4 Open-Future Non-Certifiability & Exact Address-Exhaustion Threshold (`GCA-C7-04`)

- **`Claim ID` & `Status`:** `GCA-C7-04` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:**
  - **Task:** Soundly certify `witnessExhausted m` on `witnessSource none b` by step `D` (`runOpen (witnessSource none b) p D [] = some true`).
  - **Comparison Class:** `OpenPolicy witnessProtocol Bool` policies satisfying `WitnessSound A p`.
  - **Cost Measure / Horizon Bound:** Query depth `D` (`h.length + d ≤ n` on open addresses `n : Nat`).
- **`Lean / Code Receipt`:** [Ch07_AuthTriadOpenTerms.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) — `no_finite_certificate_of_open_alternatives` (`[propext]`), `witness_sealed_blind`, `witness_same_prefix`, `witness_retrieve`, `witness_eventually_reads`, `witness_cannot_certify_exhaustion`, `inspect_silent`, `inspect_live`, `witness_exhaustion_by_D_iff` (`[propext, Quot.sound]`); Python `test_open_terms_exhaustion_threshold_and_capability_triad` (`D = 3`, hidden `3` mimics silent until `D` rises to `4`).
- **`Obstructed Inference / Countermodel`:** Without a bounded cutoff `∀ n, A n → n < D`, any sound certificate on `witnessSource none b` fails at every depth `d` because address `some d` matches the silent prefix up to depth `d` while revealing `b` at depth `d + 1`.
- **`Provenance & Boundary Link`:** Reconstructs `ASI/OpenTerms.lean` (`witness_exhaustion_by_D_iff`).

##### 7.5 Separating `Know` vs. `Accomplish` vs. `Justifiably Certify` (`GCA-C7-05`)

- **`Claim ID` & `Status`:** `GCA-C7-05` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** `triadSys` (`readLeft | readRight | setTarget u v`), `steerTo u v`, `VerifierSound verify`, and `VerifierComplete verify send` inspecting `w.1` without independent `w.2` grounding.
- **`Lean / Code Receipt`:** [Ch07_AuthTriadOpenTerms.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) — `know_without_certify_gap` (`[]`), `accomplish_target_without_knowing_prestate`, `certify_succeeds_with_anchored_witness` (`[propext]`); Python check in `test_open_terms_exhaustion_threshold_and_capability_triad`.
- **`Obstructed Inference / Countermodel`:** `steerTo u v` sets every initial `BitPair` to `(u, v)` in one step while `ReplyTree` still fails `pairXor`; conversely, no `verify : Bool → Msg → Bool` reading only `w.1` is both sound and complete for `w.2 = true`, whereas anchored `anchoredCheck w (Prod.snd w)` closes both.
- **`Provenance & Boundary Link`:** Reconstructs `ASI/OpenTerms.lean` §4 (`CapabilityTriad`).

##### 7.6 Action-Coupled vs. Inert Self-Certification & Chunk 4 `#print axioms` Discipline (`GCA-C7-06`)

- **`Claim ID` & `Status`:** `GCA-C7-06` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Binary self-prediction loop `c = true ↔ post x c = true` under `postCoupledBit _ c = !c` vs. `postInertBit x _ = x`, plus `#print axioms` audit in [Audit_AllAxioms.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean).
- **`Lean / Code Receipt`:** [Ch07_AuthTriadOpenTerms.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) — `action_coupled_self_certification_blocked`, `inert_self_certification_succeeds` (both `[]`); Python `coupled_solution_count = 0` vs. `inert_solutions = {False: [False], True: [True]}`.
- **`Obstructed Inference / Countermodel`:** Action-coupled predictions have zero Boolean fixed points (`¬ ∃ c, c = true ↔ !c = true`), blocking unguarded self-certification even where passive `postInertBit` succeeds.
- **`Provenance & Boundary Link`:** Reconstructs `ASI/OpenTerms.lean` (`action_coupled_self_certification_blocked`) and enforces clean `#print axioms` hygiene across Ch. 1–7.

---

#### Chapter 8 — Direct Typed Interface into the Witnessed Difference Programme (`06_wdp`)

Chapter 8 specifies the machine-checked typed boundary handed from the reconstructed Genesis arc directly to `dag/derivations/06_wdp`: `WD2` Moore-machine horizon equivalence, `WDP-CH14`/`CH15` five-field institutional packets, the exact `GEN-WDP-73` bounded arena census (`29,771`), `TFQ-0581` affine abstention and linear covering bound (no fabricated ceiling), `TFQ-0570` / `TFQ-0566` / `TFQ-0555` antisymmetry controls, and explicit `openObligation` frontier preservation. Formal claims compile in [fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) (`22` public theorems: `14` `[]`, `2` `[propext]`, `6` `[propext, Quot.sound]`, `0 sorry`, `0` custom `axiom`s, `0 Classical.choice` under pinned `v4.33.0`), and all `255` theorems across `Ch01`–`Ch08` pass [Audit_AllAxioms.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) under `v4.33.0` (`-DwarningAsError=true`).

##### 8.1 `WD2` Finite Moore-Machine Horizon Relations & Factored Reports (`GCA-C8-01`)

- **`Claim ID` & `Status`:** `GCA-C8-01` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Deterministic `MooreMachine S A O` with observation `obs`, step `step`, and length-bounded word relation `Related M n x y` for words `w.length ≤ n`.
- **`Lean / Code Receipt`:** [Ch08_WdpInterface.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) — `related_refl`, `related_symm`, `related_trans`, `related_mono`, `word_kernel_agreement`, `factored_report_preserves_related`, `unfactored_report_splits_r0` (all `[]`).
- **`Obstructed Inference / Countermodel`:** `Related M n` forms an equivalence relation nested monotonically in horizon `n`, and any readout factoring through `M.obs` respects `Related M n`, whereas an identity state probe on `unfactored_report_splits_r0` separates `false` and `true` despite `Related M 0 false true`.
- **`Provenance & Boundary Link`:** Reconstructs `dag/derivations/06_wdp` `WD2` finite operational relation interface.

##### 8.2 `WDP-CH14`/`CH15` Institutional Authority Five-Tuple & Refusal Chain (`GCA-C8-02`)

- **`Claim ID` & `Status`:** `GCA-C8-02` — `DERIVED_CONSTRUCTIVE`.
- **`Holds On (Terms)`:** Five-field institutional `AuthorityPacket` `(receipt, jurisdiction, perm, proc, appeal)` (distinct from Chapter 2's `(D, F, I, U, Q)` regime tuple) and presentation map `q : X → P`, `out : P → Y`.
- **`Lean / Code Receipt`:** [Ch08_WdpInterface.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) — `same_presentation_same_output`, `four_step_authority_refusal_chain` (both `[]`).
- **`Obstructed Inference / Countermodel`:** Single presentation equality `q x = q y` collapses any observer output `out (q x) = out (q y)`, and four explicit packets step distinctly across `receipt -> proc -> perm -> appeal` so witness-only status does not authorize standing.
- **`Provenance & Boundary Link`:** Reconstructs `dag/derivations/06_wdp/tfq_0588_wdp_ch11_intersubjective_presentation_descent.md` and `WDP-CH14`/`WDP-CH15`.

##### 8.3 `GEN-WDP-73` Bounded Combinatorial Arena Census (`29,771`) (`GCA-C8-03`)

- **`Claim ID` & `Status`:** `GCA-C8-03` — `DERIVED_CONSTRUCTIVE` / `FINITE_CONTROL`.
- **`Holds On (Terms)`:** Recursive Pascal identity `chooseNat` summing `1 + 15 + 495 + 4 * chooseNat 22 4`.
- **`Lean / Code Receipt`:** [Ch08_WdpInterface.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) — `gen_wdp_73_arena_count` (`[]`); Python `math.comb` check in [test_chunk4_auth_wdp.py](../../src/aleph/tests/ported_chapter_controls.rs) (`test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555`, `gen_wdp_73_count = 29771`).
- **`Obstructed Inference / Countermodel`:** Fixes the exact finite combinatorics of the `GEN-WDP-73` arena scan without extrapolating beyond its bounded family.
- **`Provenance & Boundary Link`:** Reconstructs `GEN-WDP-73` combinatorial census anchored in docs/refuted_and_open_register.md (historical; not in current tree).

##### 8.4 `TFQ-0581` Thickened Affine Abstention & Linear Covering Inequality (`GCA-C8-04`)

- **`Claim ID` & `Status`:** `GCA-C8-04` — `DERIVED_CONSTRUCTIVE` (linear `L ≤ N · (2·eps)` only); quadratic/ceiling `N^2` claims remain `REFUTED`.
- **`Holds On (Terms)`:**
  - **Task:** Classify integer probe `y : Int` or cover span `L : Int` using `N : Nat` thickened affine cells of width `cellWidth ≤ 2 * eps`.
  - **Comparison Class:** `classifyThickenedAffine c0 c1 eps y` (`Int` decision windows `y ≤ c0 + eps ∧ y < c1 - eps` vs. `c1 - eps ≤ y ∧ c0 + eps < y`, else `.abstainNoRule`).
  - **Cost Measure / Covering Bound:** Total covered span `L ≤ (N : Int) * (2 * eps)`.
- **`Lean / Code Receipt`:** [Ch08_WdpInterface.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) — `thickened_affine_far_exterior_decided` (`[]`), `thickened_affine_dyadic_covering_bound` (`[propext]`), `thickened_affine_decide0_sound`, `thickened_affine_decide1_sound`, `thickened_affine_boundary_abstains` (all `[propext, Quot.sound]`); Python `test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555` (`far_left="decide0"`, `sep_gap="abstainNoRule"`, `far_right="decide1"`, `overlap_mid="abstainNoRule"`).
- **`Obstructed Inference / Countermodel`:** Far-exterior separation holds on `y ≤ c0 + eps` when `c0 + 2*eps < c1`, boundary/overlap points abstain to `.abstainNoRule`, and union-bound covering scales linearly (`L ≤ N·(2·eps)`) without claiming `N^2` ceiling capacity (`slice_1_tfq_0581_covering_bound.md`).
- **`Provenance & Boundary Link`:** Reconstructs `documentation/grok_passes/slice_1_tfq_0581_covering_bound.md` (not present in this checkout) and Table B of docs/refuted_and_open_register.md (historical; not in current tree).

##### 8.5 `TFQ-0570` Jurisdiction Split, `TFQ-0566` Irreflexive Cut & `TFQ-0555` Antisymmetry (`GCA-C8-05`)

- **`Claim ID` & `Status`:** `GCA-C8-05` — `DERIVED_CONSTRUCTIVE` (with `TFQ-0570` constant-true firewall preserved).
- **`Holds On (Terms)`:** `ReceiptStandingModel` (`modelWithStanding` vs. `modelWithoutStanding`), `[DecidableEq X]` observer test `(· == x)`, and `antisymExcess e x y = e x y - e y x` on `Fin 3 → Fin 3 → Int`.
- **`Lean / Code Receipt`:** [Ch08_WdpInterface.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) — `receipt_verification_independent_of_jurisdiction`, `irrefl_cut_iff_observer_separates` (`[]`), `antisym_excess_loop_zero`, `antisym_excess_skew`, `antisym_excess_raising_is_coboundary` (`[propext, Quot.sound]`), `carrier_identification_breaks_same23_loop` (`[propext]`); Python exact edge-raising & broken-loop (`1`) controls in `test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555`.
- **`Obstructed Inference / Countermodel`:** Constant-true receipt validators (`modelWithStanding` vs. `modelWithoutStanding`) remain indistinguishable on digests despite opposite jurisdiction/appeal fields (`TFQ-0570`); raising scalar node potentials changes `antisymExcess` only by the exact coboundary `2*(g x - g y)` (`0` around `C3`), whereas identifying two nodes directly (`eIdent 0 1 = 1`) yields non-zero cycle excess (`TFQ-0555`).
- **`Provenance & Boundary Link`:** Reconstructs `TFQ-0570`, `TFQ-0566`, and `TFQ-0555` fences in Table A & B of docs/refuted_and_open_register.md (historical; not in current tree).

##### 8.6 Explicit Open-Frontier Handoff Register (`GEN-WDP-O01..O05`, `OWE-*`) (`GCA-C8-06`)

- **`Claim ID` & `Status`:** `GCA-C8-06` — `OPEN` (typed boundary preservation).
- **`Holds On (Terms)`:** Closed inductive `FrontierId` enumeration of the `13` un-discharged obligations mapped by `frontierStatusOf : FrontierId → FrontierStatus` to `.openObligation`.
- **`Lean / Code Receipt`:** [Ch08_WdpInterface.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) & [Audit_AllAxioms.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) — `all_frontier_items_remain_open` (`[]`); Python count `frontier_count = 13` in `test_wdp_interface_gen_wdp_73_tfq0581_and_tfq0555`.
- **`Obstructed Inference / Countermodel`:** None of `owe05`, `glyphSpellingBridge` (`S(2)->S(3)`), `seeds15Partial`, `genWdpO01..O05`, `owe06Window`, `owe4264`, `tfq0330`, `owe350`, or `r7Img10` is discharged inside Chapters 1–8; each stays typed `.openObligation` at the WDP handoff interface.
- **`Provenance & Boundary Link`:** Ties Chapters 1–8 directly to Table C of docs/refuted_and_open_register.md (historical; not in current tree) (`GEN-WDP-O01..O05`, `OWE-05`, `OWE-06`, `OWE-350`, `OWE-4264`, `TFQ-0330`, `R7`/`IMG-10`).

---

#### Appendices & Cutover Custody

- **Worked Examples:** [docs/worked_examples_appendix.md](docs/gen/worked_examples_appendix.md) — tabular index pairing finite Python control outputs across Chapters 1–8 with their compiled Lean 4 modules.
- **Cutover & Caller Retirement Runbook:** docs/cutover_runbook.md (historical; not in current tree) — post-review sequence covering the `354` `editable_active` paths in docs/caller_impact_audit.tsv (historical; not in current tree), non-mutation fences for `34` `frozen_or_hash_locked` paths, legacy removal over the `2,537` rows in docs/provenance_crosswalk.tsv (historical; not in current tree), and legacy `test_witness_tower.py` disposition.
- **Automated Verification Entrypoints:** `code/verify_lean4_atlas.py` (historical script, retired 2026-12-27) (`leanprover/lean4:v4.33.0` + `--also-v435`), `code/verify_atlas_bindings.py` (historical script, retired 2026-12-27) (`48`/`255`/`16`/`13` 1-to-1 checks + `code/tests/test_atlas_bindings.py` (historical script, retired 2026-12-27)), and `code/verify_chunk0_custody.py` (historical script, retired 2026-12-27).

---

#### Claim Hygiene Summary

1. **What it supports:** Constructive Lean 4 compilation (`leanprover/lean4:v4.33.0`, `-DwarningAsError=true`) of all `255` public theorems across [Ch01_GroundAndDiff.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) (`33`), [Ch02_FibersAndU1.lean](../../fm/lean/Aleph/Core/7.0.GenesisGroundAndFibers.lean) (`35`), [Ch03_SnMssnCapacity.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) (`51`), [Ch04_HorizonAndEndogenous.lean](../../fm/lean/Aleph/Core/7.1.GenesisCapacityAndHorizon.lean) (`17`), [Ch05_ObstructionAndGluing.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) (`36`), [Ch06_SignedBell.lean](../../fm/lean/Aleph/Core/7.2.GenesisGluingAndBell.lean) (`15`), [Ch07_AuthTriadOpenTerms.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) (`46`), and [Ch08_WdpInterface.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) (`22`); complete `#print axioms` census in [Audit_AllAxioms.lean](../../fm/lean/Aleph/Core/7.3.GenesisAuthAndWdp.lean) (`0 Classical.choice`, `0 sorryAx`, `0` custom `axiom`s under pinned `v4.33.0`); `1-to-1` machine verification across `48` claims, `255` theorems, `16` Python chunk tests, `2` binding tests, and `13` register tokens; and documented worked examples + post-PR cutover runbook.
2. **What it does not support:** Modifying or deleting any of the `2,537` legacy files or `354` `editable_active` external callers before explicit human PR review/cutover approval, Hilbert/Tsirelson attainment in Chapter 6, CH11 Lean credit for `(0, 6, 4)`, `TFQ-0581` ceiling capacity, treating `markedAlpha`/`markedOmega` as the foundational `U₀ → U₁` passage, treating `NonZeroHomology1` as ordinary nonzero homology, treating `glyphCount` as a spelled glyph minimum, treating `WitnessTower` as forced progress, equating `eliminate` with folding/collapse, or discharging any `13` typed `.openObligation` frontier items (`owe05`, `glyphSpellingBridge`, `seeds15Partial`, `genWdpO01..O05`, `owe06Window`, `owe4264`, `tfq0330`, `owe350`, `r7Img10`) or the `ANA-000` admission/folding contract.
3. **Narrowest defensible claim:** On their stated `Terms`, the atlas establishes `GCA-C1-01..06` through `GCA-C8-01..06` across `255` Lean theorems (`0 Classical.choice` on pinned `v4.33.0`) and `18` Atlas Python unit tests — with Chapters 1–3 as the active core foundation (including four explicit boundary witnesses) and Chapters 4–8 in deferred scope — while preserving all `2,537` baseline legacy files untouched and keeping all open obligations and refutations intact.
4. **Next test needed:** Draft and test the `ANA-000` admission/folding contract (one explicit judgment, one transformation, and a witness of what survives or fails) before connecting `EvolutionStep` certificates into the first justified `S(n)` tower step.

## Part X: WDP absorption (ANA-004-WDP → One–Aleph, PR #1584)

ANA-004-WDP is retired as a separate mathematical programme for the
modules consolidated here; its manuscript and historical claim IDs
(`GEN-WDP-01`…`GEN-WDP-75`, `WD2-L1`, `WD2-T1`…`WD2-T6`) are preserved
in place as provenance, with surviving content owned as follows.
Conditional downstream mathematics is not presented as a consequence of
primitive difference without its admissions.

### Primitive witnessed distinction
Canonical owner `fm/lean/Aleph/1.1.0.0.11.Difference.lean`
(`WitnessedDifference.PrimitiveDifference`, parity as an admitted
decidable-equality readout into `Option Bool`). MinusOne unique content
(scope system, bipartite escape, Lawvere/projection-obstruction
separation, magmoidal diagonal, kernel/image incidence, coupled
two-edge kernels) migrated into
`fm/lean/Aleph/0.0.0.0.0.MinusAlephCore.lean`; paper-local
`AlephCore/0.0.MinusAlephCore.lean` deleted.

### Relations and comparison
Apartness owners remain `0.0.1.2.0.Apartness`,
`0.0.2.1.3.PositiveApartness` (cotransitivity, non-apartness
transitivity, Fin 3 symmetric non-cotransitive countermodel),
`0.0.2.5.1.ApartFirst` (tightness). A general witnessed irreflexive
relation is not apartness.

### Functional obstruction and descent
Canonical owner `Aleph.Discovery.FiberDescent`
(`0.2.3.1.3.FiberDescent.lean`), now including surjective presentation
descent, section factorization, factor uniqueness under surjectivity,
and the retraction-defect package absorbed from
`AlephCore/8.0.WitnessedDifference.lean` (deleted). Choice-free realized-
quotient descent, classical total descent, supplied-section
factorization, and image-vs-whole-type uniqueness remain distinct.

### Refinement, Lift and Forget
`fm/lean/Aleph/FiniteControlDescent.lean`: `EqUpTo`, `liftKernel`
(static adequacy), `stableLiftKernel` (transition-stable, strict in
general), bounded distinction search. See TFQM-87.

### Authorization boundaries
Owners unchanged: `0.0.0.0.5.AuthIncompleteness`,
`0.0.0.0.7.CriterionRetention`, `0.0.0.0.8.GenerativeReconstruction`.
Executable separation extraction remains `extractSep_*` in
`AlephCore/1.5.FaithfulNormalization.lean`.

### Finite distinction carriers and history escape
WD2 owners are the fm copies `1.1.0.0.198.FiniteDistinction`
(superset: sharp stabilization `m-2`, no-escape, shortest witnesses)
and `1.1.0.0.204.BehavioralQuotient`; WDP copies deleted, importers
rewired. Checked-through-horizon, verified-stable-partition, and
proven-for-all-words remain distinct; upper bound and sharp witness
are separate results. The literal `H+3` countdown form was not found;
nearest formalized families are depth `m-2` (WD2, 2-class readout) and
depth `m-1` (One countdown, constant report + refusal).

### Conditional additive/cohomological structure
WDP Core/Difference/Descent/Obstruction/Observer/Measurement modules
were exact duplicates of fm owners and were deleted (128 declarations
censused; importers rewired). Cohomological obstruction (exactness,
closedness, gauge-class closure, residual mass in
`1.1.2.0.0.Obstruction`) is not pre-linear functional obstruction.
Raw mass of an exact cochain need not vanish; quotient residual mass
is the separate quantity. `l1Mass`/`closureMass`/`CochainComplex2`/
`int_triangle_d1_d0` do not exist at this head.

### Conditional measurement and observer results
Discrete ℓ¹ characterizations already exist in Aleph
(`0.4.1.3.0.CoordinateWiseGauge`, `0.4.1.6.0.SignedCoordinateGauge`,
`0.4.1.11.3.GaugeCountermodels`) under disjoint-support additivity,
basis symmetry/equality, homogeneity, normalization, with independence
countermodels. The real ℓ¹ characterization (positive finite
dimension, disjoint additivity, signed permutation symmetry, unit
normalization, scalar subadditivity, dyadic scaling, local upper
boundedness; scalar reduction, continuity at zero, midpoint convexity,
slope monotonicity + dyadic invariance forcing linearity; Lipschitz
bound relative to ℓ¹ metric) is OPEN FOR FORMALIZATION in the external
dependency layer. Neither discrete nor real ℓ¹ is derived from
primitive difference alone.

## Part XI: No bottom in Lean — why Aleph IR sits beneath Lean

Evidence labels in this part: **[VERIFIED-IN-TREE]** = checked against
this repository at main `cbca2e50` and, where an axiom set is named,
compiled with the pinned `leanprover/lean4:v4.35.0`;
**[EXTERNAL-REVIEW]** = the supplied excerpt-based, uncompiled review
(eight Lean excerpts) whose verdict this part records;
**[PROGRAM]** = Jeremy's stated program, attributed, not a proved
claim; **[OPEN]** / **[CONJECTURE]** as marked. No claim status in the
ledgers is changed by this part. `AuthorityEffect: None.`

### The verdict, and what it is for

**[EXTERNAL-REVIEW]** Verdict: **NO BOTTOM IN LEAN**. The dependency
order of the supplied modules has no import cycle, but also no single
minimal element: it is an antichain of incomparable minima
(`PreMark.Read`, `Empty`/`Unit` mark carriers, `Role`/`Polarity`,
`Receipt`/`Ends`, `One.AuthorityEffect`, finite test carriers, …),
each statable only on host terms. A minimal antichain inside Lean is a
frontier of the host, not a floor beneath it: every element's
statability already takes `Type`/`Prop`, dependent functions, identity,
or an inductive former as a term.

**[PROGRAM]** This is not a defeat or a stopping point; it is precisely
the justification for Aleph IR existing beneath Lean. Aleph IR is a
pre-Lean — a system simpler than Lean, "Lean minus one, Lean minus
two" — meant to absorb the ~200,000 Lean files generated in recent
months in this estate and show it can be done simpler. The
Lean-internal `MinusOne`/`PreMark`/`Mark` owners are models of the
primitive inside the host; the IR (`omega_engine/alephir/`,
reference only in this part) is where the pre-Lean
occurrence/confrontation calculus and corpus absorption actually live.

**[PROGRAM]** The primitive is a demand and potentially a
report/presentation/admission. Downstream, Lift and Forget are the two
rules: find a primitive difference, then remove the obstruction or
build structure. Projection Obstruction plus Witnessed Difference are,
in this program, sufficient to generate the cosmos. The target is
below type, category, HoTT, and higher category theory — below
ontology itself, since type and category are containers/ontologies;
no ambient time/space, only comparison and comparison of comparisons,
with relativity/QM/Hilbert space as downstream human stories/readouts.
Pre-Lean means before bits/Shannon/Turing/binary/number/set. This
paragraph is program motivation, separated from the verified results
below; it proves nothing by itself.

### Canonical owners; the rejected anthologies

**[VERIFIED-IN-TREE]** Canonical owners: `AlephCore.Kernel` in
`fm/lean/Aleph/Core/1.0.Core.lean` (historical `lean4/AlephCore/1.0.Core.lean`, retired 2026-12-27) owns `O`, `Factors`, `O_blocks_factors`;
`fm/lean/Aleph/0.0.0.0.0.MinusAlephCore.lean` owns `Confrontation`, `Role`,
`Port`, `Polarity`, `LocusEq`, `HasHit`/`HasMiss`, `Coherent`,
`SelfPairing`, and the port-level Lawvere obstruction;
`0.0.0.0.0.PreMark.lean` and `0.0.0.0.0.Mark.lean` own the reading and
one-token models.

**[VERIFIED-IN-TREE]** Neither `BottomMost` nor a finite `Seam` nor
duplicate `MinusOneResearch` declarations exist in the three target
trees, and none is added. **[EXTERNAL-REVIEW]** Both candidates are
duplicate anthologies of the owners above: `BottomMost` (isolated
`PreMark` section, no Terms section, incomplete census, unpriced
`Bool`) and the finite `Seam` (disciplined finite construction, but a
duplicate root whose blanket host term prices Lean as metalanguage
rather than deriving beneath it; standalone cross-kernel section).
Duplicate roots are rejected, not canonized; no new owner, no shim.

### Why the in-tree candidates are not a bottom

- **`One.PreGenesis` bridge** (`fm/lean/Aleph/Core/0.1.PreGenesisBridge.lean`, historical `lean4/AlephCore/0.1.PreGenesisBridge.lean`, retired 2026-12-27).
  **[VERIFIED-IN-TREE]** It defines
  `UnorderedOccurrence X := Quot (@SamePair X)` and uses `Quot.sound`;
  `funext` in `d2_initial`/`oneOcc_initial`/`licensed_induced_initial`;
  `Bool` as the two-point report carrier; `List UInt8`/`String` bytes.
  Compiled census: `licensed_has_unique_occurrence`,
  `oneOcc_iso_d2`, `licensed_induced_initial`,
  `licensed_induced_iso_oneOcc_and_d2`,
  `licensed_models_beginning_and_iso_oneOcc`, and
  `pregenesis_running_pair` depend on `[Quot.sound]`;
  `acceptsIndexed_models_beginning` and
  `dropping_unique_fibers_collapses_relation` on
  `[propext, Quot.sound]`; `receive_exact`,
  `inscription_underdetermines_floor`, and
  `bytes_underdetermine_occurrence` on no axioms. The in-tree header
  made no zero-axiom/no-quotient claim to correct; it now states the
  host Terms and the fence explicitly, and the census names the
  previously omitted `receive`, `carrier_pair_has_unique_occurrence`,
  `d2_initial`, and `oneOcc_initial`. The census remains a named
  subset, not every declaration **[OPEN: full census]**.
- **`AlephCore.«1.0.Core»`**. **[VERIFIED-IN-TREE]** Not `Init`-only: imports
  `Std.Data.HashMap`; classical completion uses `Classical.choice`,
  report fibers use `Quotient`/`Quotient.sound`. Compiled:
  `Kernel.total_factorization` and `Kernel.free_or_paid` depend on
  `[propext, Classical.choice, Quot.sound]`;
  `Kernel.O_blocks_factors` on no axioms. Canonical kernel owner, not
  a bottom; constructive and classical classes stay separate.
- **`AlephCore.«1.1.Aleph»` / `AlephCore.«1.2.AlephIR»`**. **[VERIFIED-IN-TREE]**
  Downstream imports; `Algebra.transport` uses `funext`/`propext`
  (compiled axiom set `[propext, Quot.sound]`), support-repair uses
  `Classical.byContradiction`. The AlephIR module
  is a Lean-internal model of the IR facets, not the pre-Lean system.
- **`fm/lean/Aleph` PreMark/Mark/MinusOne**. **[VERIFIED-IN-TREE]**
  Compiled censuses: PreMark (4 named) and Mark/EmptyCarrier (8 named)
  zero-axiom; MinusOne confrontation/Lawvere/scope census zero-axiom
  **except** the functional bit bridge
  (`bitConfrontation_coherent`,
  `bitConfrontation_obstruction_iff_kernelO`), which depends on
  `[propext]` — the header's former file-wide zero-axiom wording is
  corrected to that scope. Zero axioms inside Lean is still inside
  Lean: `Read S` takes the shape and universe as terms, the mark is a
  host inductive, and `Confrontation` has a Lean type `Tok`, a total
  `verdict`, and a `Prop`-valued `Glue`. Models of the primitive, not
  the primitive.

### The pre-Lean primitive, as specified

**[EXTERNAL-REVIEW] / [CONJECTURE]** What a system beneath Lean would
have to express, and what the IR is for: a proof-relevant
occurrence/confrontation calculus with occurrences/tokens that exist
only when exhibited (no total carrier with a total verdict function);
two ports/roles per occurrence without a global carrier; exhibited
hit/miss, where a miss is a witnessed non-separation, not
negation-by-failure; gluing/identification as an explicit
proof-relevant relation with closure, not a quotient axiom; no ambient
equality (locus equality is defined by gluing; token equality is not a
term); no global universe or type of all types, local fibers only;
contexts/cut/interaction so confrontation composes rather than merely
tabulates. **[PROGRAM]** In Jeremy's terms: a demand, potentially a
report/presentation/admission, and comparison of comparisons — before
bits, number, set, type, or category are available as containers.

What Lean takes as terms, and therefore cannot state beneath itself:
sorts `Type`/`Prop` and the universe hierarchy; inductives (`Empty`,
`Unit`, `Bool`, `Option`, `List`, `Quot`); dependent function types;
identity with its eliminator and proof irrelevance; quantifier logic;
and, where used, quotient soundness and extensionality. Descent from
each antichain minimum either exits to one of these host terms or
circles back to a duplicate owner **[EXTERNAL-REVIEW, verified above
for the in-tree owners]**.

### Downstream Terms prices

- **Lawvere diagonal: partially derivable, purchased.**
  **[VERIFIED-IN-TREE]** `confrontation_lawvere_missing_image` is in
  the MinusOne owner and compiled zero-axiom. Exact Terms purchased:
  `SelfPairing` (diagonal token with adm/dem identifications) plus
  `Coherent` plus the fixed-point-free twist `Polarity.flip`. Without
  self-pairing, the bipartite escape
  (`bipartite_full_cover_without_diagonal_reuse`, also compiled
  zero-axiom) holds instead — the diagonal is a real cost, not free.
- **Löb: not derivable here.** **[EXTERNAL-REVIEW]** No syntax,
  quotation, substitution, provability predicate, or modal operator in
  the estate. Terms owed: a formula/term algebra, `Prov`, a diagonal
  map with the fixed-point property, derivability conditions D1–D3.
  Port self-pairing is a geometric analogue, not provability.
- **Dedekind cuts: not derivable here.** **[EXTERNAL-REVIEW]** No
  `ℚ`, dense linear order, lower-set construction, or completeness.
  Terms owed: ordered-field `Q`, `Cut Q`, cut order, supremum for
  nonempty bounded families.
- **Brouwerian choice sequences: not derivable here.**
  **[EXTERNAL-REVIEW]** Finite words/automata only. Terms owed:
  infinite sequences, spread/bar structure with bar induction, a
  continuity principle — additional principles, not consequences.
- **Girard's ludics: prefigured only.** **[EXTERNAL-REVIEW]**
  `Confrontation` supplies two ports, exhibited hit/miss, and gluing
  closure. Terms owed: `Design` (trees of acts), `Locus` (addresses),
  `Cut` as interaction, `Orthogonal` (no infinite interaction /
  daimon), separation.

### What this part does not establish

That the pre-Lean calculus exists, that corpus absorption succeeds, or
that Projection Obstruction plus Witnessed Difference generate the
cosmos — those are **[PROGRAM]**/**[OPEN]**, to be earned in the IR,
not asserted here. That any Lean-internal owner is a bottom — refuted
above on compiled evidence. Any claim-status promotion, DAG change, or
authority: none. The narrowest defensible claim: inside Lean there is
an antichain of priced, owned, compiled models and no floor beneath
the host, which is exactly the gap Aleph IR is built to occupy.

## AlephIR silo consolidation — architecture and custody status (2026-12-25)

This closing section states the current canonical homes of the three
layers this paper covers, and the exact verification state at the
consolidation. It supersedes any earlier path named in dated entries
above; those entries are the historical record and are not rewritten
(the mechanical path update of this date is logged in
`paper_change_log.md`). Full census, rename ledger, and receipts:
`omega_engine/alephir/cleanup_ledger_2026_12_25.md`.
AuthorityEffect: None.

**Canonical homes.**

- **One / Aleph (Lean).** `fm/lean/Aleph` with aggregate `fm/lean/Aleph.lean`
  — unchanged by this pass, as Parts I–II record.
- **AlephIR (Lean).** `fm/lean/AlephIR/` only: 18 files, 1,693 lines,
  registered in `fm/lean/lakefile.toml` as library `AlephIR` (roots
  `DemandCheck`, `ExportIR`, `FiniteLiftObstruction`, `MarkedPartition`,
  `ReconstructIR`) and executable `aleph-demand-check`. No `.lean` file
  remains under `omega_engine/alephir/`.
- **AlephIR (Rust engine).** The crate `aleph-ir` (library `aleph_ir`,
  binary `aleph-ir`) now lives at **`src/alephir`**, renamed from its
  former two-level home under `src/aleph/`; the old path is gone and
  no shim forwards from it.
  Domain (`expr`, `outcome`), store (`store`), inventory (`inventory`)
  and the CLI adapter (`src/bin/aleph_ir.rs`) are the crate's own
  separation; errors travel as typed outcomes, and Python reaches the
  engine only through `aleph_ir/engine_client.py`, which locates the
  binary under `src/alephir/target/`.
- **Application / oracle layer.** `omega_engine/alephir/` remains
  the application home: `README.md` and `claim_ledger.md` are its
  canonical documents, the Python package `aleph_ir/` is the
  oracle/controller layer, and `tests/` is its suite.

**Bounded claims of this consolidation.**

1. *Rename completeness.* Holds on: every file found by the repo-wide
   census at base `44462649` (GitHub code search plus full local grep;
   16 files) and the functional importers among them. After the rename,
   the former path occurs only inside bannered historical material and
   in the cleanup ledger that records the rename itself. This
   establishes path custody only; it establishes no mathematical claim.
2. *Rust engine state.* Holds on: `cargo test --offline` (debug and
   release) on the renamed tree, cargo/rustc 1.85.0 — 39 lib tests pass
   in each profile. It does not establish parity for any Python module
   beyond claim 4.
3. *Lean state.* Holds on: `lake build AlephIR aleph-demand-check`
   under Lean 4.35.0, `fm/lean` lake-manifest packages `[]` (zero
   Mathlib, directly and transitively for this package). The build's
   `#print axioms` output audits 16 declarations: all depend only on
   `propext` and/or `Quot.sound`, or on no axioms; no `sorryAx`, no
   custom axioms, no `sorry`/`admit` in the sources. It does not
   establish an axiom audit for declarations carrying no `#print
   axioms` statement, nor any claim of Parts I–XI beyond their own
   stated terms.
4. *Python/Rust parity.* Holds on: the inventory surface only —
   `src/alephir/tests/inventory_parity.py` passes 20/20 differential
   checks (digests byte-identical, mutation controls move the digest),
   and `tests.test_rust_engine_parity` plus
   `tests.test_component_boundary` pass (7 tests). Parity for the
   remaining Python modules (`detect`, `compression`, `converge`,
   `generalize`, `transport_ir`, `verify`, `production`,
   `corpus_pipeline`) was not re-run in this pass, so the Python
   package is retained whole and no module is deleted on this pass's
   evidence.

**What this section does not establish.** That `omega_engine/alephir/`
has been tightened to a few files — it has not: 183 files are inventoried
in the cleanup ledger with per-directory dispositions, and the absorption
of `distinctions/` and `docs/` into this paper and its claim ledger
remains owed, by name, in that ledger. That the Rust crate was
restructured internally — it was renamed and re-verified, not refactored.
Any promotion of a claim in `paper_claim_ledger.md`: none was made; only
evidence-column paths in `ALEPH-C01`, `AIR-C01`, `AIR-C03` were updated
to the crate's new home.

---

## Research nuggets RN-001–RN-010: integration and disposition (2026-12-25)

**AuthorityEffect: None.** Source: `experiments/research_nuggets.md`
rows RN-001–RN-010, each labelled there with a status ("Established",
"Proved", "Formalized", "Verified finite witness", "Established
mathematics", "Established distinction", "Established principle",
"Established factorization"). Every label was treated as unearned until
an owner was located in the estate or the statement was proved here.
All ten rows are removed from `research_nuggets.md` by this integration;
rows RN-011–RN-030 and the witness sections below them are untouched.
The full disposition ledger is in `paper_change_log.md` (entry
2026-12-25, research nuggets) and in Part XI of
`paper_claim_ledger.md`. New Lean lives in exactly one place:
`fm/lean/AlephIR/KernelCongruence.lean` (namespace
`AlephIR.KernelCongruence`, 37 declarations: 23 theorems and 14
definitions/structures; registered as a root of the `AlephIR` library in
`fm/lean/lakefile.toml`). Verification, on the exact final tree of the
integrating branch: standalone
`lean -DwarningAsError=true` exit 0 under Lean 4.35.0
(`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), `lake build AlephIR`
success (8 jobs), and a `#print axioms` audit covering all 37
declarations exactly once — every footprint is empty or a subset of
`{propext, Quot.sound}`; no `sorryAx`, no `Classical.choice`, no
`sorry`/`admit`/`axiom` in the file, no Mathlib import (the file has no
imports at all).

### RN-001 — projection obstruction: OWNED, no new claim

$O_{\pi,d}(a,b) \iff \pi(a)=\pi(b) \land d(a)\ne d(b)$ is, verbatim, the
estate's canonical definition: `Aleph.Obstruction.O` in
`fm/lean/Aleph/0.0.0.0.3.Obstruction.lean`
(`O pi need a b := pi a = pi b ∧ need a ≠ need b`, with `pi` a report and
`need` a single demand function — the nugget's $d$ is that one demand,
not a demand family), recorded as claim `ALEPH-C03` in
`paper_claim_ledger.md`, with `O_blocks_factors` beside it. The nugget's
gloss ("a distinction required by a demand but erased by a report") is
the same reading. No duplicate paper entry or Lean declaration was
added. Status "Established" is earned by the owner, not by the nugget.

### RN-002 — wiring identity vs observational indistinguishability: DISTINCTION

Two different relations, kept apart:

* *wiring identity* is identity of the presented wiring — the syntactic
  object, its graph of connections as presented;
* *observational indistinguishability* is a kernel relation: agreement
  under a stated demand family and context class (RN-004's $\Theta_D$;
  for a single observation and word contexts, the future-profile
  relation of claims AIR-C02 / DA-01).

Neither replaces the other. Identity of wiring implies observational
agreement under every demand, but observational agreement does not
imply identity: in the RN-008 witness below, the pairs
$(true,true)$ and $(false,false)$ are observationally indistinguishable
under the agreement demand and are different pairs
(`AlephIR.KernelCongruence.agree_not_injective`). Conversely a relation
defined by observations carries no information about which wiring
presented the carrier. **holds_on:** any presented system where both a
wiring presentation and a demand family are supplied. **Boundary
check:** the RN-008 pair above — one direction fails, concretely.
**Does not establish:** any theorem about a particular wiring calculus;
no wiring formalism is defined or fixed here, and none is claimed to be
owned. Integrated as a bounded distinction, with no theorem language.

### RN-003 — inscription underdetermination: OWNED in corrected form; the label "Formalized" is downgraded

The estate's owned position is narrower than the nugget's sentence.
`bytes_underdetermine_occurrence` (compiled, no axioms; discussed in
Part I §1.5 above) shows the received bytes spell the inscription and
`receive markBytes = some .mark`, while no classifier of that spelling
decides `Ends`, no irreflexive relation on `Unit` holds of a pair, and
no `PtdRel` with carrier `Unit` satisfies `beginningBill`; and
obligation `OWE-05` (`inscription_underdetermines_floor`) records
"inscription alone determines an occurrence structure" as **not
established**, with a licensed, distinction-preserving interpretation
still open. So: what is formalized is a specific underdetermination
receipt for the `<>` inscription and the refusal to promote spelling to
semantics. The nugget's unrestricted sentence — an inscription does not
independently determine its interpretation, carrier, or relational
structure — is a modelling distinction consistent with that receipt,
not a theorem about all inscriptions, and it is integrated only at
that strength, pointing at the owners above. No new entry duplicates
them.

### RN-004 — $\Theta_D$: CORRECTED AND INTEGRATED (three atoms)

As stated, the nugget stacks three claims on one definition and leaves
the context class unspecified. Unstacked:

**RN-004a (definition and elementary theory — proved).** Fix a carrier
$\alpha$, an indexed demand family $d : \forall i, \alpha \to \beta_i$,
and a *fixed* context class $\mathcal{C}$ (a predicate on
$\alpha \to \alpha$). Define
$\Theta_D \;=\; \bigcap_{i,\,C \in \mathcal{C}} \ker(d_i \circ C)$,
i.e. $a \sim b$ iff every demand after every admitted context agrees on
$a$ and $b$ (`AlephIR.KernelCongruence.ThetaFam`). Then $\Theta_D$ is an
equivalence relation (`thetaFam_equivalence`, no axioms), it refines
under demand enlargement (`thetaFam_antitone`) and under context
enlargement (`thetaFam_context_antitone`), and with the identity
context admitted it preserves each demand (`thetaFam_preserves`).

**RN-004b (largest demand-preserving congruence — proved, under stated
terms).** Call a context a *word context* of an operation set $G$ if it
is built from the identity by pre-composition with operations of $G$
(`CtxOf`). If every context of $\mathcal{C}$ composed with an admitted
operation is again in $\mathcal{C}$, then $\Theta_D$ is a $G$-congruence
(`thetaFam_congr`). And if every context of $\mathcal{C}$ is a word
context of $G$, then every $G$-congruence $R$ preserving all demands
refines $\Theta_D$ (`thetaFam_largest`, by induction on the word).
Hence, for $\mathcal{C}$ = the word contexts of $G$, $\Theta_D$ *is*
the largest $G$-congruence preserving $D$, and the quotient
$\alpha/\Theta_D$ is the coarsest compositional representation that
preserves $D$ — "coarsest" in the exact sense that every other adequate
compositional representation (a $G$-congruence quotient preserving $D$)
refines it. This is the kernel-intersection presentation, for a demand
family, of the coarsest-stable-quotient substance already owned for a
single observation by claim AIR-C02 (paper proof; formalized by
reference in `fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean` and
ANA-051 `PFP016FutureFaithfulness.lean`) and by DA-01
(`AlephCore.Future.mergeable_greatest`, `futureReport_greatest_five`);
`AlephIR.MarkedPartition.universal_coarsest` is the marked-partition
instance. Those owners are cross-referenced, not copied.

**RN-004c (the literal reading — refuted).** If $\mathcal{C}$ is
literally *all* functions $\alpha \to \alpha$ and some demand separates
two points $x \ne y$ (say $d_i(x) \ne d_i(y)$), then $\Theta_D$ is
equality: for $a \ne b$ the context sending $a \mapsto x$, $b \mapsto y$
separates $a$ from $b$ (`thetaFam_univ_collapse`, no axioms, using
`DecidableEq α` to build that context). Under that reading the
"coarsest adequate compositional representation" is the carrier itself
and the claim has no content. So the nugget's "Established mathematics"
is earned only with the context class fixed to compositional (word)
contexts, as in RN-004b; the unspecified-contexts version is ill-posed,
and the all-functions version is trivial. **Does not establish:**
anything about infinite carriers beyond the stated induction, about
partial operations (contexts here are total functions), or about the
cost of computing $\Theta_D$ (see RN-007).

### RN-005 — union law: INTEGRATED AS PROVED (elementary)

For fixed contexts and two demand families over a common codomain,
$\Theta_{D_1 \cup D_2} = \Theta_{D_1} \cap \Theta_{D_2}$
(`thetaFam_union`, no axioms): intersection over a disjoint union of
index sets is the intersection of the two intersections. This is a
pure set-theoretic identity — correct, and elementary, not deep; the
nugget's "Proved" is earned at exactly that weight. The corollary
"additional demands can only refine the semantic quotient" is
`thetaFam_antitone`. **Scope:** the Lean statement is for families over
a common codomain; for families with different codomains, $\Theta$ is
formed per demand and intersected as relations, and the same identity
applied to those relations is the prose form of the law. **Does not
establish:** any corresponding law when the context class changes with
the demands — the fixed-contexts hypothesis is load-bearing (enlarging
contexts shrinks $\Theta$ independently, by
`thetaFam_context_antitone`).

### RN-006 — kernel equivalence does not preserve structure: INTEGRATED AS PROVED (finite witness)

Witness on the finite carrier $\mathrm{Bool} \times \mathrm{Bool}$ into
$\mathrm{Fin}\,4$ (`AlephIR.KernelCongruence.repF`, `repG`): `repF`
records the first coordinate as $0/1$, `repG` as $0/2$. Then

* same kernel: $\forall a\,b,\ \mathrm{repF}\,a = \mathrm{repF}\,b \iff
  \mathrm{repG}\,a = \mathrm{repG}\,b$ (`repF_repG_same_kernel`) — equal
  factorization behaviour;
* different images: $1$ is a value of `repF` and not of `repG`
  (`repF_attains_one`, `repG_never_one`, `repF_repG_range_ne`);
* different additive behaviour, for componentwise xor on
  $\mathrm{Bool}\times\mathrm{Bool}$ and addition on $\mathrm{Fin}\,4$:
  `repG` is additive (`repG_additive`), `repF` is not — at
  $a = b = (true,false)$, `repF` of the sum is $0$ while
  $\mathrm{repF}\,a + \mathrm{repF}\,b = 2$ (`repF_not_additive`).

So kernel equivalence of two reports implies neither equality of their
images nor preservation of a stated additive structure. **holds_on:**
the named finite carrier, codomain, and additions. **Does not
establish:** a general classification of which properties kernel
equivalence preserves; factorization *through the quotient by the
kernel* is of course preserved — that is what a kernel is — and is not
contradicted here.

### RN-007 — semantic vs computational minimality: DISTINCTION

A canonical semantic normal form (for instance the quotient by
$\Theta_D$, or the coarsest stable quotient of AIR-C02) is canonical
and semantically minimal *as a representation*: no coarser adequate
representation exists. Nothing in that statement bounds the cost of
computing the form, deciding the relation, or storing it; AIR-C02's
finite splitting bound counts strict block increases, not time or
space. Semantic minimality and computational minimality are therefore
separate obligations, and a claim of one is not evidence for the other.
**holds_on:** representations whose semantic minimality is stated as a
universal property over adequate representations. **Does not
establish:** that any particular normal form in the estate is
computationally expensive, or cheap; no complexity claim is made or
owned here.

### RN-008 — joint vs independently composable representation: INTEGRATED AS PROVED (verified finite witness)

The claimed verified finite witness was not located in the estate
(RN-028 of the same source file is a different, larger witness, for the
quaternion comparison, and is not this nugget's evidence), so the
witness is built here, on the carrier $\mathrm{Bool} \times
\mathrm{Bool}$ with the joint demand "the two components agree",
$C(a,b) = (a == b)$ (`AlephIR.KernelCongruence.agree`):

* Joint: the representation $C$ itself is adequate for the joint demand
  (decoder = identity), attains both values
  (`agree_attains`), and is not injective — $(true,true)$ and
  $(false,false)$ share a code (`agree_not_injective`). The minimal
  joint code on this carrier therefore has exactly 2 classes.
* Composable: if a per-component code $e$ and a decoder recover $C$
  from the two codes alone, for every partner, then $e$ is injective
  (`composable_injective`): were $e\,a = e\,b$ with $a \ne b$, the
  pairs $(a,a)$ and $(b,a)$ would share a code pair but have different
  demands. Hence the code-pair map is injective on all four joint
  inputs (`composable_pair_injective`), and no code into `Unit` works
  (`composable_no_unit`). The minimal independently composable code
  therefore distinguishes 4 joint inputs.

$2 \ne 4$: minimal joint representation need not equal minimal
independently composable representation, on this named finite carrier,
with both quantities computed. **Does not establish:** the
corresponding separation on other carriers or demand families, or any
asymptotic gap; the quaternion-scale version is RN-028's, with its own
evidence, and is not restated here.

### RN-009 — compression of a completed computation vs evolving components: DISTINCTION (principle)

An optimal compression of a completed computation is optimal relative
to the demands on the completed object. Independently evolving
components face future demands on the components separately — the
situation of RN-008, where the jointly optimal code is exactly the one
that fails independent composability. So joint optimality of a finished
whole does not establish adequacy for its independently evolving
parts. Integrated as a bounded principle whose finite mechanism is the
RN-008 witness. **Does not establish:** any claim about Woland's
runtime, any particular compression algorithm, or a separation for
completed computations whose components have no independent future
demands — with no such demands, the principle is vacuous, not false.

### RN-010 — reconstructive lift: REFUTED AS STATED; corrected conditional integrated

The nugget asserts an iff: a reconstructive lift exists iff identical
retained receipts and evidence determine isomorphic required
refinements. Both the terms and the implication fail as stated.

* "Isomorphic" is given no category or structure in the nugget. The
  formalization here reads it in the weakest reasonable way: related by
  an explicit bijection (`AlephIR.KernelCongruence.Bij`, two functions
  inverse to each other — no library structure is imported). The
  refutation below holds a fortiori for any stronger notion of
  isomorphism that implies a bijection of carriers.
* The forward direction is false. Countermodel
  (`no_complete_lift_in_countermodel`, no axioms): required refinements
  indexed by $\mathrm{Bool}$, with carriers $\mathrm{Bool}$ (index
  $false$) and $\mathrm{Unit}$ (index $true$), and one constant receipt
  (`counterReceipt`). The receipts are identical — there is only one
  receipt value — yet the two refinements admit no bijection
  (`unit_not_bij_bool`: a bijection $\mathrm{Unit} \simeq \mathrm{Bool}$
  would force $true = false$ through the right-inverse law). A lift in
  the mere sense — a chosen type per receipt — exists trivially in
  this scenario (choose either carrier for the single receipt); what
  does not exist is a *complete* lift, one whose value at each receipt
  is in bijection with every refinement carrying that receipt. Mere
  existence of a lift therefore does not imply receipt-determination.
* The reverse direction, read constructively, also has a gap: from
  "receipts determine refinements up to bijection", producing a lift
  requires choosing one representative per receipt — a choice
  principle, not a construction — which the nugget does not price.

**RN-010-C (corrected conditional — proved).** If two required
refinements are both in bijection with one common target — in
particular with the value of a receipt-complete lift at their common
receipt — then they are in bijection with each other
(`bij_of_common_target`, transitivity of bijection). This is the only
form of the nugget that is proved, and it is elementary by design: its
content is that receipt-completeness is an extra hypothesis that must
be stated and discharged, which the countermodel shows can fail — not
a consequence of a lift merely existing. **Does not establish:** any
reconstruction theorem for Aleph IR's actual receipt formats; whether
the estate's concrete lifts are receipt-complete is an open,
per-format question, and no such claim is made here.

### What this integration does not establish

That any nugget's original status label was earned as written — RN-003,
RN-004 and RN-010 were each integrated only in corrected or downgraded
form, for the reasons recorded atom by atom above. That the new Lean
file is imported by any consumer: it is a root of the `AlephIR`
library and is built by `lake build AlephIR`, and no downstream module
imports it yet. That PR #1638's ANA-000 paper/ledger edits (the
AlephIR-rename section) are merged: this section is separate from that
one, and the two touch disjoint text.

## Aleph IR consolidation from `omega_engine/alephir/` (2026-12-25)

AuthorityEffect: None. This section consolidates the main claims of the
Aleph IR application tree (`omega_engine/alephir/`, 166 files at
main `72cce7d4`) into this paper. The full per-file census and verdict
table is `docs/aleph_ir_consolidation_2026_12_25.md`. Claim statuses in
the source tree's own `claim_ledger.md` were treated as unearned until
rebuilt or re-run here; nothing was promoted on the strength of the
source documents alone.

### Claim AIR-X01 — the quotient must keep every distinction some word can see

*Statement.* Let `X` be a finite carrier, `A` a finite alphabet,
`delta : X x A -> X` deterministic and total, `r : X -> {0,1}` a
readout, and `P` a subset of `X` (the probe, whose membership values are
known). Call a partition of `X` *marked* when `r` and `P` are constant
on each block, and *stable* when every letter sends each block into a
single block. Then the coarsest marked stable partition exists, is
unique, and equals the partition of `X` by the relation "no word over
`A` distinguishes the two states" (their readout or probe values differ
after some word; the empty word counts). Its quotient is sound: the
quotient transition is well defined and readout and probe are preserved
under every word.

*Terms (holds_on).* Finite carriers, finite alphabets, deterministic
total transitions, equality-only readout and probe. The cost of
soundness is measured in distinctions, not bits: one block per class of
states no word distinguishes; a cheaper quotient has not compressed
the system, it has changed it.

*Boundary check.* Two states, one letter, identical readout,
self-looping transitions, differing only in probe membership. With `P`
known they must stay separate. Replace `P` by a fresh literal whose
values are unbound, or drop the probe, and the merge passes every
remaining check while the probe distinction is silently lost. Two
states is smallest possible: with one state there is no pair to merge.

*Evidence.* Lean: `fm/lean/AlephIR/MarkedPartition.lean` (core-only,
no imports, no Mathlib) proves the characterization for its marked-
report encoding — `marked_eq_iff_all_futures`,
`marked_eq_iff_singleton`, `universal_coarsest`,
`injective_of_at_most_one_unprobed`, `fresh_unprobed_failure`,
`k_alone_not_determine` — recompiled standalone under Lean 4.35.0 in
this pass; the file's `#print axioms` output for the seven audited
theorems depends only on `propext` and/or `Quot.sound`, and the sources
the sources contain no `sorry`/`admit`/`axiom`. Rust/Python: `src/alephir/tests/distinctions_parity.rs` (consolidated from historical `code/aleph_ir_distinctions_check.py`, retired 2026-12-27) verifies the characterization
and quotient soundness exhaustively over 113,540 systems
(`|X| <= 3` with `|A| = 2`; `|X| = 2` with `|A|` in {1, 3}; `|X| = 4`
with `|A| = 1`), all assertions passed, exact integer/set arithmetic
only. Source-suite replay in this pass (pre-move paths): CP2 checker
script 7,425 assertions, ALL_TESTS_PASSED, 654 systems compared; CP3
marked-partition tests 20 OK; CP4 adapter tests 4 OK.

*What this does not establish.* The Lean file proves the
characterization for its own encoding of the marked report; that the
Python and Lean encodings have the same fibres is checked finitely,
not proved. Nothing is claimed for infinite carriers, nondeterminism,
partial transitions (unless refusal is itself encoded as a transition
outcome with its own readout), or distinctions no word and no readout
can express. The fixed-named-probe minimum is minimal in the stated
word family, not a general storage lower bound.

### Claim AIR-X02 — refinement pass bound

*Statement.* Partition refinement toward the coarsest marked stable
partition makes at most `|X| - b0` strict passes, where `b0` is the
number of blocks of the initial marked partition, and returns a
distinguishing word per split (source CLAIM_LEDGER IR-08).

*Terms.* Same finite deterministic setting as AIR-X01.

*Evidence.* The bound was asserted inside every one of the 113,540
systems of the AIR-X01 exhaustive run; no violation. The general
computable bound for the unmarked setting is owned by
`fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean`
(`finite_refinement_bound`; see ledger row AIR-C02) — cross-referenced,
not copied.

*What this does not establish.* An independent Lean proof of the bound
for the marked/probe setting; that is owed, not claimed.

### Disposition of the source claim ledger (IR-01..IR-19)

The remaining claims of the source `claim_ledger.md` (moved to
`docs/aleph_ir_source/claim_ledger.md`) are executable claims about the
Python package itself — pilot reproduction (IR-01), detector leads
(IR-03..IR-06), inventory/index identity (IR-10, IR-11, IR-18, IR-19),
export and evaluation (IR-12, IR-13), ball normal form (IR-17). They
stand or fall with that package's test suite, which is retained whole
in the residual queue below; they are recorded here as
`SOURCE_REPORTED`, not promoted. Partial re-verification in this pass:
`tests.test_verify_obstruction_refine` 36 tests OK and
`tests.test_aleph_ir_005` 45 tests OK, plus the 34-test core batch
(LLR combined/integration, finite lift obstruction, lift/forget, ONE,
distinction contract, component boundary) OK — all run 2026-12-25
against the pre-move tree. IR-16 (Astra's 4.33.0 pilot numbers) remains
`supplied`, not recomputed. No source claim was found refuted in this
pass; none beyond AIR-X01/AIR-X02 was rebuilt.

### What moved, what remains (updated 2026-12-27)

In the 2026-12-25 consolidation: the 73 non-Python files of `omega_engine/alephir/` moved to `docs/aleph_ir_source/` under this atlas entry (`omega_engine/alephir/` remains the active Python discovery/application owner). In the 2026-12-27 Milestone 1–4 consolidation:

- **Production Rust `src/alephir/`:** Resolved `F1`–`F4` (`domain/`, `application/`, `infrastructure/`, `sqlite_ffi.rs`, `tree_scanner.rs`, zero-panic `Result` propagation), ported `generalize`, `detect`, and `compress` CLI subcommands (`r2_generalize_detect_compress`), and ported the exhaustive 113,540-system marked-partition check (`src/alephir/tests/distinctions_parity.rs`, replacing historical `code/aleph_ir_distinctions_check.py`), passing `58/58` tests under `cargo test --offline`.
- **Canonical Lean `fm/lean/AlephIR/` + `fm/lean/Aleph/Core/`:** `MarkedPartition` is canonically owned by `fm/lean/Aleph/0.8.1.0.9.MarkedPartition.lean`, `AlephCore` + `AlephIR` + `aleph-lean-check` build cleanly via `lake --dir fm/lean build AlephCore aleph-lean-check AlephIR` (`122` jobs, exit `0`), and `atlas/ANA-000-ALEPH/{lean4,code}/` were retired from disk.

---

## Genesis TM absorption (2026-12-27)

The Rust crate `tfqm_genesis_tm` (formerly `code/rust/genesis_tm`, deleted
in this pass on Jeremy's explicit instruction) is absorbed here as
`code/rust/genesis_tm/` under this atlas entry. Full file- and
declaration-level accounting is in
`docs/genesis_tm_absorption_ledger.md`. AuthorityEffect: None. The four
claims below are bounded to finite, explicit inputs and to the crate's
own executed tests; the corresponding claim-ledger rows are `GTM-01` to
`GTM-04` in Part XIV of `paper_claim_ledger.md`.

### GTM-01. Exact semi-Thue engine

`Srs` rewrites a factor of an explicit word: a rule `lhs -> rhs` applies
at each occurrence of `lhs` (an empty `lhs` inserts at every position),
and `successors` enumerates the one-step rewrites. A letter map
(`map_marks`) commutes with steps. Checked by the tests
`srs_rewrites_a_factor_in_context`,
`empty_lhs_inserts_at_every_position`, and
`letter_map_commutes_with_steps`. This establishes nothing about
confluence or termination of arbitrary systems.

### GTM-02. Bounded reachability decider

`decide_reach` answers `Reachable`, `Unreachable`, or `BoundExceeded`
for reachability inside a declared word-length bound, refusing a start
word already outside the bound; `config_space_size` counts the bounded
configuration space and agrees with enumeration on the checked cases.
Checked by `bounded_decider_is_exact_on_a_closed_system`,
`bounded_decider_reports_bound_exceeded`, `start_outside_bound_is_refused`,
`config_space_size_matches_enumeration`, and
`right_runner_is_refused_by_every_bounded_decider`. `BoundExceeded` is
not `Unreachable`: nothing here decides unbounded semi-Thue
reachability, which is undecidable in general.

### GTM-03. TM0 encoding and step simulation

Machines in `Turing.TM0` form (one move or one write per transition) are
encoded as semi-Thue systems (`Marks`, `encode`, `rules_of`), decoded
back (`decode`), and the one-step simulation is checked per
configuration by `check_step_simulation` / `run_both`. Checked on every
small configuration in the test fixtures and on the `incrementer` and
`busy_beaver_2` example machines
(`step_simulation_holds_on_every_small_configuration`,
`rule_count_is_per_transition_shape`,
`incrementer_matches_machine_for_all_small_inputs`,
`busy_beaver_2_matches_machine`,
`halted_word_is_irreducible_and_unique_decoding`,
`encode_decode_roundtrip_with_padding`). The simulation claim is the
per-instance check the code performs, on the configurations actually
enumerated; no physical Church–Turing thesis is claimed, and the blank
supply is the explicit growth of the word at its ends.

### GTM-04. Genesis regime/event mirror, one-hole contexts, binary coding

`Regime` / `Event` with `step_e` and `replay_e` mirror the Genesis
event layer: the first separation history replays, and the crate's
uncapped-terms test checks the recorded behaviour
(`first_separation_replays_and_admission_is_uncapped`,
`separated_alphabets_and_collapse`). One-hole contexts are counted by
the stated formula and split words as `plug1` requires
(`context_count_formula_and_one_hole_splits`). The binary coding
(`encode_binary` / `decode_binary`) round-trips and is injective on the
checked inputs (`binary_coding_roundtrips_and_is_injective`). The
header of the source file states that this layer mirrors the Lean
module `fm/lean/Studies/GenesisCompTM.lean`; that relationship is
recorded as **unchecked** in this pass (no Lean elaboration was run)
and no equivalence with the Lean module is claimed.

---
## ANA-004-WDP final consolidation (2026-12-27)

`AuthorityEffect: None.` This section records custody only; it changes
no claim status in this paper or in any ledger.

Part X above (PR #1584) absorbed the WDP mathematical programme into
the canonical `fm/lean` owners and preserved its manuscript and claim
IDs (`GEN-WDP-01`…`GEN-WDP-75`, `WD2-L1`, `WD2-T1`…`WD2-T6`) in place.
The retained downstream tree of `atlas/ANA-004-WDP/` (the v2.4.5
monograph, the unique written proofs in its `docs/` tree, the
dated Mathlib-backed `lean4/` companion edition, and the reference
`scripts/`) has now been consolidated into this atlas entry:

1. The standalone WD2 package moved byte-identical from
   `experiments/wd2_standalone/` into the Quadrant 3 home ANA-004's
   own structure specifies
   (`docs/03_deletion_and_archive/source_archive/wd2_standalone/`),
   with one new evidence-edition README (Phase 1, PR #1749, merged).
   Its Lean edition is a declaration-level subset of the canonical owner
   `fm/lean/Aleph/1.1.0.0.198.FiniteDistinction.lean` (census in the
   accounting record below); ownership does not move.
2. Jeremy's `consol-atlas-10` commit (`8faf768637`, 2026-12-27)
   flattened the ANA-004 tree on `main` (quadrant folders collapsed
   into `docs/`, `lean4/WitnessedDifference/` into `lean4/`, two
   README/index files deleted deliberately). That restructuring is
   preserved as-is; the old quadrant structure is not resurrected.
3. The whole resulting ANA-004 tree (128 files) then moved
   byte-identical, its flattened internal structure preserved, to
   `archive_historical/ANA-004-WDP/` in this folder.
   `atlas/ANA-004-WDP/` no longer exists, and no forwarding stub is
   left in its place.

Full per-file accounting (blob-verified, 0 mismatches), the checks run,
and the fences — the dated Mathlib edition was not built in this pass,
the reference scripts' non-running base state is recorded rather than
repaired, and relative links written for the old folder depth are
recorded with their mechanical prefix mapping — are in
`docs/ana004_wdp_consolidation_2026_12_27.md` and
`migration_ledger.md` §5. Part X's path references to
`atlas/ANA-004-WDP/…` stand as the record of their revision; for
current custody location this section supersedes them.

---

## Two Rules consolidation — 2027-01-01 (TRC)

Source evidence: the 20-round Symbol Game experiment, frozen at
`22e3409a931efa6075da462b3f92f74f60acf1c1`
(`experiments/sg0/the_two_rules/expedition_i/`, PR #1970):
20 settled rounds, 12 parsed responses, 9 executed finite checks,
3 refused checks, 8 rounds without an executed check.
`AuthorityEffect: None` throughout. The experiment did **not**
establish exhaustiveness of the two rules, a third primitive rule,
or the emergence of GR or QM. Exhaustiveness of R1/R2 remains
**OPEN**.

Canonical owner of the shared mathematics consolidated here:
`fm/lean/Aleph/TwoRulesConsolidation.lean`
(`Aleph.TwoRulesConsolidation`, Lean core only), together with the
pre-existing owners it references and does not restate:
`Aleph.Obstruction` (descent to the realized-report quotient),
`Aleph.Refinement` (`Joint`, `joint_kernel_iff_inter`,
`factors_trans`), `AlephCore.RepairMinimality`
(`demand_change_ne_obstruction_removal`),
`AlephCore.ExecutableObstructionSearch`, and
`FutureFaithfulCompression` (future faithfulness for partial
tables).

### Consolidated results (this paper is the owner)

Notation: `X` a declared comparison domain, `p : X -> R` a report,
`d : X -> Q` a demand, `O(p,d) = {(x,y) | p(x) = p(y), d(x) != d(y)}`.

1. **Descent (ALREADY ESTABLISHED, restated with its exact scope).**
   A demand descends to the *realized report image* iff
   `ker(p) subset ker(d)` iff no obstruction pair exists:
   `Aleph.Obstruction.realized_fiber_decode_iff`,
   `recoverable_iff_fiberConstant`, `O_blocks_factors`.
   Extending a decoder to all of `R` is **not** automatic; it needs
   the priced section/lookup hypotheses recorded in
   `FiberObstruction` (cf. `empty_source_no_factors`). The pair-level
   iff is mechanized as
   `TwoRulesConsolidation.descends_iff_not_obstructed`.
2. **Faithful repair (ALREADY ESTABLISHED).** `p* = (p, d)` is the
   abstract coarsest common refinement, `ker(p*) = ker(p) cap ker(d)`
   (`Aleph.Refinement.Joint`, `joint_kernel_iff_inter`), with
   adequacy, universal property and leastness already proved there.
   Existence of `(p, d)` is distinct from operational acquisition
   of the missing distinction and from its cost: `Joint` does not
   compute an unknown `d`. Replacing `p` by `d` is a refinement
   exactly under a kernel condition: `d` refines `p` iff
   `ker(d) subset ker(p)`, i.e. iff `p` is fiber-constant along
   `d`. Replacement is therefore **not necessarily** a
   refinement. The condition can hold — in TR-017 itself it
   holds, since the repairing report there is `q = d = [0,1]`
   against `p = [0,0]` — and it can fail: on three states,
   `p = [0,1,0]`, `d = [0,0,1]` has `d(0) = d(1)` but
   `p(0) != p(1)`, so `ker(d)` is not contained in `ker(p)`
   (checked, exact integer tables). See the ORACLE-REFINEMENT crosswalk entry in
   `operads_and_antibodies.md` (this consolidation).
3. **Repair is not demand change (CORRECTION of scope +
   CHECKED FINITE EXAMPLE, TR-017).**
   The Bool instance was already owned by
   `AlephCore.RepairMinimality.demand_change_ne_obstruction_removal`
   (AB34). This consolidation adds the separation
   `weakened_descent_does_not_discharge`, mechanized on the checked
   TR-017 table (states `0,1`; `p=[0,0]`, `d=[0,1]`, `q=[0,1]`,
   `e=[0,0]`): `O(p,d) != empty`, `O(q,d) = empty` (repair),
   `O(p,e) = empty` (demand change)
   (`tr017_original_obstructed`, `tr017_original_not_descends`,
   `tr017_repair_descends`, `tr017_demand_change_descends`).
   The arbitrary-carrier statement
   `TwoRulesConsolidation.demand_change_keeps_original_obstruction`
   is retained in the Lean file only as an explicit scope fence:
   its conclusion is its own first hypothesis, so it is a
   tautology; it establishes no transport of evidence or of
   obstructions across carriers, demands, or legal-operation
   sets, and it is not a new theorem. The extension of the
   distinction to changes of carrier, legal operations,
   acceptance criteria, observation coverage and evidence
   version is a **custody convention** of this consolidation
   (ANA-013-CODA TRC-C02, a CORRECTION row, not a theorem): a
   declared change may be legitimate, but its evidence is
   recorded against the new terms and does not discharge the
   old obligation.
4. **Coverage status W / A / U (NEW, epistemic only).**
   `TwoRulesConsolidation.ObstructionStatus` separates witnessed
   obstruction (W), certified absence (A) and unresolved status
   (U). U is an epistemic reporting status, **not** a third
   primitive transformation and not a third rule. The statuses
   are computed from the canonical executable search
   (`AlephCore.ExecutableObstructionSearch.findObstructionList`),
   never from unchecked flags: `statusOfSearch` reports W when
   the search returns a pair (backed by
   `findObstructionList_some_sound`) and U when it does not, and
   it has no path to A (`statusOfSearch_ne_certifiedAbsent`).
   A is reported only by `statusOfCoveringSearch`, whose inputs
   include a proof that the searched list covers the carrier,
   and whose A output is backed by actual descent
   (`statusOfCoveringSearch_certified`, via
   `findObstructionList_none_complete`). TR-018: a covering
   search never reports U (`covering_search_never_unresolved`),
   so on complete, decidable finite tables only W and A occur.
   TR-008/TR-016: a partial check that found nothing certifies
   nothing; partial coverage does not prohibit certification by
   an independent proof. TR-016 is mechanized as
   `tr016_hidden_obstruction` (comparison
   1 obstructed and unobserved; comparison 2 observed).
5. **Future faithfulness: E and R are separate (general theory
   ALREADY ESTABLISHED in `FutureFaithfulCompression`).** A
   demand-preserving quotient need not preserve enabledness (E)
   of a partial move — owned by `FutureFaithfulCompression`
   itself (`Aleph.Discovery.Pfp.enablement_not_faithful`, on
   `Fin 3`) — nor the resulting successor class (R):
   `TwoRulesConsolidation.label_preserving_not_result_preserving`
   is a three-state countermodel in the owner's vocabulary
   (`resultTable`: label = demand = `currentReport` = `[0,0,1]`,
   total step `m = [0,2,2]`, inert cost; the label is preserved
   and the step is total, the successor class is not). Three
   states are necessary for the R separation: no two-state
   table separates it (exhaustive enumeration, exact integer
   check).
6. **Composition (CORRECTION of an over-reading of TR-007).**
   TR-007's composite used distinctions absent from the reported
   data; it does **not** refute composition of two genuinely
   demand-preserving maps. Decoders compose:
   `Aleph.Refinement.factors_trans` is the canonical owner of
   that statement, and this consolidation keeps no local copy
   of it. Adaptive-repair
   noncommutativity is not generalized to all partition
   refinements.

### Two Rules reassessment

No modification of R1 (remove an obstruction) or R2 (otherwise,
build structure) is forced by the experiment. What the rounds do
force is a guard on *licensing*: certification, refusal, suspension
and evidence requests are host/epistemic dispositions about whether
a move is licensed, not mathematical moves themselves
(repair, lift, construct, extend, refine). Universal
exhaustiveness of R1/R2 stays **OPEN / REFUSED-UNRESOLVED** as a
theorem.
