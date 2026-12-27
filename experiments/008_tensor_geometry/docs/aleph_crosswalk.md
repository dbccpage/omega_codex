# Crosswalk — this experiment vs existing ALEPH owners

Commission §4/§9/§12/§16 require: for every proposed statement in this
experiment, name the strongest existing repository result that already
addresses it, and do not reproduce existing theorems under new names.
Inspected at base `5167740bbe1049fcd33866fd06650e0ba16cfd7f`
(2026-12-26), via the git tree (this clone's sparse checkout does not
materialize all of these paths; contents were read at the pinned
revision).

## Existing owners found

| Area | Canonical owner | What it already has |
|---|---|---|
| Aleph IR (Rust) | `src/alephir/` (crate `aleph-ir`): `expr.rs`, `inventory.rs`, `outcome.rs`, `store.rs`, `bin/aleph_ir.rs` | Expression DAG hash-consing (structural sharing), inventory, outcome contracts, SQLite store. `lib.rs` states explicitly: "This crate does not score an MDL proxy and does not read Mathlib." |
| Aleph IR (Lean) | `fm/lean/AlephIR/`: `ExportIR.lean`, `ReconstructIR.lean`, `DemandCheck.lean`, `KernelCongruence.lean`, `Pilot/Bridge.lean`, `Pilot/Checked.lean`, `DeclarationTools/` | Typed-IR export of elaborated declarations; reconstruction/support auditing ("Missing support fails closed"); **finite demand-preservation checking with explicit obstruction witnesses** (`DemandCheck.DemandWitness`, `demandAgreesAt`: two carrier indices, one demand vector) at Lean 4.33 core + `Lean.Data.Json`, zero Mathlib, `AuthorityEffect: None`. |
| Foundational nucleus | `atlas/ANA-000-ONE-ALEPH/` (paper + ledger; Lean in `fm/lean/`) | A unified functional obstruction kernel (`O`, `Factors`, `Joint`, `ZeroEquivalence.Kernel`, `ThetaFam`), `Lift`/`Forget` underdetermination, capacity/erasure, demand-sensitive normalization; verified at Lean 4.35.0, zero `sorry`, zero `Classical.choice` across the 69 theorems of `One/000`–`030`. The five-path component-boundary witness is `atlas/ANA-000-ONE-ALEPH/lean4/ComponentBoundary.lean`, also cited from `src/alephir/src/lib.rs`. |
| Projection obstruction | `fm/lean/Aleph/Discovery/ProjectionObstruction/` (incl. `ClaimCoverage.md`, `AlephBridge.lean`, CAQD) + `atlas/ANA-008-PROJ-OBS` | PO-000/GS-000 claim coverage: factorization through a report, fiber constancy, local scores vs weighted totals ("The single unweighted score determines it exactly when the edge weights are uniform"), the real power-gauge counterexample for `0 < p < 1`. |
| LGGR | `fm/lean/Aleph/1.1.0.0.201.LggrVIII.lean`, `1.1.0.0.202.WorldLGGRWitness.lean`, kernel `fm/lean/Aleph/0.0.2.1.0.PrimitiveDifference.lean`; LggrI family (quotients, kernel, metric, normal forms, signed balance) per `fm/lean/Aleph/Sciences/ALEPH_OWNERS.md` | Local/global witness classes over a shared primitive-difference kernel; a *metric* development inside the LggrI family. Historical copies (`LGGRPrimitiveDifference.lean`) are fenced "do not re-add to aggregate". |
| Tensor-side prior work in this repo | `experiments/tensor_geometry/lean4/TensorGeometry.lean` (this experiment, first phase) | `RankLE`, Strassen instance, submultiplicativity `RankLE_kron`. |
| Demand-relative elimination / finite obstruction | `fm/lean/AlephIR/DemandCheck.lean`; ANA-000 kernel | Demand-preservation obstruction witnesses are already a production notion. |

## Statement-by-statement crosswalk

| Proposed statement here | Strongest existing result | Relation |
|---|---|---|
| Obstruction rule `F(A) > F(B) → ¬(A ≼ B)` for a monotone `F` (§5) | ANA-000 functional obstruction kernel `O`/`Factors` (factorization through a report obstructs when fibers disagree); `DemandCheck` demand witnesses | The finite-preorder form proved here (`FiniteObstruction.obstruction_rule`) is the order-theoretic shadow of the same rule. Not a replacement: ANA-000's kernel is about factorization through reports; ours is about an abstract preorder. No name collision; cited, not reproduced. |
| Boolean-witness completeness + circularity fence (§5) | `DemandCheck`'s witnesses are *demand-relative and independently evaluable* (finite demand vectors) — i.e. the repo already practices the restriction our fence demands | Our contribution is the precise finite statement: unrestricted completeness holds (`boolWitness_*`) and is circular (`boolWitness_circular`), so the repo's demand-relative restriction is *necessary*, not merely prudent. New as a stated theorem; consistent with existing practice. |
| No single scalar monotone is complete (V-poset, §5) | PO-000/GS-000: "The single unweighted score determines it exactly when the edge weights are uniform" — a domain-specific instance of scalar insufficiency | Ours is the minimal order-theoretic counterexample (3 elements) of which the GS-000 statement is a weighted refinement. Cross-referenced; neither reproduces the other. |
| Composition accounting: additivity iff disjoint supports (§6) | `src/alephir` DAG hash-consing charges shared structure once — the production embodiment of "sharing is charged, not free" | The Bool-pair model is the smallest exact instance. The IR's accounting is implementation-level; ours is the accounting *law* at toy scale, with the iff stated. |
| Metric conditions separated (§7): metric ↛ Euclidean, ↛ CAT(0); symmetry not free | LggrI family contains a metric development (per ALEPH_OWNERS) | Our counterexamples (C4/Gram, directed 2-point) are about *arbitrary* reconstruction-derived distances, not about the LGGR metric construction itself. They fence any future claim that an Aleph-derived distance is automatically Euclidean/CAT(0): such a claim needs the LGGR construction's extra hypotheses, named there. No LGGR theorem is reproduced or contradicted. |
| §8 candidate `S` vs `T` is "an LGGR instance" | LGGR owners above define LGGR via primitive-difference witness classes (`WorldLGGRWitness`), not via tensor slice rank | **Not an instance of the existing LGGR theorems as far as this inspection establishes.** The example exhibits the local/global *pattern* (all flattenings — the local tests — agree; a global certificate is needed) but no bridge theorem from slice rank / spectral values to the `PrimitiveDifference`/`WorldLGGRWitness` classes is proved here. Classified UNRESOLVED (bridge obligation O-3 in the paper), and the example is *not* labelled an LGGR theorem. |
| False identification (§12): agreement under a collapsing report ↛ identity | Projection obstruction (PO-000): factorization through a report, fiber constancy; `DemandCheck.demandAgreesAt` (agreement on one demand vector is a *checkable, limited* statement); AlephIR Fixtures include `same_name_different_meaning.lean` | The Slot example is the two-element shadow of fiber non-constancy: the collapsing assignment is a report whose fiber over `AA` contains two distinct presentations. Existing results are stronger and general; the finite example is a teaching-grade instance, cross-referenced, not a new theorem about the repo's machinery. |
| Compression bounds (§9): `L(X) ≤ C*(X) ≤ U(X)`, four costs separated | `src/alephir` deliberately does **not** score an MDL proxy (lib.rs) — i.e. production Aleph IR has no `C*` and wants none silently introduced | This experiment's layer is *experimental only*: a comparison framework (lower bound from an obstruction, upper bound from a construction) instantiated on the §11 family, where `U = L = 19` bits in the fixed-width description model. It does not modify `src/alephir`, introduces no competing IR, and its optimality certificate is relative to the declared model only. Any production adoption is a separate commission. |
| Residual vs discovery (§11) | ANA-007-FIN-OBS-CALC exists as an atlas line (finite observation calculus) — not inspected in depth in this pass | The paired-exchange family is stated and proved here independently; a future pass should reconcile terminology with ANA-007 before either claims the other's results. Recorded as obligation O-6. |
| Tensor-geometry duality (Strassen) as a specialization (§19) | No existing owner: the repo had no asymptotic-spectrum development before this experiment | Genuinely new to the repo, but *as an assessment*: the duality is ASSUMED from the literature where used; this experiment proves only its finite instances. |

## What must not be claimed

- No theorem in `lean4/` here restates an ANA-000, PO-000, or LGGR
  result; where the finite statement is a shadow of a stronger repo
  result, the ledger says so.
- The §8 example is not an LGGR theorem (bridge missing, O-3).
- The §9 framework is not part of `src/alephir` and scores nothing in
  production (the crate's no-MDL stance stands).
