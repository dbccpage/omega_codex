# Aleph IR: Dual-Vertical Implementation Plan (Work Package A & Work Package B)

AuthorityEffect: None. Baseline branch: `feat/aleph-ir-v0-pipeline` (`HEAD = 9b59866bd1`, PR #1557).

## Goal Description

Advance **Vertical A** (corpus acquisition, canonical expression DAG ingestion, dependency indexing, and structural discovery across `Aleph`, `One`, `Mathlib`, and `Math`) and **Vertical B** (kernel-checked mathematical reconstruction from `MinusOne` through priced terms and elimination of redundant structure) concurrently, joined by an explicit feedback loop where Vertical B's structural findings update Vertical A's IR signatures and re-scan the ingested corpora.

### Baseline Grounding (Observed in Repository)

| Asset / Location | Toolchain | Observed State | Implication for This Slice |
| --- | --- | --- | --- |
| `fm/lean/Aleph` | `v4.33.0` | `1,106` `.lean` files (`812` flat numbered from `0.0.0.0.0.PreMark.lean` / `0.0.0.0.0.Mark.lean`; `301` in 5 subfolders: `AlephExternal`, `Sciences`, `Discovery`, `Woland`, `Education`). **No `MinusOne` file yet.** | Root flat address `0.0.0.0.0` can host `0.0.0.0.0.MinusAlephCore.lean`; all new reconstruction modules stay flat with zero new subfolders. |
| `fm/lean/.lake/build/lib/lean` | `v4.33.0` | `1,000` `.olean`s (`802` under `Aleph/`: **`661` live source-matched + `141` stale pre-rename orphans** such as `Aleph/000_000_Mark`, `Aleph/ANA000/*`; plus `198` non-Aleph `.olean`s). | Previous C03 (`55,060` decls) included 141 orphan `.olean`s, inflating duplicates. Must filter live vs orphan explicitly. |
| `atlas/ANA-000-ALEPH/lean4/One` (historical path, retired 2026-12-27; canonical target: `fm/lean/Aleph/Core/`) | `v4.33.0` | `35+` precompiled `.olean`s (`0.0.MinusOne` through `7.5.GenesisSupplyErasure`), including zero-axiom `0.0.MinusAlephCore.lean` (`1,088` lines) and `4.0.ConstructiveSynthesis.lean` (`2,590` lines). **Historical snapshot note — directory retired 2026-12-27.** | Read-only export of `One` `.olean`s into Vertical A; consolidate core `MinusOne` into `fm/lean/Aleph/`. |
| `fm/lean/Math/MUB/.lake/packages/mathlib` | `v4.36.0` | **`8,731` precompiled Mathlib `.olean`s** (+ `486` Batteries/Aesop/MUB = `9,217`). Read-only `ExportIR.lean` probe succeeded on `Mathlib.Algebra.Group.Defs.olean`, but **reported theorem `mul_inv_cancel_right` as `"kind": "axiom"`** because Lean `4.36` module-system `.olean` files place private theorem bodies in sibling `.olean.private` shards (confirmed present on disk). The probe also exposed 6-deep typeclass projection chains (`Group.toDivInvMonoid → ... → instHMul`) and `Group`/`AddGroup` duplication. | Repair `ExportIR.lean` to handle `.olean.private` before ingesting a bounded Mathlib shard (zero Mathlib rebuild needed). |
| `fm/lean/Math` & `fm/lean/External` | `v4.34.1` (OpenAI math intake) | `200,833` `.lean` files in `Math/` (`README.md` confirms `openai/math` intake + Omega Codex additions) and `28,059` `.lean` files in `External/` (Physlib, LeanQuantum, QCALean, etc.). | Scale read-only source inventory from `2,135` (`Math/Algebra`) to `≥10,000` files across core subjects; keep inventory strictly distinct from elaboration/verification. |
| C03 SQLite (`55,060` decls) & `src/alephir/src/store.rs` | Rust `1.99.0` | Bounded Peak RSS `77.36 MB`. However: (1) **`head_constant = NULL` on `40,302 / 48,871` (`82.5%`)** defs/theorems because `pi` telescopes are not peeled; (2) `deps_type`/`deps_body` live only inside `record_json` (unindexed); (3) `0 / 22,168` theorems have proof bodies. | Add `decl_dep` and `decl_structural_sig` tables (purely additive, preserving `user_version = 4`) exposing `conclusion_head`, `pi_depth`, `coercion_depth`, and `coercion_stripped_key`. |

```mermaid
flowchart LR
    subgraph VA["Vertical A: Corpus & Structural Discovery"]
        A1["Fix ExportIR.lean (.olean.private + proof budget)"]
        A2["Live vs Orphan .olean Filter"]
        A3["Rust store.rs: decl_dep + decl_structural_sig"]
        A4["Corpora: C03-clean, C01-proofs, M01-Mathlib, I04-Math-10k"]
        A1 --> A2 --> A3 --> A4
    end
    subgraph VB["Vertical B: Reconstruction & Elimination"]
        B1["fm/lean/Aleph/0.0.0.0.0.MinusAlephCore.lean"]
        B2["20-Construction Kernel Reconstruction (14 B5 Subjects)"]
        B3["Priced-Term & Obstruction Ledger (7 fields each)"]
        B4["B6 Elimination Audit Ledger (No Destructive Sweep)"]
        B1 --> B2 --> B3 --> B4
    end
    A4 -- "Repeated families, coercion chains, deps" --> B2
    B3 -- "Peeled heads, coercion erasure, 4-tier basis tags" --> A3
    A4 --> C["Combined Convergence Assessment & Persistent Records"]
    B4 --> C
```

---

## Decisions Requiring Sign-Off Before Execution

### Q1. Foundational ordering (`MinusOne → PreMark → Mark`) vs existing `4.0.ConstructiveSynthesis.lean`

- **Observation:** The brief places `MinusOne` before `PreMark` and `PreMark` before `Mark`, while `ANA-000-ALEPH/lean4/AlephCore/4.0.ConstructiveSynthesis.lean` (historical path, retired 2026-12-27; canonical target: `fm/lean/Aleph/Core/4.0.ConstructiveSynthesis.lean`) places `SubMinusOne` (`PreMark.Read`, `EmptyCarrier`, `Mark`) *below* `MinusOne` (now consolidated into `fm/lean/Aleph/`).
- **Recommended default:** Add flat `fm/lean/Aleph/0.0.0.0.0.MinusAlephCore.lean` (`Init` only, zero axioms, no imports from `PreMark`/`Mark`). In the reconstruction module, establish the exact constructive bridge from `MinusOne` upward to `PreMark`/`Mark`/`Relation`/`Obstruction`, explicitly recording whether `PreMark.Read` reduces to `MinusOne` or requires an independent polymorphic host-reading term. Leave existing `0.0.0.0.0.PreMark.lean` and `0.0.0.0.0.Mark.lean` unbroken.

### Q2. Scope of Section B6 (eliminating historical namespaces and subfolders in `fm/lean/Aleph/`)

- **Observation:** `fm/lean/Aleph/` currently holds `301` tracked `.lean` files across 5 subfolders (`AlephExternal`, `Sciences`, `Discovery`, `Woland`, `Education`) referenced by `fm/lean/lakefile.toml`, and workspace rules prohibit unapproved bulk deletions.
- **Recommended default:** Strictly obey **no new subfolders** (both new Lean files go flat into `fm/lean/Aleph/`), leave existing tracked subfolders and pre-existing `ANA-000-ALEPH/` working-tree edits untouched during this slice, and produce a **machine-checked B6 Elimination & Absorption Ledger** (covering the `141` orphan `.olean`s, duplicate `SignedDifference`/`BalanceCompletion`/`LggrI*` families, and PREGEN/SN/MSS-N/GEN/Symbol Game/Eschaton namespaces with earliest justified flat addresses) ready for an explicitly authorized deletion PR.

### Q3. Bounded multi-toolchain corpora in Work Package A

- **Recommended default:**
  - **`C03-clean` (`v4.33.0`):** `661` live source-matched `Aleph` `.olean`s + `35` `One` `.olean`s (excluding the `141` orphan `.olean`s, logged separately).
  - **`C01-proofs` (`v4.33.0`, `--include-proofs`):** ~25 core `Aleph` (`0.0.0.0.*`–`0.0.2.*`, `0.1.1.*`, `0.4.1.13.10`, `0.4.4.0.67`) + core `One` (`0.0.MinusOne`, `1.0.Core`, `1.2.AlephIR`) modules with full theorem proof bodies ingested.
  - **`M01-Mathlib` (`v4.36.0`):** ~200–300 precompiled Mathlib `.olean`s spanning the 14 B5 subjects (`Logic`, `Data.Rel`, `Data.Quot`, `Order`, `Algebra.Group`, `LinearAlgebra`, `CategoryTheory`), stored in a separate `v4.36.0` SQLite DB (zero cross-toolchain mixing).
  - **`I04-Math-10k` (`v4.34.1`):** Read-only source inventory across `≥10,000` `.lean` files in `fm/lean/Math/` (`Algebra`, `GroupTheory`, `LinearAlgebra`, `Order`, `CategoryTheory`, `InformationTheory`, `WitnessedDifference`, `Topology`, plus `Combinatorics` slice), explicitly tagged `source_inventory_only`.

---

## Proposed Changes

### Work Package A — Corpus Ingestion, Structural Discovery, & Rust Engine

1. **Modify `omega_engine/alephir/lean/ExportIR.lean`:**
   - Detect sibling `<file>.private` (`v4.36.0` Lean module system) alongside `.olean`, merge private `thmInfo`/`defnInfo` over exported `axiomInfo` stubs so Mathlib theorems (`mul_inv_cancel_right`) are exported as `"kind": "theorem"` rather than `"axiom"`, and record `"module_private_checked": bool` in `extra`.
   - Add `--max-body-nodes N` guard for `--include-proofs` so oversized proof terms record `"body_omitted_reason": "body-node-budget"` instead of exhausting memory.
   - Preserve exact compatibility on `v4.33.0` `.olean`s (`Aleph`, `One`).
2. **Modify `src/alephir/src/expr.rs`, `src/alephir/src/store.rs`, `src/alephir/src/bin/aleph_ir.rs`, and `omega_engine/alephir/aleph_ir/engine_client.py`:**
   - Preserve `PRAGMA user_version = 4` backward compatibility with `aleph_ir/index.py` via two **additive** SQLite tables populated during batched Rust ingest:
     - `decl_dep(decl_id, target_name, slot)` (`'type' | 'body'`, indexed on `(target_name, decl_id)`).
     - `decl_structural_sig(decl_id, conclusion_head, pi_depth, coercion_depth, stripped_type_key, coercion_stripped_key, basis_hint)`.
   - Implement safe, pure structural functions in `expr.rs` (keeping `unsafe` confined to `store.rs` FFI):
     - `peel_pi` / `conclusion_head` (resolving the `82.5%` `head_constant = NULL` gap on quantified theorems).
     - `coercion_depth` (quantifying Lean typeclass projection chains like `Group.toDivInvMonoid → ... → instHMul`).
     - `stripped_type_key` (universe & binder-info normalized) and `coercion_stripped_key` (Vertical B → Vertical A feedback view collapsing `BinderInfo = 3` typeclass projections and `HMul`/`HAdd` wrappers into an abstract operation slot to expose candidate structural families such as `Group` ↔ `AddGroup` — explicitly tagged as structural leads only, never equivalence).
   - Add Rust CLI commands + thin Python wrappers:
     - `aleph-ir analyze-families --db <sqlite> [--min-cluster 2] [--limit 50]`
     - `aleph-ir deps --db <sqlite> --name <decl> [--direction forward|reverse] [--depth 2]`
3. **Add `omega_engine/alephir/aleph_ir/corpus_pipeline.py` (thin orchestrator):**
   - Filters live source-matched `.olean`s vs stale orphan `.olean`s, dispatches package-pinned `elan` toolchains (`v4.33.0` / `v4.36.0`) to `ExportIR.lean`, pipes into `aleph-ir.exe ingest`, runs `I04-Math-10k` read-only inventory, and emits structured measurement receipts to the scratch directory + `benchmarks.jsonl`.

---

### Work Package B — Foundational Reconstruction from `MinusOne` (20 Constructions)

1. **Add flat `fm/lean/Aleph/0.0.0.0.0.MinusAlephCore.lean`:**
   - Zero-axiom (`Init` only, no `sorry`/`admit`/`propext`/`funext`/`Classical.choice`/`Quot.sound`) consolidation of `Aleph.MinusOne` (`Role`, `Port`, `Polarity`, `Polarity.flip`, `Confrontation`, `LocusEq`, `Unlinked`, `RolePreserving`, `IrreflHit`, `Coherent`, `ExclusiveHit`/`ExclusiveMiss`, `ProfileCollision`, `PrimitiveProjectionObstruction`, `SelfPairing`, `confrontation_lawvere_missing_image`, `bitConfrontation` bridge) with `#print axioms` audit.
2. **Add flat `fm/lean/Aleph/0.0.0.0.8.GenerativeReconstruction.lean`:**
   - Zero-`sorry`, zero-custom-axiom kernel-checked Lean 4 module (all `#print axioms` audited) executing **20 concrete reconstructions** across all 14 Section B5 subjects, grounded in ingested `Aleph`, `One`, and `Mathlib` declarations:
     1. **Equality & distinction:** `Coherent` opposite-verdict separation vs `g3_not_transitive` (non-hit requires wiring/report term for transitivity).
     2. **Equality & distinction (`PreMark`/`Mark`):** `MinusOne` single-token collapse to `Mark` (`mark_no_witnessed`) + explicit audit of `PreMark.Read` polymorphic host-reading boundary.
     3. **Relations:** `ofComparison`/`SameAt`/`PtdRel`/`d2` initiality from `singleWitness`; refutes forced symmetry (`symmetric_apartness_refuted_by_single_witness`).
     4. **Functions (Injectivity):** `Function.Injective` reconstructed as zero `Obstruction.O f id` pairs.
     5. **Functions (Partiality / Refusal):** Open-world `MinusOne` unconfronted pairs + `PartialSection`, eliminating `SymbolGame`-specific wrapper; witnesses totalization refusal-merge obstruction.
     6. **Composition:** Tier-2 cross-role port chaining (`dem ↔ adm`), unifying report postprocessing & `DRE.run_append`; witnesses Tier-1 `RolePreserving` obstruction.
     7. **Equivalence & quotient:** `ReportKernel` / `RealizedReportFiber` / `QuotientDescent` / `FiberDescent` unified via `realized_fiber_decode_iff`; isolates `Quot.sound` as the Lean quotient-equality term.
     8. **Equivalence (Behavioral):** `AlephCore.Future` / `DRE.obsEq` / `ClosureContinuation` unified via continuation demands; witnesses `pointwise_eq_not_congruence`.
     9. **Involution:** `Polarity.flip` / `Ends.swap` / `InvolutionPrimitiveTrial.Invol` / parity NF unified; witnesses `Invol Unit` fixed-point countermodel showing `free` is independent.
     10. **Order:** `CriterionRefines` / `Refines` preorder + `Joint` binary meet (`joint_least`, `joint_idempotent`); witnesses non-antisymmetry (preorder, not partial order, without fiber quotienting).
     11. **Closure:** `LocusEq`, `Erasure.Cl`, `DRE.Retraction`, `ResidualClosure` unified as monotone-extensive-idempotent closure with safety trim; witnesses `no_attainable_common_lower_bound` (finiteness term).
     12. **Counting:** `Tally` / `AlephCore/5.0.Counting` from `step_oneway` + injective extension; constructive finite pigeonhole obstruction (`Fin (n+1) → Fin n` forces `Obstruction.O`).
     13. **Algebraic operations (Monoid):** `tAdd`, `TraceAlgebra`, `DRE` word concatenation, and Mathlib `Monoid`/`AddMonoid` (`to_additive` duplication collapsed) unified as associative composition + identity; witnesses non-commutative & non-cancellative finite countermodels.
     14. **Algebraic operations (Signed balance):** `SignedDifference`, `BalanceCompletion`, `AlephCore/5.1.Integers` unified via one generic **PairQuotient Lift** repairing `Tally` subtraction obstruction.
     15. **Groups:** Mathlib `Group`/`AddGroup` (`mul_inv_cancel_right` with 6-deep typeclass coercion chain) & `Z3` collapsed to a 4-field `GroupPresentation` + cancellation theorem; witnesses absorbing-monoid obstruction to inverses.
     16. **Groups / Localization (Ratio):** `RatioResidual`, `GaussianLocalization`, `AlephCore/5.3.GaussianRationals` reconstructed as the **same PairQuotient Lift** from #14 applied multiplicatively with `den ≠ 0`; witnesses zero-divisor obstruction when `den = 0` is allowed.
     17. **Linear structures:** Finite coordinate `A`-module (`Fin n → A`) + `L1`/bilinear defect pairing (`Vec3`, `CoupledSection`, `AdditiveTensorCompletion`); witnesses equal-support non-linear obstruction and finite-floor vs infinite-Hilbert obstruction.
     18. **Boundary & coboundary:** `d₁ ∘ d₀ = 0` exactness (`d0Z3`/`d1Z3`, `Cycle.d0`, `0.4.1.13.10.CochainBoundary`); witnesses `ir1_strictly_weaker_than_ir2` (additive `IR-2` cannot collapse into `IR-1` report kernels).
     19. **Local-to-global gluing (LGGR):** The 13 `LggrI*` modules (`1.1.0.0.100–112`) + `PairwiseGlobalObstruction` unified into one local-cover vs global-defect schema; witnesses 3-patch All-Green/Global-Red (`I = 6`) and 2-edge coupled soundness (`I = 0`).
     20. **Observation, descent, & Lift/Forget NF:** `Obstruction`, `Refinement`, `CriterionRetention`, `FiniteLiftObstruction`, `DRE`, and non-commuting Lift/Forget (`L^m ∘ F^n`, `lf_loss`) unified; witnesses non-uniqueness of minimal repair without an explicit cost order.
3. **Add `omega_engine/alephir/research/RECONSTRUCTION_EXPERIMENT_001.md`:**
   - Full 7-field reconstruction records (`Original mathematical construction`, `Necessary assumptions`, `Existing foundational representation`, `Eliminated structure`, `Reconstruction`, `Verification`, `Remaining obstruction`) for all 20 items, classified `PROVED` / `CHECKED` / `ASSUMED` / `CONJECTURE` / `REFUTED` / `OPEN`.
   - Evidence-backed **Section B6 Elimination & Absorption Audit Ledger** (without destructive file deletion).
   - **Combined Convergence Assessment** reporting: (a) what Vertical A exposed for Vertical B, (b) what Vertical B required Vertical A to represent (plus measured before/after family-clustering results from the `coercion_stripped_key` + `pi`-peeled feedback pass on `C03-clean` and `M01-Mathlib`), (c) eliminable machinery, and (d) remaining missing mathematical structure.
4. **Update tests and persistent records:**
   - Add targeted `omega_engine/alephir/tests/test_dual_vertical_v1.py` and update `roadmap.md`, `test_plan.md`, `benchmarks.jsonl`, `decisions.md`, `claim_ledger.md`, and `implementation_status.md` under `omega_engine/alephir/` with separate Vertical A and Vertical B scoreboards.

---

## Verification Plan (Scoped, Sequential Checks)

1. **Rust tests & release build:**

   ```powershell
   $env:CARGO_HOME = "$env:USERPROFILE\.cargo"
   cargo test --offline --manifest-path src/alephir/Cargo.toml
   cargo build --release --offline --manifest-path src/alephir/Cargo.toml
   ```

   - Verify all 15 existing + new `expr.rs`/`store.rs` tests pass (`#![deny(unsafe_code)]` preserved outside `store.rs`).
2. **Lean `4.33.0` kernel check & axiom audit (from `fm/lean/`):**

   ```powershell
   lake env lean Aleph/0.0.0.0.0.MinusAlephCore.lean
   lake env lean Aleph/0.0.0.0.8.GenerativeReconstruction.lean
   ```

   - Verify exit `0`, zero `sorry`/`admit`/custom axioms, and inspect every `#print axioms` line (`0.0.0.0.0.MinusAlephCore.lean` axiom-free; `0.0.0.0.8.GenerativeReconstruction.lean` explicitly bounded).
3. **`ExportIR.lean` `v4.36.0` `.olean.private` check:**

   ```powershell
   elan run leanprover/lean4:v4.36.0 lean --run omega_engine/alephir/lean/ExportIR.lean --max 10 --module Mathlib.Algebra.Group.Defs fm/lean/Math/MUB/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Group/Defs.olean
   ```

   - Verify `mul_inv_cancel_right` emits `"kind": "theorem"` (not `"axiom"`).
4. **Targeted Python parity, DB compat, crash recovery, & dual-vertical tests:**

   ```powershell
   $env:PYTHONPATH = "omega_engine/alephir"
   py -3.12 -m unittest tests.test_rust_engine_parity tests.test_store_compat_and_recovery tests.test_dual_vertical_v1 -v
   ```

5. **Corpus runs & convergence re-scan (artifacts in scratch dir, metrics appended to `benchmarks.jsonl`):**
   - `C03-clean`: Peak RSS `< 300 MB`, `PRAGMA quick_check = ok`, `0` FK errors, `conclusion_head` coverage jump over `17.5%`, `decl_dep` edge count.
   - `C01-proofs`: theorem `body_root IS NOT NULL`, zero `aleph-ir inspect` reconstruction failures.
   - `M01-Mathlib` (`v4.36.0`): theorem/axiom accuracy, `coercion_depth` histogram, `coercion_stripped_key` `Group`/`AddGroup` family clustering.
   - `I04-Math-10k` (`v4.34.1`, read-only): `≥10,000` `.lean` files inventoried with zero modifications to `fm/lean/Math/`.

### Re-plan Triggers

Pause and re-plan rather than improvise if:

- Lean `v4.36.0` `readModuleData` cannot load `.olean.private` directly without switching to `importModules` + `LEAN_PATH`.
- Adding `decl_dep` / `decl_structural_sig` pushes `C03-clean` Peak RSS above `300 MB` or slows ingest by `>2×`.
- Any of the 20 Lean reconstructions hits an unexpected classical-axiom or universe obstruction that alters the theorem statement.
- Any step requires touching pre-existing uncommitted files in `ANA-000-ALEPH/` or deleting tracked files in `fm/lean/Aleph/`.
