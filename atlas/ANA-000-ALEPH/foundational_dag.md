# Foundational Dependency DAG — `ANA-000-ALEPH`

**AuthorityEffect:** None.
**Toolchain verified:** `leanprover/lean4:v4.35.0` (zero `sorry`, zero `admit`, zero new custom axioms, zero circular imports).

This document reconstructs the smallest defensible acyclic dependency graph for the consolidated foundational mathematics across `fm/lean/Aleph`, `fm/lean/Aleph/Core` (migrated from historical `atlas/ANA-000-ALEPH/lean4/AlephCore/`, retired 2026-12-27), `fm/lean/AlephIR`, and `fm/lean/Math/WitnessedDifference`.

---

## 1. Critique of the Provisional Linear Order

The provisional linear order (`MinusOne → First commitment → Witnessed distinction → One → WDP → Presentation-relative adequacy → Joint adequacy → Lift/Forget → Aleph → IR → Normal forms → Computation`) fails in multiple places because it conflates independent roots, missing bridges, and priced host terms with derived edges.

| # | Adversarial Dependency Question | Answer in Compiled Lean | Exact Witness / Owner |
|---|---|---|---|
| 1 | Does WDP presuppose `AlephCore`? | **No.** Both share the same finite obstruction predicate `O pi need a b` on a supplied carrier. | `AlephCore.FoundationalEquivalences.one_O_iff_aleph_O` (`Iff.rfl`); `Aleph.Obstruction.O` |
| 2 | Does `AlephCore` presuppose obstruction? | **No.** `AlephCore.Fence` is an independent root refusing twelve candidate encodings without constructing `O`. | `AlephCore.Fence.exposure_at_least`, `AlephCore.Fence.nothing_follows` |
| 3 | Does obstruction presuppose distinction? | **Yes in the demand coordinate; converse fails.** An `O` pair gives `need a ≠ need b` (a witnessed irreflexive relation), whereas a bare irreflexive relation need not be symmetric or realizable as any `O`. | `AlephCore.Kernel.Cert.toWitnessed`; `AlephCore.FoundationalEquivalences.irrefl_not_symm_witness`, `directedEdge_not_O` |
| 4 | Does witnessed distinction presuppose recognition? | **In functional form, yes.** Evaluating `pi a = pi b` relies on host equality/comparison; without it, only one-shot confrontation exists. | `Aleph.Obstruction.O` vs `Aleph.MinusOne` (general non-Boolean bridge remains **OPEN**) |
| 5 | Does recognition presuppose persistence? | **Open / unproved.** A single-use `Unit` warrant needs no persistent identity; contrastive re-identification across contexts requires explicit persistence terms. | `AlephCore.HostCommitmentsAndBoundary.single_use_unit_warrant_unique` |
| 6 | Does `Aleph` presuppose `Lift` and `Forget`? | **Partially.** `Aleph.Capacity` counting pigeonhole and `Aleph.Chains` do not; `Aleph.LiftSchedules.LawfulLift` and `Aleph.Erasure` do. | `fm/lean/Aleph/0.1.5.5.0.LiftSchedules.lean`, `AlephCore.«1.1.Aleph»` |
| 7 | Can `Lift` and `Forget` be defined before `Aleph`? | **Yes.** Free word algebra and relational `Lift`/`Forget` tests are defined before `Aleph`, exposing underdetermination and pairing obstructions. | `AlephCore.Dual.Words`, `AlephCore.LiftForgetAndOperadBoundaries.finite_underdetermination`, `pairable_subsingleton` |
| 8 | Does normalization require an independently supplied equivalence relation (or demand + context family)? | **Yes.** Without a fixed context class `CtxOf`, `ThetaFam` collapses to equality; normalization always inherits its loss relation from declared demands and contexts. | `AlephIR.KernelCongruence.thetaFam_largest`, `AlephCore.FoundationalEquivalences.dynamics_future_iff_thetaFam` |
| 9 | Does computation require more than the preceding constructions supply? | **Yes.** Constructive decidability, finite search bounds, and explicit partiality/fuel are distinct from classical existence (`Classical.choice`). | `AlephCore.HostCommitmentsAndBoundary.findObstructionList_some_sound` vs `AlephCore.Kernel.total_factorization` |

---

## 2. Reconstructed Acyclic DAG

Solid arrows represent verified Lean dependency or bridge links. Dashed arrows represent **missing or open edges** that are NOT proved in the current formalization.

```mermaid
flowchart TD
    HOST["Host Floor (Below Lean, priced): Type, Prop, Eq, inductives, funext, propext, Quot.sound, Classical.choice"]

    subgraph ROOTS["Incomparable Root Antichain"]
        PREMARK["PreMark (Read / Natural)"]
        MINUS1["MinusOne (Confrontation, Tiers 0-3)"]
        FENCE["AlephCore.Fence (12-encoding refusal boundary)"]
    end

    MARK["Mark (Unit) vs EmptyCarrier (Empty)"]
    OBS["Reports + Obstruction.O / Factors / Joint (= WDP finite core)"]
    TWORULES["Two Rules Algebra (RR-10 Acc termination + AB33/AB34/AB36)"]
    CTX["Presentation-Relative Adequacy (CtxOf, ThetaFam, Dynamics.Future)"]
    WDPNUC["WDP Integrated Nucleus (ZeroEquivalence.Kernel, CyclePeriod, FiniteLiftObstruction, Discrete l1, FiniteStateEffectReadout)"]
    GLOBAL["Local Adequacy vs Globalization (untagged_joint_impossible, tagged_joint_exists)"]
    LIFTFORGET["Lift & Forget Tests (AlephCore.Dual.Words, UAWD003, RR-5, A29/A30)"]
    ALEPH["Aleph (Capacity, Erasure, Algebra, Chains, LiftSchedules)"]
    AIR["AlephIR (IR1-IR4, SymbolGame refusal, IrLedgerCore)"]
    NF["Normal Forms (FaithfulNormalization, RR-7/8/9)"]
    EXEC["Executable Computation (findObstructionList, RawTerm, aleph-demand-check, aleph-lean-check, src/aleph, src/alephir)"]
    ANHYP["Anhypostatic Frontier (Rounds 1-6 complete; OPEN: AC-0..AC-3 non-linear, AC-2 conditional only, co-arising target D not yet expressible)"]
    WDPDOWN["Retained WDP Mathlib Companions (ANA-004-WDP)"]

    HOST --> PREMARK
    HOST --> MINUS1
    HOST --> FENCE
    PREMARK --> MARK
    MINUS1 -.->|"MISSING EDGE: PreMark to MinusOne"| PREMARK
    MINUS1 -.->|"MISSING EDGE: MinusOne to AlephCore"| FENCE
    MINUS1 -->|"Boolean bridge only; general OPEN"| OBS
    MARK -.->|"Supply report & demand terms"| OBS
    OBS --> TWORULES
    OBS --> CTX
    OBS --> WDPNUC
    OBS --> GLOBAL
    OBS --> LIFTFORGET
    LIFTFORGET --> ALEPH
    WDPNUC --> WDPDOWN
    CTX --> NF
    ALEPH --> AIR
    AIR --> NF
    OBS --> EXEC
    AIR --> EXEC
    LIFTFORGET --> EXEC
    TWORULES -.->|"Fenced research frontier"| ANHYP
    GLOBAL -.->|"Fenced research frontier"| ANHYP
```

---

## 3. Verified Lean Import Graph Acyclicity Summary

- **Shared library `fm/lean/Aleph` + `fm/lean/AlephIR`:** Zero circular imports. Duplicate `AlephIR.FiniteLiftObstruction` and `AlephIR.MarkedPartition` removed; canonical owners are `fm/lean/Aleph/0.8.1.0.10.FiniteLiftObstruction.lean` and `fm/lean/Aleph/0.8.1.0.9.MarkedPartition.lean`.
- **Migrated WDP zero-Mathlib modules (`fm/lean/Math/WitnessedDifference/`):** `FiniteStateEffectReadout` → `Aleph.«1.1.0.0.28.FiniteHermitianization»`, `FiniteProcessComposition` → `FiniteStateEffectReadout`, `WdpParser` → `WdpSyntax`. All 8 modules build cleanly with zero `sorry` and zero Mathlib imports.
- **Consolidated `fm/lean/Aleph/Core/` (migrated from historical `atlas/ANA-000-ALEPH/lean4/AlephCore/`, retired 2026-12-27):**
  - `Aleph.Core.«0.2.FoundationalEquivalences»` → `Aleph.Core.«1.0.Core»`, `Aleph.Core.«1.1.Aleph»`, `Aleph.«0.0.0.0.3.Obstruction»`, `Aleph.«0.0.0.0.4.Refinement»`, `Aleph.«0.0.0.0.5.AuthIncompleteness»`, `Aleph.«0.0.2.1.1.ZeroEquivalence»`, `AlephIR.KernelCongruence`
  - `Aleph.Core.«0.3.TwoRulesObstructionAlgebra»`, `0.4.RepairMinimality`, `0.5.LiftForgetUnderdetermination`, `0.6.CutLawsAndResiduals`, `0.7.OperadAndLocalBounds` → `Init` only
  - `Aleph.Core.«0.8.ExecutableObstructionSearch»` → `Aleph.Core.«1.0.Core»`
  - `Aleph.Core.«0.9.HostBoundaryControls»` → `Init` only
  - `Aleph.Core.«0.10.AlignmentObstruction»` → `Aleph.Core.«1.0.Core»`, `Aleph.Core.«1.1.Aleph»`
  - `Aleph.Core.«7.1.GenesisCapacityAndHorizon»` → `Aleph.«0.1.5.5.0.LiftSchedules»` (no shim)
  - `AlephCore`, `aleph-lean-check`, and `AlephIR` build cleanly in `fm/lean` on `leanprover/lean4:v4.35.0` (`122` jobs, exit code `0`).

## 4. Claim Hygiene Summary

1. **What it supports:** An acyclic dependency graph separating root antichains, priced host terms, verified bridges, missing edges, and the fenced Anhypostatic frontier.
2. **What it does not support:** A single linear derivation from `MinusOne` or `AlephCore` to `Aleph`, `WDP`, or physics without explicit added terms.
3. **Narrowest defensible claim:** On the pinned `v4.35.0` tree, all listed bridges elaborate without circular imports, `sorry`, or new custom axioms; dashed edges remain unproved.
4. **Next test needed:** Either construct a non-Boolean bridge from `MinusOne` confrontation to `Obstruction.O`, or exhibit a finite countermodel separating general confrontation from functional obstruction.
