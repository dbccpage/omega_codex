# Single-owner migration ledger (PR #1428 review response)

AuthorityEffect: None. Relationship and verification status are recorded
separately. Pin `5eb6fab6adefea30ec142e2a336baf157911a226`; PR head before
migration `5735441711eb5f11d5d3fc7da4bdac62e846e567`; base `a5b6deca`.

## Decision

Canonical owner for the 58 Mathlib-free closure modules: the annex
`fm/lean/Aleph/Sciences/**`. Each Sciences original is **replaced** by a
compatibility shim (forwarding import only); no source file is deleted,
no declaration is retired, no statement changes. Justification: annex is
Mathlib-free (Aleph boundary), already compiles standalone on both
toolchains, and aggregate inclusion was the goal; shims preserve every
bare-name consumer and Lake root (`QuantumPhysics`, `MajoranaQuantum`,
`AlephQubitMatrixSource`, `AlephCochainConsumerSources`,
`AlephReggeSource`) with additive lakefile change only (below). Per-module exceptions: none.

## Census (recomputed 2026-12-15)

- Annex vs originals: 58/58 files identical modulo origin banner and
  import lines (programmatic strip-and-compare). All 58 originals at PR
  head are blob-identical to pin sources (58/58 SHA match).
- Declarations parsed in annex: 2,077 (2,051 unique fully-qualified);
  the sole repeated name is `private def l5aProvenance` in 27 modules
  (module-mangled, no collision). Source theorems: 1,018 (1,002 public
  + 16 private; prior census reported 1,017, missing `@[ext] GaussRat.ext`).
- Annex vs rest of Aleph (search_code on main, 162 sequential queries):
  no exact namespace collision. Shared parents only:
  `WitnessedDifference` (annex sub-namespaces AmplitudeBridge,
  BoxReggeAction, BoxSubdivision, ComponentQuantum, NoSignallingCore —
  all absent from Aleph), `ObserverWorld` (annex WignerYanaseQ10/RebitQ9
  absent), `QuantumMechanics` (annex DerivationDagQMClosure/
  CabelloVertexData absent), `Reasoning` (annex GradeTwo.QuantumReadouts
  absent). Caveat: namespace-phrase search, not full declaration census
  of the 910-file Aleph tree.
- Bare-name consumers outside Sciences (main): FiniteQM ← QubitReadout;
  DerivationDagQMClosure ← 6 files in Derivations/Math; HappyMincut ←
  FiniteCorrespondenceGate, HappyThreeReadings; AmplitudeBridge ←
  ClassicalCorner; ComponentQuantum ← DropOneImports; EntropyDefs ← 3
  Math/Tfqm+Probability files; NoSignallingCore ← DyadicEncounterHandover;
  BoxReggeAction ← ZoneStationarity, FiniteGravityObstructions;
  BoxSubdivision ← ReggeRenormalizationGate; Majorana.ReadoutObstructions
  ← TorusReadoutCost; DiscreteDynamicsStone/DynamicsDichotomy ← Math/Tfqm.
  Aggregate-reachable today: FiniteQM, Majorana.ReadoutObstructions,
  BoxReggeAction. All preserved by shims. `import Sciences*` anywhere: 0.

## Per-module disposition (58)

| Sciences original (now shim) | Canonical annex module | Disposition |
|---|---|---|
| `Sciences/Physics/Quantum/AmplitudeBridge.lean` | `Aleph.Sciences.Quantum.AmplitudeBridge` | replaced-by-shim |
| `Sciences/Physics/Quantum/BuildabilitySetS.lean` | `Aleph.Sciences.Quantum.BuildabilitySetS` | replaced-by-shim |
| `Sciences/Physics/Quantum/CabelloVertexData.lean` | `Aleph.Sciences.Quantum.CabelloVertexData` | replaced-by-shim |
| `Sciences/Physics/Quantum/ChiralSuperconductorCore.lean` | `Aleph.Sciences.Quantum.ChiralSuperconductorCore` | replaced-by-shim |
| `Sciences/Physics/Quantum/ComponentQuantum.lean` | `Aleph.Sciences.Quantum.ComponentQuantum` | replaced-by-shim |
| `Sciences/Physics/Quantum/ContextualityThresholds.lean` | `Aleph.Sciences.Quantum.ContextualityThresholds` | replaced-by-shim |
| `Sciences/Physics/Quantum/ContinuousTimeLocalityLimit.lean` | `Aleph.Sciences.Quantum.ContinuousTimeLocalityLimit` | replaced-by-shim |
| `Sciences/Physics/Quantum/ContinuumLiftBoundary.lean` | `Aleph.Sciences.Quantum.ContinuumLiftBoundary` | replaced-by-shim |
| `Sciences/Physics/Quantum/CptpChannelsStinespring.lean` | `Aleph.Sciences.Quantum.CptpChannelsStinespring` | replaced-by-shim |
| `Sciences/Physics/Quantum/DerivationDagQMClosure.lean` | `Aleph.Sciences.Quantum.DerivationDagQMClosure` | replaced-by-shim |
| `Sciences/Physics/Quantum/DiscreteDynamicsStone.lean` | `Aleph.Sciences.Quantum.DiscreteDynamicsStone` | replaced-by-shim |
| `Sciences/Physics/Quantum/DynamicsDichotomy.lean` | `Aleph.Sciences.Quantum.DynamicsDichotomy` | replaced-by-shim |
| `Sciences/Physics/Quantum/EmbeddingRelativity.lean` | `Aleph.Sciences.Quantum.EmbeddingRelativity` | replaced-by-shim |
| `Sciences/Physics/Quantum/EntropyDefs.lean` | `Aleph.Sciences.Quantum.EntropyDefs` | replaced-by-shim |
| `Sciences/Physics/Quantum/FermionGinCore.lean` | `Aleph.Sciences.Quantum.FermionGinCore` | replaced-by-shim |
| `Sciences/Physics/Quantum/FermionSign/BfLinkedFluxBraiding.lean` | `Aleph.Sciences.Quantum.FermionSign.BfLinkedFluxBraiding` | replaced-by-shim |
| `Sciences/Physics/Quantum/FermionSign/FermionSignCore.lean` | `Aleph.Sciences.Quantum.FermionSign.FermionSignCore` | replaced-by-shim |
| `Sciences/Physics/Quantum/FermionSign/FermionSignOrbits.lean` | `Aleph.Sciences.Quantum.FermionSign.FermionSignOrbits` | replaced-by-shim |
| `Sciences/Physics/Quantum/FermionSign/FermionSignThetaTermComplexWeight.lean` | `Aleph.Sciences.Quantum.FermionSign.FermionSignThetaTermComplexWeight` | replaced-by-shim |
| `Sciences/Physics/Quantum/FermionSign/KitaevSectorBlock.lean` | `Aleph.Sciences.Quantum.FermionSign.KitaevSectorBlock` | replaced-by-shim |
| `Sciences/Physics/Quantum/FermionSign/LaughlinRootAmbiguity.lean` | `Aleph.Sciences.Quantum.FermionSign.LaughlinRootAmbiguity` | replaced-by-shim |
| `Sciences/Physics/Quantum/FermionSign/MeronCharacter.lean` | `Aleph.Sciences.Quantum.FermionSign.MeronCharacter` | replaced-by-shim |
| `Sciences/Physics/Quantum/FermionSign/MeronClusterInvolution.lean` | `Aleph.Sciences.Quantum.FermionSign.MeronClusterInvolution` | replaced-by-shim |
| `Sciences/Physics/Quantum/FiniteOperationalClosureContract.lean` | `Aleph.Sciences.Quantum.FiniteOperationalClosureContract` | replaced-by-shim |
| `Sciences/Physics/Quantum/FiniteQM.lean` | `Aleph.Sciences.Quantum.FiniteQM` | replaced-by-shim |
| `Sciences/Physics/Quantum/Gauge/GaugeAuthorForcingCore.lean` | `Aleph.Sciences.Quantum.Gauge.GaugeAuthorForcingCore` | replaced-by-shim |
| `Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean` | `Aleph.Sciences.Quantum.Gauge.RaveraDfmFiniteToContinuum` | replaced-by-shim |
| `Sciences/Physics/Quantum/GleasonRationalPlane.lean` | `Aleph.Sciences.Quantum.GleasonRationalPlane` | replaced-by-shim |
| `Sciences/Physics/Quantum/GroupParameter.lean` | `Aleph.Sciences.Quantum.GroupParameter` | replaced-by-shim |
| `Sciences/Physics/Quantum/HeisenbergRepresentationUniqueness.lean` | `Aleph.Sciences.Quantum.HeisenbergRepresentationUniqueness` | replaced-by-shim |
| `Sciences/Physics/Quantum/HigherDimConductorBounds.lean` | `Aleph.Sciences.Quantum.HigherDimConductorBounds` | replaced-by-shim |
| `Sciences/Physics/Quantum/L1ResidualSectorWeights.lean` | `Aleph.Sciences.Quantum.L1ResidualSectorWeights` | replaced-by-shim |
| `Sciences/Physics/Quantum/LatticeGaugeManybodyBenchmark.lean` | `Aleph.Sciences.Quantum.LatticeGaugeManybodyBenchmark` | replaced-by-shim |
| `Sciences/Physics/Quantum/Majorana/Core.lean` | `Aleph.Sciences.Quantum.Majorana.Core` | replaced-by-shim |
| `Sciences/Physics/Quantum/Majorana/ExactWitnesses.lean` | `Aleph.Sciences.Quantum.Majorana.ExactWitnesses` | replaced-by-shim |
| `Sciences/Physics/Quantum/Majorana/GinAndKitaev.lean` | `Aleph.Sciences.Quantum.Majorana.GinAndKitaev` | replaced-by-shim |
| `Sciences/Physics/Quantum/Majorana/QcLimitsSchedules.lean` | `Aleph.Sciences.Quantum.Majorana.QcLimitsSchedules` | replaced-by-shim |
| `Sciences/Physics/Quantum/Majorana/ReadoutControls.lean` | `Aleph.Sciences.Quantum.Majorana.ReadoutControls` | replaced-by-shim |
| `Sciences/Physics/Quantum/Majorana/ReadoutObstructions.lean` | `Aleph.Sciences.Quantum.Majorana.ReadoutObstructions` | replaced-by-shim |
| `Sciences/Physics/Quantum/Majorana/TorusDistance.lean` | `Aleph.Sciences.Quantum.Majorana.TorusDistance` | replaced-by-shim |
| `Sciences/Physics/Quantum/NoSignallingCore.lean` | `Aleph.Sciences.Quantum.NoSignallingCore` | replaced-by-shim |
| `Sciences/Physics/Quantum/OperationalAxiomSelection.lean` | `Aleph.Sciences.Quantum.OperationalAxiomSelection` | replaced-by-shim |
| `Sciences/Physics/Quantum/PrimToQmSelection.lean` | `Aleph.Sciences.Quantum.PrimToQmSelection` | replaced-by-shim |
| `Sciences/Physics/Quantum/QuantumReadouts.lean` | `Aleph.Sciences.Quantum.QuantumReadouts` | replaced-by-shim |
| `Sciences/Physics/Quantum/RefinementSubsystemTower.lean` | `Aleph.Sciences.Quantum.RefinementSubsystemTower` | replaced-by-shim |
| `Sciences/Physics/Quantum/TensorCommutingCorrelationFrontier.lean` | `Aleph.Sciences.Quantum.TensorCommutingCorrelationFrontier` | replaced-by-shim |
| `Sciences/Physics/Quantum/TerminalPriceList.lean` | `Aleph.Sciences.Quantum.TerminalPriceList` | replaced-by-shim |
| `Sciences/Physics/Quantum/TowerTopologicalCompletion.lean` | `Aleph.Sciences.Quantum.TowerTopologicalCompletion` | replaced-by-shim |
| `Sciences/Physics/Quantum/WeylCcrResidual.lean` | `Aleph.Sciences.Quantum.WeylCcrResidual` | replaced-by-shim |
| `Sciences/Physics/Quantum/WorldCovariantWignerYanase.lean` | `Aleph.Sciences.Quantum.WorldCovariantWignerYanase` | replaced-by-shim |
| `Sciences/Physics/Quantum/WorldRebitHiddenDirection.lean` | `Aleph.Sciences.Quantum.WorldRebitHiddenDirection` | replaced-by-shim |
| `Sciences/Physics/Relativity/BoxReggeAction.lean` | `Aleph.Sciences.Relativity.BoxReggeAction` | replaced-by-shim |
| `Sciences/Physics/Relativity/BoxSubdivision.lean` | `Aleph.Sciences.Relativity.BoxSubdivision` | replaced-by-shim |
| `Sciences/Physics/Relativity/FiniteQFTAndGravity.lean` | `Aleph.Sciences.Relativity.FiniteQFTAndGravity` | replaced-by-shim |
| `Sciences/Physics/Relativity/HappyMincut.lean` | `Aleph.Sciences.Relativity.HappyMincut` | replaced-by-shim |
| `Sciences/Physics/Relativity/PatchInterval.lean` | `Aleph.Sciences.Relativity.PatchInterval` | replaced-by-shim |
| `Sciences/Physics/Relativity/ReggeWdwCore.lean` | `Aleph.Sciences.Relativity.ReggeWdwCore` | replaced-by-shim |
| `Sciences/Physics/Relativity/VarietyGraphLean.lean` | `Aleph.Sciences.Relativity.VarietyGraphLean` | replaced-by-shim |

## Verification receipts

See RECOMPOSE_RECEIPT.md §6 for commands and scope. Summary: exact-tree
annex+shim+joint co-import compile and axiom audit (4.33.0, and 4.35.0
where stated); synthetic Lake miniature with duplicate-owner positive
control (both toolchains); assembled-closure `lake build Aleph` on a
stale 2026-12-13 aggregate copy (labelled assembled/stale, not exact
tree). Full exact-tree aggregate build and CI remain the real-checkout
gates; CI check-runs were unreadable via the connector (403).

## Remaining / Jeremy's calls

- Merge of PR #1428.
- Eventual deletion of the 58 shims after bare-name consumers migrate.
- 39 bridge-external and 36 fenced Sciences files: unchanged, Sciences-owned.
- Lake roots naming bare Sciences modules: existing roots unchanged.
  `SciencesQuantumShims` (38) and `SciencesRelativityShims` (4) root the
  42 bare names with no owning srcDir (5 rooted only at `srcDir="."`
  on a missing `fm/lean/<Name>.lean`, 37 unrooted). The other 16 stay on
  `QuantumPhysics`, `MajoranaQuantum`, `AlephCochainConsumerSources`,
  `AlephQubitMatrixSource`, and `AlephReggeSource`, which Lake already
  prefers over the stale `srcDir="."` roots. Repointing existing roots
  at `Aleph.Sciences.*` is optional follow-up.
