# Aleph.Sciences — recomposed Mathlib-free Sciences residue (Slice C)

AuthorityEffect: None. Staged locally only; **not pushed**. Origin:
`fm/lean/Sciences/` at `dbccpage/omega_codex` pin
`5eb6fab6adefea30ec142e2a336baf157911a226`. Full evidence:
`~/workspace/sciences_aleph/RECOMPOSE_RECEIPT.md`.

58 modules: the transitive Mathlib-free closure of the 166 Sciences Lean
files (imports resolve only to core/`Std`, one existing Aleph module, or
other closure modules). Layout mirrors `Sciences/Physics/` with `Physics`
dropped: `Quantum/` (34 direct + `FermionSign/` 8 + `Gauge/` 2 +
`Majorana/` 7; `JordanQubit/` contributes 0 — all 7 excluded) and
`Relativity/` (7). Mechanical changes only: origin banner per file and
import rewriting to `Aleph.Sciences.*` (2 internal imports rewritten;
2 `import Std` kept — core `Std`, boundary-allowed; 1 pre-existing
`Aleph.«1.2.0.0.16.CoupledRelationalProjectors»` import kept).
No statement weakened; no `sorry`/`admit` tactic/`axiom`/`native_decide`/`Float`.

Annex aggregate: `../Sciences.lean` (`Aleph.Sciences`) imports all 58.

## Proposed `Aleph.lean` change (parent decision — NOT staged)

The aggregate already has 467 imports and 336 top-level Aleph files sit
outside it, so adding 58 lines is not obviously right. Recommended
minimal form — one line:

```lean
import Aleph.Sciences
```

Alternative, if the aggregate convention must stay flat/explicit, the 58
lines are exactly the imports in `../Sciences.lean`:

```lean
import Aleph.Sciences.Quantum.AmplitudeBridge
import Aleph.Sciences.Quantum.BuildabilitySetS
import Aleph.Sciences.Quantum.CabelloVertexData
import Aleph.Sciences.Quantum.ChiralSuperconductorCore
import Aleph.Sciences.Quantum.ComponentQuantum
import Aleph.Sciences.Quantum.ContextualityThresholds
import Aleph.Sciences.Quantum.ContinuousTimeLocalityLimit
import Aleph.Sciences.Quantum.ContinuumLiftBoundary
import Aleph.Sciences.Quantum.CptpChannelsStinespring
import Aleph.Sciences.Quantum.DerivationDagQMClosure
import Aleph.Sciences.Quantum.DiscreteDynamicsStone
import Aleph.Sciences.Quantum.DynamicsDichotomy
import Aleph.Sciences.Quantum.EmbeddingRelativity
import Aleph.Sciences.Quantum.EntropyDefs
import Aleph.Sciences.Quantum.FermionGinCore
import Aleph.Sciences.Quantum.FermionSign.BfLinkedFluxBraiding
import Aleph.Sciences.Quantum.FermionSign.FermionSignCore
import Aleph.Sciences.Quantum.FermionSign.FermionSignOrbits
import Aleph.Sciences.Quantum.FermionSign.FermionSignThetaTermComplexWeight
import Aleph.Sciences.Quantum.FermionSign.KitaevSectorBlock
import Aleph.Sciences.Quantum.FermionSign.LaughlinRootAmbiguity
import Aleph.Sciences.Quantum.FermionSign.MeronCharacter
import Aleph.Sciences.Quantum.FermionSign.MeronClusterInvolution
import Aleph.Sciences.Quantum.FiniteOperationalClosureContract
import Aleph.Sciences.Quantum.FiniteQM
import Aleph.Sciences.Quantum.Gauge.GaugeAuthorForcingCore
import Aleph.Sciences.Quantum.Gauge.RaveraDfmFiniteToContinuum
import Aleph.Sciences.Quantum.GleasonRationalPlane
import Aleph.Sciences.Quantum.GroupParameter
import Aleph.Sciences.Quantum.HeisenbergRepresentationUniqueness
import Aleph.Sciences.Quantum.HigherDimConductorBounds
import Aleph.Sciences.Quantum.L1ResidualSectorWeights
import Aleph.Sciences.Quantum.LatticeGaugeManybodyBenchmark
import Aleph.Sciences.Quantum.Majorana.Core
import Aleph.Sciences.Quantum.Majorana.ExactWitnesses
import Aleph.Sciences.Quantum.Majorana.GinAndKitaev
import Aleph.Sciences.Quantum.Majorana.QcLimitsSchedules
import Aleph.Sciences.Quantum.Majorana.ReadoutControls
import Aleph.Sciences.Quantum.Majorana.ReadoutObstructions
import Aleph.Sciences.Quantum.Majorana.TorusDistance
import Aleph.Sciences.Quantum.NoSignallingCore
import Aleph.Sciences.Quantum.OperationalAxiomSelection
import Aleph.Sciences.Quantum.PrimToQmSelection
import Aleph.Sciences.Quantum.QuantumReadouts
import Aleph.Sciences.Quantum.RefinementSubsystemTower
import Aleph.Sciences.Quantum.TensorCommutingCorrelationFrontier
import Aleph.Sciences.Quantum.TerminalPriceList
import Aleph.Sciences.Quantum.TowerTopologicalCompletion
import Aleph.Sciences.Quantum.WeylCcrResidual
import Aleph.Sciences.Quantum.WorldCovariantWignerYanase
import Aleph.Sciences.Quantum.WorldRebitHiddenDirection
import Aleph.Sciences.Relativity.BoxReggeAction
import Aleph.Sciences.Relativity.BoxSubdivision
import Aleph.Sciences.Relativity.FiniteQFTAndGravity
import Aleph.Sciences.Relativity.HappyMincut
import Aleph.Sciences.Relativity.PatchInterval
import Aleph.Sciences.Relativity.ReggeWdwCore
import Aleph.Sciences.Relativity.VarietyGraphLean
```

Either way this is a parent/Jeremy decision; no modified `Aleph.lean`
is staged here. Note the boundary checker seeds every `.lean` under
`Aleph/` except `AlephExternal/`, so these modules enter the checked
closure on landing whether or not the aggregate imports them.
