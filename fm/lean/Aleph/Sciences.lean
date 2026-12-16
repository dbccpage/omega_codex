/-
Annex aggregate for the Sciences recomposition into Aleph (Slice C,
AuthorityEffect: None; canonical owner after PR #1428 single-owner migration). Imports exactly the 62 Mathlib-free
closure modules staged under Aleph/Sciences/ (58 from PR #1428 plus the
4 core-only Relativity ports CosmologicalCouplingReplay,
FieldEquationConstraintReplay, GravityProxyVsReggeSum,
LossLedgerAssociativity at pin abc966fa44fc3cbb13e1eb610407f4512f3e7779). Origin pin:
dbccpage/omega_codex 5eb6fab6adefea30ec142e2a336baf157911a226
(fm/lean/Sciences). No forwarding shims (no-shims rule): Sciences originals are
deletion-owed, importers rewired to Aleph.Sciences.* (MIGRATION_LEDGER.md).
See Sciences/README.md, Sciences/SINGLE_OWNER_MIGRATION.md, RECOMPOSE_RECEIPT.md.
-/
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
import Aleph.Sciences.Relativity.CosmologicalCouplingReplay
import Aleph.Sciences.Relativity.FieldEquationConstraintReplay
import Aleph.Sciences.Relativity.GravityProxyVsReggeSum
import Aleph.Sciences.Relativity.LossLedgerAssociativity
