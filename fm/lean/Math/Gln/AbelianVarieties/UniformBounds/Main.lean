import Gln.AbelianVarieties.UniformBounds.Deduction
import Gln.AbelianVarieties.EffectiveTheta.Variety.Existence
import Gln.AbelianVarieties.UniformBounds.Endomorphisms.Adjoint
import Gln.AbelianVarieties.UniformBounds.Endomorphisms.Averaging
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.Basis
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.Counting
import Gln.AbelianVarieties.UniformBounds.MumfordTate.SmallAdmissibleAlgebra
import Gln.AbelianVarieties.UniformBounds.Endomorphisms.Discriminant
import Gln.AbelianVarieties.UniformBounds.Homomorphisms.AlgebraicClosure
import Gln.AbelianVarieties.UniformBounds.Homomorphisms.GroundField
import Gln.AbelianVarieties.UniformBounds.GaloisAction.ComplexConjugation
import Gln.AbelianVarieties.UniformBounds.Periods.Frames
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.IntegerMatrixBox
import Gln.AbelianVarieties.UniformBounds.MumfordTate.HodgeBound
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.HermiteReduction
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.Part01
import Gln.AbelianVarieties.UniformBounds.Isogenies.Image
import Gln.AbelianVarieties.UniformBounds.Isogenies.Basic
import Gln.AbelianVarieties.UniformBounds.Isogenies.Conjugation
import Gln.AbelianVarieties.UniformBounds.Isogenies.SmallIsogeny
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.Part02Key
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.ReducedBasisGenerators
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.Linear
import Gln.AbelianVarieties.UniformBounds.Markings.SignChange
import Gln.AbelianVarieties.UniformBounds.Markings.IsogeniesAndPowers
import Gln.AbelianVarieties.UniformBounds.Markings.AbelianVarietyLattice
import Gln.AbelianVarieties.UniformBounds.Markings.Sum
import Gln.AbelianVarieties.UniformBounds.MumfordTate.Algebra
import Gln.AbelianVarieties.UniformBounds.Homomorphisms.Conjugates
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.NumericalBounds
import Gln.AbelianVarieties.UniformBounds.Endomorphisms.Order
import Gln.AbelianVarieties.UniformBounds.Periods.Basis
import Gln.AbelianVarieties.UniformBounds.Periods.InvariantRiemannForm
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.Projection
import Gln.AbelianVarieties.UniformBounds.Isogenies.SummandLattice
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.Reduction
import Gln.AbelianVarieties.UniformBounds.MumfordTate.TraceRelations
import Gln.AbelianVarieties.UniformBounds.GaloisAction.Restriction
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.Smallness
import Gln.AbelianVarieties.UniformBounds.Isogenies.Subgroups
import Gln.AbelianVarieties.UniformBounds.Isogenies.SubgroupLattice
import Gln.AbelianVarieties.UniformBounds.Torsion.Tate
import Gln.AbelianVarieties.UniformBounds.Torsion.FixedPoints
import Gln.AbelianVarieties.UniformBounds.Endomorphisms.Matrices
import Gln.AbelianVarieties.UniformBounds.Torsion.KernelPoints
import Gln.AbelianVarieties.UniformBounds.Torsion.Diagonal
import Gln.AbelianVarieties.UniformBounds.Torsion.StableSubgroups
import Gln.AbelianVarieties.UniformBounds.Torsion.TateForVarieties
import Gln.AbelianVarieties.UniformBounds.Torsion.Transfer
import Gln.AbelianVarieties.UniformBounds.GaloisAction.BaseChangePoints
import Gln.AbelianVarieties.UniformBounds.GaloisAction.CMNumbers
import Gln.AbelianVarieties.UniformBounds.Markings.Zarhin
import Gln.AbelianVarieties.UniformBounds.Periods.CoherentResidues

set_option autoImplicit false
namespace AbelianUniformBounds

theorem xZH : CoherentResidueProperties := P.zh
theorem xIS1 : IS1 := P.is1 xZH
theorem conjugationAlongIsogenies_holds : ConjugationAlongIsogenies := P.is2 xZH xIS1
theorem adjoint_holds : AdjointClosureOfEndomorphisms := P.adj xZH
theorem averaging_holds : AVG := P.avg xZH xIS1 adjoint_holds
theorem sublatticeBasis_holds : SublatticeBasis := P.sublatticeBasis_of_residueProperties xZH
theorem keyBound_holds : KeyAveragingOfFull := P.key sublatticeBasis_holds
theorem latticeTate_holds : LatticeTate := P.tate xZH xIS1 adjoint_holds
theorem primeProjectorOfAveraging_holds : PrimeProjectorOfAveraging := P.primeProjector_of_adjoint xIS1 adjoint_holds
theorem latticeTorsionBound_holds : LatticeTorsionBound := P.tor
theorem subgroupBound_holds : StableSubgroupOfIsogenyBound := P.sub sublatticeBasis_holds
theorem imageBound_holds : GaloisImageOfStableSubgroups := P.img
theorem hermiteReduction_holds : HermiteReduction := P.her
theorem smallIntegralGenerators_holds : SmallIntegralGenerators := P.small_generators_reduced_basis
theorem reduction_holds : PolarizedLatticeReduction := P.red hermiteReduction_holds
theorem smallHom_holds : SmallHomomorphismSpan := P.sml xIS1 adjoint_holds smallIntegralGenerators_holds
theorem genericElement_holds : InjectiveElementOfSpan := P.gen
theorem numericalBounds_holds : NumericalBounds₂ := P.num
theorem isogenyBound_holds : LatticeIsogenyBound := P.iso xIS1 reduction_holds smallHom_holds genericElement_holds numericalBounds_holds
theorem discriminantBound_holds : DiscriminantBound₃ := P.disc
theorem order_property_holds : EndomorphismOrderBound := P.ord xIS1 adjoint_holds reduction_holds smallIntegralGenerators_holds discriminantBound_holds numericalBounds_holds
theorem subspaceCount_holds : SmallSubspaceCount := P.cnt
theorem basisChange_holds : PeriodBasisChange₂ := P.bas
theorem complexityDegreeBound_holds : ComplexityDegreeBound₂ := P.auxiliaryClaim numericalBounds_holds
theorem rational_trace_relations_holds : RationalTraceRelations := P.rel
theorem mumfordTateAlgebra_holds : MumfordTateSmallSpan := P.mumfordTateSpan rational_trace_relations_holds numericalBounds_holds
theorem projection_holds : HomProjectionBound := P.prj adjoint_holds numericalBounds_holds
theorem hodgeIsogenyTransport_holds : HodgeIsogenyTransport := P.hpr
theorem smallHodgeAlgebra_holds : SmallHodgeAlgebra := P.hdg reduction_holds projection_holds smallHom_holds genericElement_holds hodgeIsogenyTransport_holds numericalBounds_holds
theorem markingSum_holds : MarkingSum := P.markingSum_holds₂
theorem markingConjugate_holds : MarkingConjugate := P.markingConjugate_holds₂
theorem markingIsogeny_holds : MarkingIsogeny := P.markingIsogeny_of_coherentResidues xZH
theorem zarhinTrick_holds : ZarhinTrick := P.zarhinTrick_holds₂ xZH (SiegelZilberPinkAssembly.galoisMarkingExists_of_open ⟨⟩)
theorem compositumField_holds : CompositumDegreeBound := P.fld
theorem xUP : GeometricPointsBaseChange := P.up
theorem restriction_holds : GaloisRestrictionExistence := P.res
theorem torsionEndomorphismTransfer_holds : TorsionEndomorphismTransfer := P.tend
theorem torsionPointsInKernel_holds : TorsionPointsInKernel := P.torsionPointsInKernel_holds₂
theorem tateTorsionTransfer_holds : TateTorsionTransfer := P.tateTorsionTransfer_holds₂
theorem torsionSubgroupTransfer_holds : TorsionSubgroupTransfer := P.tsub
theorem torsionCMTransfer_holds : TorsionCMTransfer := P.torsion_transfer
theorem words : Words := P.cmNumber_examples
theorem torsionFixedPointOfPrimeGroup_holds : TorsionFixedPointOfPrimeGroup := P.torsionFixedPointOfPrimeGroup_of_words words
theorem frameExistence_holds : TorsionFrameExistence := P.frm xZH
theorem polarisation_holds : InvariantPolarizationExistence := P.pol xZH
theorem linearity_holds : ComplexLinearityOfHoms := P.lin
theorem normalityOfFrameSystems_holds : NormalityOfFrameSystems := P.normalityOfFrameSystems_holds₂ xZH linearity_holds
theorem homOverGroundFieldDual_holds : HomOverGroundFieldDual := P.auxiliary_property_holds xZH linearity_holds
theorem homOverClosureDual_holds : HomOverClosureDual := P.homOverClosureDual_holds₂ linearity_holds
theorem markingOfAbelianVariety_holds : MarkingOfAbelianVariety := P.marking₂ xZH
theorem period_holds : PeriodLatticeExistence := P.per
theorem leaves : Leaves := ⟨xIS1, conjugationAlongIsogenies_holds, averaging_holds, keyBound_holds, latticeTate_holds, primeProjectorOfAveraging_holds, latticeTorsionBound_holds, subgroupBound_holds, imageBound_holds, isogenyBound_holds,
  order_property_holds, numericalBounds_holds, complexityDegreeBound_holds, mumfordTateAlgebra_holds, projection_holds, smallHodgeAlgebra_holds, markingSum_holds, markingConjugate_holds, markingIsogeny_holds, zarhinTrick_holds⟩
theorem rest : Rest := ⟨lat_of leaves, numericalBounds_holds, subspaceCount_holds, basisChange_holds, compositumField_holds, frameExistence_holds, polarisation_holds, normalityOfFrameSystems_holds, homOverGroundFieldDual_holds, xUP, homOverClosureDual_holds,
  markingOfAbelianVariety_holds, restriction_holds, period_holds, torsionEndomorphismTransfer_holds, torsionPointsInKernel_holds, tateTorsionTransfer_holds, torsionSubgroupTransfer_holds, torsionCMTransfer_holds, torsionFixedPointOfPrimeGroup_holds⟩

theorem coleman : ColemanConjecture := coleman_of rest
theorem mumfordTate : MumfordTate := mumfordTate_of rest
theorem galois : Galois := galois_of rest
theorem occurs (g : ℕ) : AbelianTheorem.Occurs g fun _ => True :=
  let ⟨K, n, X, _, _, _, _, _, _, d, _⟩ := ThetaBound.varietiesExist g
  ⟨K, n, ⟨@CategoryTheory.Grp.mk _ _ _ X.X X.grp, X.proper, X.integral⟩, d, trivial⟩

end AbelianUniformBounds
