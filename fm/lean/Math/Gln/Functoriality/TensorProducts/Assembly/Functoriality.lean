import Gln.Functoriality.TensorProducts.Assembly.TensorAllRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt)
open CyclicBaseChange.C (CriticalStripHolomorphy)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsSubquotientLocalComponent SubquotientReceivesModule HasSubquotientSatakeParameter StdAt AtI famC InIndI HasDeterminantExponent MatchI ExtendsToCompletion FamPar tw)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter RealParameter₃ ComplexParameter₄)
theorem mainTensorC_of (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (B : Blocks) : AutomorphicRepresentation.TensorProductsTotallyComplex := ⟨LocalCorrespondence.llc_of_GA1 hG, fun a ε rec hL F _ _ _ hF =>
  tensorAll hG B hL F hF fun k _ σ =>
    have : IsTotallyComplex k := ⟨fun w => by
      have := IsTotallyComplex.isComplex ((infE σ).symm w)
      rw [← InfinitePlace.not_isReal_iff_isComplex] at this ⊢
      exact fun h => this ((InfinitePlace.isReal_comap_iff σ.symm).2 h)⟩
    CyclicBaseChange.I.tz k⟩
theorem mainTensor_of (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (B : Blocks) (Z : TowerPoleOrdersAllFields) : AutomorphicRepresentation.TensorProductsAdmissible := ⟨LocalCorrespondence.llc_of_GA1 hG, fun a ε rec hL F _ _ hF =>
  tensorAll hG B hL F hF fun k _ _ => Z k⟩
theorem functoriality2_of (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (B : Blocks) (Z : TowerPoleOrdersAllFields) : AutomorphicRepresentation.FunctorialityWithTensorProducts := ⟨AutomorphicRepresentation.functorialityOf hG, mainTensor_of hG B Z⟩
end FontaineMazurTheory
