import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionLayer.Assembly
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.OpenSubgroupIndex
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.Restriction
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionLayer.ReductionIsGood

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_genus_of_finite_layer {k₁ L M : Type} [Field k₁] [IsAlgClosed k₁] [Field L] [Algebra k₁ L] [Field M]
    [Algebra L M] (N : IntermediateField L M) [FiniteDimensional L N] (hL : IsFunField k₁ L) :
    ∃ gN : ℤ, grdOneGen (k₁ := k₁) N gN := by
  let _ : Algebra k₁ N := (grdOneIota (k₁ := k₁) N).toAlgebra
  have : IsScalarTower k₁ L N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hN : IsFunField k₁ N :=
    ConstantExtensionFunctionField.funField (ka := k₁) (E := L) (E₁ := N) (c := k₁) (k := k₁) (L := N) hL
      (AlgHom.id k₁ N) (by
        rw [eq_top_iff]
        intro x _
        exact Algebra.subset_adjoin ⟨x, rfl⟩)
  obtain ⟨g, hg⟩ := exists_nat_isGenus hN
  exact ⟨g, hg⟩


theorem movesRingsOffDecompositionClosure_of_reductionIsGood (hK1b : DecompositionEqInertiaOffReductions) (hK2a : ReductionRestrictsToReduction) (hR1 : DecompositionImageCardLe)
    (hGood : LayerReductionIsGood) (hA0 : UnramifiedKernelOpenIndex) : MovesRingsOffDecompositionClosure := by
  refine movesRingsOffDecompositionClosure_of_transitivity hK1b hK2a hR1 galoisTransitiveOnValuationSubrings_holds hGood ?_
  intro hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfg S hC hG O hO hIn N hN
  obtain ⟨gN, hgN⟩ := exists_genus_of_finite_layer N hC.1
  rw [(hA0 hPic p l n g hp hl hpl k₁ L A hfg S hC hG O hO hIn N hN gN hgN).2]
  exact pow_ne_zero _ hl.ne_zero

theorem movesRingsOffDecompositionClosure_of_reduction_lemmas (hK1b : DecompositionEqInertiaOffReductions) (hK2a : ReductionRestrictsToReduction) (hR1 : DecompositionImageCardLe)
    (hA0 : UnramifiedKernelOpenIndex) : MovesRingsOffDecompositionClosure :=
  movesRingsOffDecompositionClosure_of_reductionIsGood hK1b hK2a hR1 layerReductionIsGood_holds hA0

end G
end PadicSections
