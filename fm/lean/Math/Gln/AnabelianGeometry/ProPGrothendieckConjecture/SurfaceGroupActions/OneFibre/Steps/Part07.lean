import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open TensorProduct
theorem oneFibre_SF_holds : SubPadicFinitelyGenerated := by
  rintro p _ K F _ _ _ ⟨L, _, _, hL, ⟨i⟩⟩ hF
  let _ : Algebra K L := i.toAlgebra
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (L ⊗[K] F)
  let _ : Field ((L ⊗[K] F) ⧸ m) := Ideal.Quotient.field m
  have a := IntermediateField.fg_top_iff.1 hL
  have b := IntermediateField.fg_top_iff.1 hF
  have c : Algebra.EssFiniteType L ((L ⊗[K] F) ⧸ m) := Algebra.EssFiniteType.comp L (L ⊗[K] F) _
  exact ⟨(L ⊗[K] F) ⧸ m, inferInstance, inferInstance, IntermediateField.fg_top_iff.2 (Algebra.EssFiniteType.comp ℚ_[p] L _),
    ⟨(Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeRight : F →ₐ[K] L ⊗[K] F).toRingHom⟩⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
