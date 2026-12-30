import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

theorem exists_restrict_adjoin_range_of_normal {L F AA E : Type} [Field L] [Field F] [Algebra L F] [Field AA] [Algebra F AA]
    [Algebra L AA] [IsScalarTower L F AA] [Field E] [Algebra L E] [FiniteDimensional L E]
    [Normal L E] (ιa : E →ₐ[L] AA)
    (σ : adjoin F (Set.range ιa) ≃ₐ[F] adjoin F (Set.range ιa)) :
    ∃ τ : E ≃ₐ[L] E, ∀ e : E,
      ((σ ⟨ιa e, subset_adjoin F _ ⟨e, rfl⟩⟩ : adjoin F (Set.range ιa)) : AA) = ιa (τ e) := by
  let K : IntermediateField F AA := adjoin F (Set.range ιa)
  let inrMatrix : E →+* K := (ιa : E →+* AA).codRestrict K (fun e => subset_adjoin F _ ⟨e, rfl⟩)
  let ψR : E →+* AA := (K.val : K →+* AA).comp ((σ : K →+* K).comp inrMatrix)
  have hc : ∀ a : L, ψR (algebraMap L E a) = algebraMap L AA a := by
    intro a
    have h1 : inrMatrix (algebraMap L E a) = algebraMap F K (algebraMap L F a) := by
      apply Subtype.ext
      show ιa (algebraMap L E a) = algebraMap F AA (algebraMap L F a)
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply L F AA]
    show ((σ (inrMatrix (algebraMap L E a)) : K) : AA) = _
    rw [h1, AlgEquiv.commutes, IsScalarTower.algebraMap_apply L F AA]
    rfl
  let ψ : E →ₐ[L] AA := { ψR with commutes' := hc }
  let Kι : IntermediateField L AA := ιa.fieldRange
  let eK : E ≃ₐ[L] Kι := AlgEquiv.ofInjectiveField ιa
  have : Normal L Kι := Normal.of_algEquiv eK
  have hN := AlgHom.fieldRange_of_normal (E := Kι) (ψ.comp eK.symm.toAlgHom)
  have hmem : ∀ e, ψ e ∈ Kι := by
    intro e
    rw [← hN]
    exact ⟨eK e, by simp⟩
  let τ0 : E →ₐ[L] E := eK.symm.toAlgHom.comp (ψ.codRestrict Kι.toSubalgebra hmem)
  have hτ0 : ∀ e, ιa (τ0 e) = ψ e := by
    intro e
    have h1 : ((eK (τ0 e) : Kι) : AA) = ιa (τ0 e) := rfl
    rw [← h1]
    show ((eK (eK.symm _) : Kι) : AA) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  have hbij : Function.Bijective τ0 := Algebra.IsAlgebraic.algHom_bijective τ0
  refine ⟨AlgEquiv.ofBijective τ0 hbij, fun e => ?_⟩
  rw [AlgEquiv.ofBijective_apply, hτ0]
  rfl

end G
end PadicSections
