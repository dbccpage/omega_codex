import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierProductFamily.StablePartGalois

noncomputable section

open Classical

namespace PadicSections.G.FamilyProperty

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.CartierIterateStablePart PadicSections.G.StablePartMultiplication

theorem f_holds (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hDe2 : DerivationStatementTwo) (hPp : MultiplicationByIntegerProperty) (hKta : Kta) (hKtb : Ktb)
    (hKtc : Ktc) (hKtd : Ktd) (hKtf : Ktf) : PadicSections.G.CartierProductFamilyReduction.F := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm h T hT h8 hz C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hm1 hm2 U hU c a D hG hK
  obtain ⟨c1, c2, c3, c4, c5⟩ := PadicSections.G.GenericPrimePowerMultiple.fu hPp hKta hKtb hKtc hKtd hKtf p K k Ω hp hUm h T
    hT h8 hz C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hm1 hm2 U hU c a D hG hK
  have sp := fun {D : C₁.Dv × C₂.Dv} {t : TensorFunctionField C₁ C₂} (ht : t ∈ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) =>
    mem_stablePart_of_mem_span hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ D ht
  refine ⟨inf_le_left.trans c1, fun y hy => ?_, ?_, ?_, ?_⟩
  · exact congrArg (· ⊓ Submodule.span Ω (StableTensorDifferentials p Δ₁ Δ₂ D)) (c2 y hy)
  · intro f f' E hf hf' hE₁ hE₂ t ht
    rw [Submodule.mem_inf] at ht ⊢
    exact ⟨c3 f f' E hf hf' hE₁ hE₂ t ht.1, Submodule.subset_span
      (tmul_mul_mem_stablePart hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ D E f f' hE₁ hE₂ (sp ht.2))⟩
  · intro σ hσ t ht
    rw [Submodule.mem_inf] at ht ⊢
    exact ⟨c4 σ hσ t ht.1, Submodule.subset_span
      (tensorGalois_mem_stablePart hTn2 hDe2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ σ D (sp ht.2))⟩
  · intro t ht
    rw [Submodule.mem_inf] at ht ⊢
    exact ⟨c5 t ht.1, Submodule.subset_span (tensorCartier_mem_stablePart hTn2 hCa0 hp hUm h1 h2 Δ₁ Δ₂ D (sp ht.2))⟩

end PadicSections.G.FamilyProperty
