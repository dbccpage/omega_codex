import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.ProductAnnihilationStatements
set_option autoImplicit false
noncomputable section

namespace ArtinAllFieldsLemmas.LeftFactorAnnihilation

theorem mkInl_bij (Γ Γ' : Type) [Group Γ] [Group Γ'] :
    Function.Bijective ((QuotientGroup.mk' (MonoidHom.fst Γ Γ').ker).comp (MonoidHom.inl Γ Γ')) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro γ h
    have h2 := (QuotientGroup.eq_one_iff _).mp h
    exact MonoidHom.mem_ker.mp h2
  · intro x
    obtain ⟨⟨γ, γ'⟩, rfl⟩ := QuotientGroup.mk'_surjective _ x
    refine ⟨γ, ?_⟩
    show QuotientGroup.mk' _ (γ, (1 : Γ')) = QuotientGroup.mk' _ (γ, γ')
    rw [QuotientGroup.mk'_eq_mk']
    exact ⟨(1, γ'), MonoidHom.mem_ker.mpr rfl, by simp⟩

end ArtinAllFieldsLemmas.LeftFactorAnnihilation

open ArithmeticGroupCohomology in
theorem ArtinAllFieldsProofs.P3_11.cutPKillL_holds : ArtinAllFieldsProofs.P3_11.CutPKillL := by
  unfold ArtinAllFieldsProofs.P3_11.CutPKillL ArtinAllFieldsProofs.P3_11.PKillL
  intro hR hQ T T' 𝒢 𝒢' Γ Γ' δ δ' _ _ _ _ _ _ _ _ _ _ _ _ K K' ι ι' W₁ W₂ W₁₂ b a p q f t hW hb hk
  obtain ⟨J, i, r, h1, h2, h3, h4⟩ := hQ T T' 𝒢 𝒢' Γ Γ' δ δ' K K' ι ι' W₁ W₂ W₁₂ b a q hW
  exact hR T T' Γ _ J ((QuotientGroup.mk' (MonoidHom.fst Γ Γ').ker).comp (MonoidHom.inl Γ Γ'))
    (ArithmeticGroupCohomology.HochschildSerrePairMaps.cohomologyQuotientRep (MonoidHom.fst Γ Γ').ker (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')) q)
    (AutomorphicCohomology.coefficientModule a (AutomorphicCohomology.matRep W₁) ι) i r f t p (ArtinAllFieldsLemmas.LeftFactorAnnihilation.mkInl_bij Γ Γ')
    h1 h2 h3 (h4 f t hb) hk
