import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.ProductAnnihilationStatements
set_option autoImplicit false
noncomputable section
open CategoryTheory

namespace ArtinAllFieldsLemmas.RightFactorAnnihilation

theorem kill_of_coef {T G : Type} [CommRing T] [Group G] (A : Rep T G) (n : ℕ) (f : T)
    (h : ∀ v : A.V, f • v = 0) (x : groupCohomology A n) : f • x = 0 := by
  induction x using groupCohomology_induction_on with
  | h z =>
    rw [← map_smul]
    have hz : f • z = 0 := by
      apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles A n)).1 inferInstance
      rw [map_smul, map_zero]
      funext g
      exact h _
    rw [hz, map_zero]

end ArtinAllFieldsLemmas.RightFactorAnnihilation

theorem ArtinAllFieldsProofs.P3_11.cutPKillR_holds : ArtinAllFieldsProofs.P3_11.CutPKillR := by
  unfold ArtinAllFieldsProofs.P3_11.CutPKillR
  intro hN
  unfold ArtinAllFieldsProofs.P3_11.NKillR at hN
  unfold ArtinAllFieldsProofs.P3_11.PKillR
  intro T T' 𝒢 𝒢' Γ Γ' δ δ' _ _ _ _ _ _ _ _ _ _ _ _ K K' ι ι' W₁ W₂ W₁₂ b a' p q f t h1 h2 h3
  exact ArtinAllFieldsLemmas.RightFactorAnnihilation.kill_of_coef _ p f
    (fun v => hN T T' 𝒢 𝒢' Γ Γ' δ δ' K K' ι ι' W₁ W₂ W₁₂ b a' q f t h1 h2 h3 v)
