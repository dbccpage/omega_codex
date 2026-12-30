import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly.FreeGroupCharacters

namespace AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem freeQuotientIsSurfaceGroup_criterion : FreeQuotientIsSurfaceGroup p := by
  classical
  intro Φ _ _ _ _ _ _ Γ _ _ _ _ _ _ d x q β₀ hP hx hqc hqs hl hlev hex
  obtain ⟨r, hrR, hr0⟩ := hex
  have hb1 : β₀ 1 = 0 := by
    obtain ⟨β, hadd, -, haug, -⟩ := hlev ⊤ isOpen_univ le_top
    have h1 := hadd 1 q.ker.one_mem 1 q.ker.one_mem
    rw [one_mul] at h1
    have h2 : β 1 = 0 := by simpa using h1
    rw [← haug 1 q.ker.one_mem, h2, map_zero]
  have hrl : ∀ l : Φ → ℤ_[p], IsHom p ⊤ l → l r = 0 := fun l hl' => hl l hl' r hrR
  have hd : 2 ≤ d := by
    by_contra h
    have h1 := eq_one_of_hom_eq_zero_of_rank_le_one p (by omega) x hP hx r hrl
    exact hr0 (h1 ▸ hb1)
  obtain ⟨ε₁, ε₂, h1, h2⟩ := AbsoluteGrothendieck.DualityKoszulLatticeNorm.freeSystemCharactersExist_holds p Φ d x hP hx
  have hRc : IsClosed (q.ker : Set Φ) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage hqc
  have hε : ∀ i, ∀ r' ∈ q.ker, ε₁ i r' = 0 := fun i r' hr' =>
    AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.character_modP_eq_zero_of_padicHom_eq_zero p hx (fun l hl' => hl l hl' r' hr') (ε₁ i) ⟨(h1 i).1, (h1 i).2.1⟩
  obtain ⟨hcl, hdet⟩ := AbsoluteGrothendieck.DualityKoszulLatticeNorm.finiteLevelPoincareDuality_holds₂ p Φ d x q.ker β₀ ε₁ ε₂ hP hx inferInstance hRc h1 hε h2
    hlev r hrR hr0
  obtain ⟨g, α, β, hM⟩ := AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.oneRelator_is_surfaceGroup p Φ d x r ε₁ ε₂ hP hx hd h1 h2 hrl hdet
  obtain ⟨a, b, hg, hS⟩ := surface_presentation_descends_to_quotient p q hqc hqs hcl hM
  exact ⟨g, a, b, hg, hS⟩

end
end AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
