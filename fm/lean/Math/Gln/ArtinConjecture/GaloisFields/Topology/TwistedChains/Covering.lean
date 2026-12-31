import Gln.ArtinConjecture.GaloisFields.Statements.TwistedChains.TwistedLatticeIndependence
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedCoverSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble

theorem twistedCoverLabelOfIndependence_holds : ArtinGalois.TwistedCoverLabelling.TwistedCoverLabelOfIndependence := by
  intro hI hSF hLE hIT hFE hSm K _ _ N X Y o p b c e ch ch' L L' hΦ hpo hX hY hT hP hQ hU A _ d hcob hsp hinv
  obtain ⟨c₀, hc₀, hsm⟩ := hSm K N X Y o p b hΦ hpo hX hY hT hU
  obtain ⟨c₁, hc₁, hfe⟩ := hFE K N X o b hX hT
  obtain ⟨c₂, hc₂, hsf⟩ := hSF K N Y p hY
  have hN : (0 : ℝ) < 1 / (2 * (N : ℝ)) := lt_trans hQ.1 hQ.2.1
  set m : ℝ := min (min c₀ c₁) (min c₂ (1 / (2 * (N : ℝ)))) with hm
  have hm0 : 0 < m := lt_min (lt_min hc₀ hc₁) (lt_min hc₂ hN)
  have hs0 : 0 < m / 2 := by linarith
  have hsm' : m / 2 < m := by linarith
  have h0 : m / 2 < c₀ := lt_of_lt_of_le hsm' (le_trans (min_le_left _ _) (min_le_left _ _))
  have h1 : m / 2 < c₁ := lt_of_lt_of_le hsm' (le_trans (min_le_left _ _) (min_le_right _ _))
  have h2 : m / 2 < c₂ := lt_of_lt_of_le hsm' (le_trans (min_le_right _ _) (min_le_left _ _))
  have h3 : m / 2 < 1 / (2 * (N : ℝ)) := lt_of_lt_of_le hsm' (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨ch₁, L₁, hP₁⟩ := hfe (m / 2) hs0 h1
  obtain ⟨ch₁', hF', hS'⟩ := hsf (m / 2) hs0 h2
  obtain ⟨L₁', hL'⟩ := hLE K N Y hY
  have hQ₁ : Pkg Y p (m / 2) ch₁' L₁' := ⟨hs0, h3, hF', hS', hL'⟩
  have hinvY : ∀ γ t a, ∀ v ∈ Y.U, d (t.map (γ * ·)) (iK K N γ * a * v) = d t a := by
    intro γ t a v hv
    rw [hU] at hv
    exact hinv γ t a v hv
  have e1 := hI K N Y p (m / 2) e ch₁' ch' L₁' L' hY hQ₁ hQ A d hcob hsp hinvY
  have e2 := hsm (m / 2) (m / 2) ch₁ ch₁' L₁ L₁' h0 h0 hP₁ hQ₁ A d hcob hsp hinv
  have e3 := hIT K N X o b (m / 2) c ch₁ ch L₁ L hX hT hP₁ hP A d hcob hsp hinv
  exact e1.trans (e2.trans e3.symm)

end ArtinGaloisProofs.TwistedCoverSplit
