import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.SumOverSizes
set_option autoImplicit false
open MeasureTheory Complex Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NonemptyConfigurationTerms
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.HankelTransformContinuation ArtinGalois.A9

def Cfg : Prop := ∀ (B : Base) (c : Consts) (Y : Set (Option B.Form)) (p : ℂ[X]), 2 * A₁ B / ε₁ B + 1 ≤ c.A →
  IsFormClass₂ B c.R Y → Clears p Y (BoundedRankForms B c.R) → ∃ f₂ : ℝ, ∀ e₂ ≥ f₂, ∃ f₃ : ℝ, ∀ e₃ ≥ f₃, ∃ f₄ : ℝ, ∀ e₄ ≥ f₄,
  ∃ (r N₀ : ℕ) (σ' C : ℝ), 0 < σ' ∧ σ' ≤ c.y ∧ ∀ W : TowerWithFamilies B, N₀ ≤ W.N → W.Ax c → W.EventuallyWithUniformConstant fun i K =>
    ∀ vdm ψ η j, Adm W i Y p.natDegree r vdm ψ η j → ∀ (u u' : ℂ) (g : W.Pt i → ℂ), u.re = σ W → u'.re = σ W →
    |u.im| ≤ 3 * W.T i → |u'.im| ≤ 3 * W.T i → g ∈ W.Len i ((W.T i ^ e₃) ^ 4) → W.nrm i 2 g ≤ 1 →
    ∀ cf : List (Ptc B), cf ≠ [] → cf.length ≤ c.R → (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ' ∧ |ξ.2.im| ≤ 3 * W.H c i) →
    ‖W.mean i (fun z => g z * Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z * W.Γs i 0 cf z.1) (W.J cf)‖ ≤
      K * W.T i ^ C * W.X i ^ (σ' * ((cf.length : ℝ) / 5 + 1 / 10))

theorem of_cfg (hM : ArtinGalois.A6.Mass) (hC : Cfg) : ArtinGalois.A9.NonemptyConfigurationBound := by
  intro B c Y p hA hY hp
  obtain ⟨C', hC'⟩ := hM c
  obtain ⟨f₂, h2⟩ := hC B c Y p hA hY hp
  refine ⟨f₂, fun e₂ he₂ => ?_⟩
  obtain ⟨f₃, h3⟩ := h2 e₂ he₂
  refine ⟨f₃, fun e₃ he₃ => ?_⟩
  obtain ⟨f₄, h4⟩ := h3 e₃ he₃
  refine ⟨f₄, fun e₄ he₄ => ?_⟩
  obtain ⟨r, N₁, σ', C, hσ0, hσy, h5⟩ := h4 e₄ he₄
  refine ⟨r, max N₁ ⌈10 * (C' + C + 1) / (7 * σ')⌉₊, fun W hN hW => ?_⟩
  obtain ⟨K₂, T₂, hK₂, hT₂⟩ := h5 W (le_of_max_le_left hN) hW
  obtain ⟨K₁, T₁, hK₁, hT₁⟩ := hC' B W hW
  refine ⟨(c.R + 1) * (K₁ * K₂), max (max T₁ T₂) (Real.exp (1 / σ')), by positivity, fun i hTi => ?_⟩
  have hT1 : T₁ ≤ W.T i := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTi
  have hT2 : T₂ ≤ W.T i := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTi
  have hTe : Real.exp (1 / σ') ≤ W.T i := le_trans (le_max_right _ _) hTi
  have hTge : (2 : ℝ) ≤ W.T i := hW.T1 i
  have hι : W.ι i ≤ σ' := by
    have hlog : 1 / σ' ≤ Real.log (W.T i) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; exact hTe
    have hpos : 0 < 1 / σ' := by positivity
    simp only [TowerWithFamilies.ι, TowerWithFamilies.𝓛]
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hσ0] at hlog
    linarith
  refine ⟨σ', hι, hσy, fun vdm ψ η j hadm u u' g hu hu' hui hui' hg hgn => ?_⟩
  have hm := hT₁ i hT1 σ' hι (by linarith)
  have hcf := hT₂ i hT2 vdm ψ η j hadm u u' g hu hu' hui hui' hg hgn
  set Φ : List (Ptc B) → ℂ := fun cf => if cf = [] then 0 else
    W.mean i (fun z => g z * Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z * W.Γs i 0 cf z.1) (W.J cf) with hΦ
  have hb := nu_le W c i (fun π => (hW.a4.rank π).1) σ' K₁ C' hm Φ
    (fun m => if m = 0 then 0 else K₂ * W.T i ^ C * W.X i ^ (σ' * ((m : ℝ) / 5 + 1 / 10)))
    (fun m => by
      have hT0 : 0 ≤ W.T i := by linarith
      have hX0 : 0 ≤ W.X i := by simp only [TowerWithFamilies.X]; positivity
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg hK₂.le (Real.rpow_nonneg hT0 _)) (Real.rpow_nonneg hX0 _))
    (fun cf hR hcf' => by
      by_cases h0 : cf = []
      · subst h0; simp [hΦ]
      · have hl : cf.length ≠ 0 := fun h => h0 (List.length_eq_zero_iff.mp h)
        simp only [hΦ, if_neg h0, if_neg hl]
        exact hcf cf h0 hR hcf')
  refine hb.trans (le_of_eq_of_le ?_ (arith c.R W.N K₁ K₂ (W.T i) σ' C' C hK₁ hK₂ (by linarith) hσ0
    (le_trans (Nat.le_ceil _) (by exact_mod_cast le_of_max_le_right hN))))
  simp only [TowerWithFamilies.X]

end ArtinGaloisProofs.NonemptyConfigurationTerms
