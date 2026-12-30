import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.RankinBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

section small
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {h : ℕ} (ψ : Fin h → Option B.Form)

theorem cc_eq (e₂ : ℝ) (z : W.Pt i) {s s' : ℝ} (e : B.P × ElementaryTermShape h × Fin 3) (h1 : (nm e.1 : ℝ) ≤ s)
    (h2 : (nm e.1 : ℝ) ≤ s') : cc W c i ψ e₂ s z e = cc W c i ψ e₂ s' z e := by
  obtain ⟨p, q, j⟩ := e
  simp only at h1 h2
  rcases q with k | u' | k | u' | x <;> simp [cc, ind, pc, h1, h2, not_lt.2 h1, not_lt.2 h2]

theorem test_ne {H : ℝ} {r : ℕ} {f : ℝ → ℂ} (hf : Test H r 1 f) {y : ℝ} (hy : f y ≠ 0) : -H ≤ y ∧ y ≤ H :=
  hf.2.1 (subset_tsupport _ hy)

theorem test_le {H : ℝ} {r : ℕ} {f : ℝ → ℂ} (hf : Test H r 1 f) (y : ℝ) : ‖f y‖ ≤ 1 := by
  have := hf.2.2 0 (Nat.zero_le _) y
  simpa using this

theorem lt_one_of_eta0_ne_zero {a : ℝ} (ha : (η₀ a : ℂ) ≠ 0) : a < 1 := by
  by_contra hge
  apply ha
  simp only [η₀]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

theorem norm_eta0_le_one (a : ℝ) : ‖(η₀ a : ℂ)‖ ≤ 1 := by
  simp only [η₀]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem norm_pc_le_two (big : Prop) (q : ElementaryTermShape h) (j : Fin 3) : ‖pc big q j‖ ≤ 2 := by
  rcases q with k | u' | k | u' | x <;> fin_cases j <;> simp [pc] <;> (try split_ifs) <;> (try simp) <;> norm_num

theorem ind_le (s : ℝ) (p : B.P) (q : ElementaryTermShape h) : ‖(ind s p q : ℂ)‖ ≤ 1 := by
  rcases q with k | q <;> simp [ind] <;> split_ifs <;> simp

theorem cc_le (e₂ s : ℝ) (z : W.Pt i) {Kd Kx : ℝ} (hKd : 0 ≤ Kd) (hφ : ∀ p, ‖W.φ p‖ ≤ Kd)
    (hψ : ∀ k p, ‖off W.S (dt B (ψ k)) p‖ ≤ Kd) (e : B.P × ElementaryTermShape h × Fin 3) (hl : ‖WeightExpansionGrouping.ell W c i e₂ z e.1‖ ≤ Kx)
    (hKx : 0 ≤ Kx) : ‖cc W c i ψ e₂ s z e‖ ≤ 2 * (Kd + Kx) ^ 2 := by
  obtain ⟨p, q, j⟩ := e
  have hst : ∀ k p', ‖st (off W.S (dt B (ψ k))) p'‖ ≤ Kd := fun k p' => by
    simp only [st, RCLike.norm_conj]; exact hψ k _
  have hbs : ‖bs W c i ψ e₂ z p q‖ ≤ (Kd + Kx) ^ 2 := by
    simp only at hl
    rcases q with k | u' | k | u' | x <;> simp only [bs, norm_mul]
    · nlinarith [hφ p, hst k (bar p), norm_nonneg (W.φ p), norm_nonneg (st (off W.S (dt B (ψ k))) (bar p))]
    · nlinarith [hφ p, norm_nonneg (W.φ p), norm_nonneg (WeightExpansionGrouping.ell W c i e₂ z p)]
    · nlinarith [hst k p, norm_nonneg (st (off W.S (dt B (ψ k))) p), norm_nonneg (WeightExpansionGrouping.ell W c i e₂ z p)]
    · nlinarith [hφ p, hφ (bar p), norm_nonneg (W.φ p), norm_nonneg (W.φ (bar p))]
    · nlinarith [hst x.1 p, hst x.2 (bar p), norm_nonneg (st (off W.S (dt B (ψ x.1))) p),
        norm_nonneg (st (off W.S (dt B (ψ x.2))) (bar p))]
  simp only [cc, norm_mul]
  have h1 := ind_le s p q
  have h2 := norm_pc_le_two (s < (nm p : ℝ)) q j
  have h3 : 0 ≤ (Kd + Kx) ^ 2 := sq_nonneg _
  calc ‖(ind s p q : ℂ)‖ * ‖bs W c i ψ e₂ z p q‖ * ‖pc (s < (nm p : ℝ)) q j‖
      ≤ 1 * (Kd + Kx) ^ 2 * 2 := by gcongr
    _ = _ := by ring
end small

end ArtinGaloisProofs.WeightFactorizationAssembly
