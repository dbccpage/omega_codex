import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.WeierstrassPreparation

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter

noncomputable section

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

def twistedSeries (lam : F) (m : F → F) (φ : MvPowerSeries (Fin 1) F) : MvPowerSeries (Fin 1) F :=
  fun t => lam ^ (t 0) * m (coeff t φ)

theorem coeff_twF (lam : F) (m : F → F) (φ : MvPowerSeries (Fin 1) F) (t : Fin 1 →₀ ℕ) :
    coeff t (twistedSeries lam m φ) = lam ^ (t 0) * m (coeff t φ) := rfl

theorem weierstrass_degree_of_coeff_norm_eq {φ ψ : MvPowerSeries (Fin 1) F} (h : ∀ t, ‖coeff t ψ‖ = ‖coeff t φ‖)
    (hφ : φ ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) :
    ψ ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) ∧
      polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) ψ = polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) φ ∧
      ∀ n, hasWeierstrassDegree φ n → hasWeierstrassDegree ψ n := by
  have hT : ψ ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := by
    have hφ' : MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) φ := hφ
    show MvPowerSeries.IsRestricted _ ψ
    rw [isRestricted_one_iff_tendsto_norm_coeff] at hφ' ⊢
    simpa only [h] using hφ'
  have hg : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) ψ = polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) φ := by
    unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
    simp only [h]
  refine ⟨hT, hg, fun n hn => ⟨fun h0 => hn.1 ?_, ?_, fun t ht => ?_⟩⟩
  · refine MvPowerSeries.ext fun t => ?_
    have := h t; rw [h0, map_zero, norm_zero] at this
    rw [map_zero]; exact norm_eq_zero.mp this.symm
  · rw [h, hg]; exact hn.2.1
  · rw [h, hg]; exact hn.2.2 t ht

theorem twF_norm {lam : F} (hlam : ‖lam‖ = 1) {m : F → F} (hm : ∀ x, ‖m x‖ = ‖x‖)
    (φ : MvPowerSeries (Fin 1) F) (t : Fin 1 →₀ ℕ) :
    ‖coeff t (twistedSeries lam m φ)‖ = ‖coeff t φ‖ := by
  rw [coeff_twF, norm_mul, norm_pow, hlam, one_pow, one_mul, hm]

theorem twistedSeries_mul (lam : F) (m : F →+* F) (φ ψ : MvPowerSeries (Fin 1) F) :
    twistedSeries lam m (φ * ψ) = twistedSeries lam m φ * twistedSeries lam m ψ := by
  refine MvPowerSeries.ext fun t => ?_
  rw [coeff_twF, coeff_mul, coeff_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [coeff_twF, coeff_twF, map_mul, ← fin_one_add_eq_of_mem_antidiagonal t x hx, pow_add]
  ring

theorem coeff_C_mul_oneVar (c : F) (φ : MvPowerSeries (Fin 1) F) (t : Fin 1 →₀ ℕ) :
    coeff t (MvPowerSeries.C c * φ) = c * coeff t φ := MvPowerSeries.coeff_C_mul t φ c

theorem lam_twF [CompleteSpace F] {lam : F} (hlam : ‖lam‖ = 1) (m : F →+* F)
    (hm : ∀ x, ‖m x‖ = ‖x‖) {G : MvPowerSeries (Fin 1) F}
    (hG : G ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (hG0 : G ≠ 0) :
    weierstrassUnitRatio (twistedSeries lam m G) = lam * m (weierstrassUnitRatio G) := by
  have hlam0 : lam ≠ 0 := by intro h; rw [h, norm_zero] at hlam; exact zero_ne_one hlam
  obtain ⟨N, hN⟩ := hasWeierstrassDegree_exists hG hG0
  obtain ⟨P, w, hP, hw, hw0, hGPw⟩ := exists_isWeierstrassPreparation hG hN
  set c : F := lam ^ N with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ hlam0
  have hcn : ‖c‖ = 1 := by rw [hc, norm_pow, hlam, one_pow]
  have hcin : ‖c⁻¹‖ = 1 := by rw [norm_inv, hcn, inv_one]
  set P' := MvPowerSeries.C c⁻¹ * twistedSeries lam m P with hP'
  set w' := MvPowerSeries.C c * twistedSeries lam m w with hw'
  have hsplit : twistedSeries lam m G = P' * w' := by
    rw [hGPw, twistedSeries_mul, hP', hw']
    have : (MvPowerSeries.C c⁻¹ * MvPowerSeries.C c : MvPowerSeries (Fin 1) F) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    calc twistedSeries lam m P * twistedSeries lam m w
        = (MvPowerSeries.C c⁻¹ * MvPowerSeries.C c) * (twistedSeries lam m P * twistedSeries lam m w) := by
          rw [this, one_mul]
      _ = _ := by ring
  have hP'n : ∀ t, ‖coeff t P'‖ = ‖coeff t P‖ := fun t => by
    rw [hP', coeff_C_mul_oneVar, norm_mul, hcin, one_mul, twF_norm hlam (fun x => hm x)]
  have hw'n : ∀ t, ‖coeff t w'‖ = ‖coeff t w‖ := fun t => by
    rw [hw', coeff_C_mul_oneVar, norm_mul, hcn, one_mul, twF_norm hlam (fun x => hm x)]
  have hdist : IsDistinguishedPolynomial P' N := by
    refine ⟨(weierstrass_degree_of_coeff_norm_eq hP'n hP.1).1, ?_, fun t ht => ?_, fun t => by rw [hP'n]; exact hP.2.2.2 t⟩
    · rw [hP', coeff_C_mul_oneVar, coeff_twF, hP.2.1, m.map_one, mul_one, Finsupp.single_eq_same,
        ← hc, inv_mul_cancel₀ hc0]
    · rw [hP', coeff_C_mul_oneVar, coeff_twF, hP.2.2.1 t ht, m.map_zero, mul_zero, mul_zero]
  have hwe := weierstrass_degree_of_coeff_norm_eq hw'n hw
  have hprep : isWeierstrassPreparation (twistedSeries lam m G) P' w' N := ⟨hdist, hwe.1, hwe.2.2 0 hw0, hsplit⟩
  rw [weierstrassUnitRatio_eq_of_isWeierstrassPreparation hprep, weierstrassUnitRatio_eq_of_isWeierstrassPreparation ⟨hP, hw, hw0, hGPw⟩, linearConstCoeffRatio, linearConstCoeffRatio, hw',
    coeff_C_mul_oneVar, coeff_C_mul_oneVar, coeff_twF, coeff_twF, map_div₀]
  have hw00 := coeff_zero_ne_zero_of_hasWeierstrassDegree_zero hw hw0
  have hm0 : m (coeff 0 w) ≠ 0 := by
    intro h; apply hw00; rw [← norm_eq_zero, ← hm, h, norm_zero]
  simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply, pow_zero, pow_one, one_mul]
  field_simp

theorem norm_weierstrassUnitRatio_sub_le [CompleteSpace F] {G₁ G₂ : MvPowerSeries (Fin 1) F}
    (hG₁ : G₁ ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ))) (hG₂ : G₂ ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)))
    (h₁0 : G₁ ≠ 0) {ε : ℝ} (hε : ε < 1)
    (h : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (G₂ - G₁) ≤ ε * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G₁) :
    ‖weierstrassUnitRatio G₂ - weierstrassUnitRatio G₁‖ ≤ ε := by
  have hrh : ∀ i : Fin 1, (0 : ℝ) < (fun _ : Fin 1 => (1 : ℝ)) i := fun _ => one_pos
  set g₁ := polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G₁ with hg₁
  have hg₁pos : 0 < g₁ := polyradiusGaussNorm_pos hrh hG₁ h₁0
  set e := G₂ - G₁ with he
  have heT : e ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := sub_mem hG₂ hG₁
  have hel : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) e < g₁ := by
    calc _ ≤ ε * g₁ := h
      _ < 1 * g₁ := mul_lt_mul_of_pos_right hε hg₁pos
      _ = g₁ := one_mul _
  have hε0 : 0 ≤ ε := by
    by_contra hneg; push Not at hneg
    have := (polyradiusGaussNorm_nonneg (fun _ : Fin 1 => (1 : ℝ)) e).trans h
    have : ε * g₁ < 0 := mul_neg_of_neg_of_pos hneg hg₁pos
    linarith
  obtain ⟨N, hN⟩ := hasWeierstrassDegree_exists hG₁ h₁0
  have hG₂eq : G₂ = G₁ + e := by rw [he]; ring
  have hcoef : ∀ t, ‖coeff t e‖ < g₁ := fun t => lt_of_le_of_lt (norm_coeff_le_polyradiusGaussNorm_one heT t) hel
  have hg₂ : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) G₂ = g₁ := by
    apply le_antisymm
    · rw [hG₂eq]
      exact (polyradiusGaussNorm_add_le_max hrh hG₁ heT).trans (max_le le_rfl hel.le)
    · have h1 : G₁ = G₂ - e := by rw [he]; ring
      have h2 := polyradiusGaussNorm_add_le_max hrh hG₂ (neg_mem heT)
      rw [← sub_eq_add_neg, ← h1] at h2
      have hne : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (-e) = polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) e :=
        (weierstrass_degree_of_coeff_norm_eq (fun t => by rw [map_neg, norm_neg]) heT).2.1
      rw [hne] at h2
      rcases le_max_iff.mp h2 with h3 | h3
      · exact h3
      · exact absurd h3 (not_le.mpr hel)
  have hN₂ : hasWeierstrassDegree G₂ N := by
    have hne : ‖coeff (Finsupp.single 0 N) e‖ ≠ ‖coeff (Finsupp.single 0 N) G₁‖ := by
      rw [hN.2.1]; exact ne_of_lt (hcoef _)
    refine ⟨fun h0 => ?_, ?_, fun t ht => ?_⟩
    · rw [h0, polyradiusGaussNorm_one_zero] at hg₂; linarith
    · rw [hg₂, hG₂eq, map_add, add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne,
        hN.2.1, max_eq_right (hcoef _).le]
    · rw [hg₂, hG₂eq, map_add]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hN.2.2 t ht) (hcoef t))
  obtain ⟨P₁, w₁, hP₁, hw₁, hw₁0, hGw₁⟩ := exists_isWeierstrassPreparation hG₁ hN
  obtain ⟨P₂, w₂, hP₂, hw₂, hw₂0, hGw₂⟩ := exists_isWeierstrassPreparation hG₂ hN₂
  obtain ⟨a₁, ha₁, haw₁⟩ := exists_inverse_of_hasWeierstrassDegree_zero hw₁ hw₁0
  have hgw₁ : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) w₁ = g₁ := by
    rw [hg₁, hGw₁, polyradiusGaussNorm_mul hrh hP₁.1 hw₁, dist_gauss hP₁, one_mul]
  have hga₁ : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) a₁ * g₁ = 1 := by
    rw [← hgw₁, ← polyradiusGaussNorm_mul hrh ha₁ hw₁, haw₁]
    have := polyradiusGaussNorm_C (fun _ : Fin 1 => (1 : ℝ)) (1 : F)
    rw [map_one, norm_one] at this; exact this
  obtain ⟨q, hq, r, hr, hrN, hdiv⟩ := tateAlgebra_weierstrass_division hP₂.1 (hasWeierstrassDegree_of_isDistinguishedSeries hP₂) (mul_mem heT ha₁)
  have hid := polyradiusGaussNorm_mul_add_eq_max hP₂.1 (hasWeierstrassDegree_of_isDistinguishedSeries hP₂) hq hr hrN
  rw [← hdiv, polyradiusGaussNorm_mul hrh heT ha₁, dist_gauss hP₂, mul_one] at hid
  have hqle : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) q ≤ ε := by
    have h1 : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) q ≤
        polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) e * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) a₁ :=
      (le_max_left (α := ℝ) _ _).trans hid.ge
    have h2 : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) e * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) a₁ ≤ ε := by
      have ha0 : 0 ≤ polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) a₁ := polyradiusGaussNorm_nonneg _ _
      calc _ ≤ ε * g₁ * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) a₁ := mul_le_mul_of_nonneg_right h ha0
        _ = ε * (polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) a₁ * g₁) := by ring
        _ = ε := by rw [hga₁, mul_one]
    exact h1.trans h2
  have hkey : (w₂ * a₁ - 1 - q) * P₂ + (P₂ - P₁ - r) = 0 := by
    have h1 : P₂ * w₂ * a₁ = P₁ + e * a₁ := by
      rw [← hGw₂, hG₂eq, hGw₁, add_mul, mul_assoc P₁, mul_comm w₁ a₁, haw₁, mul_one]
    have h2 : P₂ * w₂ * a₁ = P₁ + (q * P₂ + r) := by rw [h1, hdiv]
    linear_combination h2
  have hdT : P₂ - P₁ - r ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) := sub_mem (sub_mem hP₂.1 hP₁.1) hr
  have hdN : ∀ t : Fin 1 →₀ ℕ, N ≤ t 0 → coeff t (P₂ - P₁ - r) = 0 := by
    intro t ht
    rw [map_sub, map_sub, hrN t ht, sub_zero]
    rcases eq_or_lt_of_le ht with h | h
    · rw [finsupp_fin_one_eq_single₃ t, ← h, hP₁.2.1, hP₂.2.1, sub_self]
    · rw [hP₁.2.2.1 t h, hP₂.2.2.1 t h, sub_self]
  have hvT : w₂ * a₁ - 1 - q ∈ polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) :=
    sub_mem (sub_mem (mul_mem hw₂ ha₁) (one_mem _)) hq
  have hid2 := polyradiusGaussNorm_mul_add_eq_max hP₂.1 (hasWeierstrassDegree_of_isDistinguishedSeries hP₂) hvT hdT hdN
  rw [hkey, polyradiusGaussNorm_one_zero, dist_gauss hP₂, mul_one] at hid2
  have hv0 : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (w₂ * a₁ - 1 - q) = 0 :=
    le_antisymm ((le_max_left (α := ℝ) _ _).trans hid2.ge) (polyradiusGaussNorm_nonneg _ _)
  have hv : w₂ * a₁ = 1 + q := by
    have := (polyradiusGaussNorm_eq_zero_iff hrh hvT).mp hv0
    linear_combination this
  have hw₂eq : w₂ = w₁ * (1 + q) := by
    calc w₂ = w₂ * (a₁ * w₁) := by rw [haw₁, mul_one]
      _ = w₁ * (w₂ * a₁) := by ring
      _ = w₁ * (1 + q) := by rw [hv]
  have hq0 : ‖coeff (0 : Fin 1 →₀ ℕ) q‖ < 1 := lt_of_le_of_lt ((norm_coeff_le_polyradiusGaussNorm_one hq 0).trans hqle) hε
  have h1q0 : ‖coeff (0 : Fin 1 →₀ ℕ) (1 + q)‖ = 1 := by
    rw [map_add, coeff_zero_eq_constantCoeff, map_one, ← coeff_zero_eq_constantCoeff]
    have hne : ‖coeff (0 : Fin 1 →₀ ℕ) q‖ ≠ ‖(1 : F)‖ := by rw [norm_one]; exact ne_of_lt hq0
    rw [add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one,
      max_eq_right hq0.le]
  have h1q0' : coeff (0 : Fin 1 →₀ ℕ) (1 + q) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1q0; exact zero_ne_one h1q0
  rw [weierstrassUnitRatio_eq_of_isWeierstrassPreparation ⟨hP₂, hw₂, hw₂0, hGw₂⟩, weierstrassUnitRatio_eq_of_isWeierstrassPreparation ⟨hP₁, hw₁, hw₁0, hGw₁⟩, hw₂eq,
    linearConstCoeffRatio_mul (coeff_zero_ne_zero_of_hasWeierstrassDegree_zero hw₁ hw₁0) h1q0', add_sub_cancel_left, linearConstCoeffRatio, norm_div, h1q0,
    div_one, map_add]
  have h1 : coeff (Finsupp.single (0 : Fin 1) 1) (1 : MvPowerSeries (Fin 1) F) = 0 := by
    rw [coeff_one, if_neg]; intro h; have := congrArg (fun t : Fin 1 →₀ ℕ => t 0) h; simp at this
  rw [h1, zero_add]
  exact (norm_coeff_le_polyradiusGaussNorm_one hq _).trans hqle

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
