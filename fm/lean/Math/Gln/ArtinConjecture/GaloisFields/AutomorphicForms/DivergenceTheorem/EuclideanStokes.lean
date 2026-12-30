import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DivergenceTheorem.Rays
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z Filter Topology Set
open scoped ContDiff Classical
noncomputable section
namespace ArtinGaloisProofs.z6div
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
section bounds2
variable {n : ℕ} (bt : X.H → X.H [⋀^Fin n]→L[ℝ] ℂ) {C : Set X.H} (hC : IsCompact C)
  (hCc : C ⊆ X.cone) (hΦ : Nonempty X.Φ)
  (hsupp : ∀ x ∈ X.cone, bt x ≠ 0 → x ∈ RaysOver X C) (c : ℝ)
  (hdec : ∀ x ∈ C, ∀ r : ℝ, 0 < r → ‖bt (r • x)‖ * r ^ n ≤ c * min r r⁻¹ ∧
    ‖fderiv ℝ bt (r • x)‖ * r ^ (n + 1) ≤ c * min r r⁻¹)
include hC hCc hΦ hsupp hdec

theorem bdO (R : ℝ) (hR : 0 < R) : ∃ k : ℝ, 0 ≤ k ∧ ∀ y : X.H, y ≠ 0 →
    ‖om' X bt y‖ * kap X R y ≤ k * G n ‖y‖ := by
  obtain ⟨m1, m2, hm1, hm2, hb⟩ := exists_norm_bounds_of_isCompact X hC hCc hΦ
  obtain ⟨E, hE⟩ := hC.exists_bound_of_continuousOn ((contDiffOn_ell X).continuousOn.mono hCc)
  set d : ℝ := ((N * X.Φ.card : ℕ) : ℝ)
  have hd := d_pos X hΦ
  set ρ := Real.exp ((2 * R + E) / d)
  set A := m2 ^ (n + 1) * max m1⁻¹ m2
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg hm2.le _) ((inv_nonneg.2 hm1.le).trans (le_max_left _ _))
  refine ⟨max c 0 * ρ * A, mul_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) hA, fun y hy0 => ?_⟩
  have hG := G_nonneg n (norm_nonneg y)
  have hk0 : 0 ≤ max c 0 * ρ * A := mul_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) hA
  by_cases hy : y ∈ RaysOver X C
  · obtain ⟨r, hr, x₀, hx₀, rfl⟩ := hy
    have hyc := sc_sub X hCc ⟨r, hr, x₀, hx₀, rfl⟩
    by_cases hk : kap X R (r • x₀) = 0
    · rw [hk, mul_zero]; exact mul_nonneg hk0 hG
    have hrρ : r ≤ ρ := by
      have hchi : chi (ell X (r • x₀) / R) ≠ 0 := by simpa [kap, hyc] using hk
      have h4 : (ell X (r • x₀) / R) ^ 2 < 4 := by
        by_contra h; exact hchi (chi_zero (not_lt.1 h))
      have h5 : ell X (r • x₀) / R < 2 := by nlinarith
      rw [div_lt_iff₀ hR, ell_smul X hr (hCc hx₀)] at h5
      have hEx : -E ≤ ell X x₀ := by
        have := hE x₀ hx₀; rw [Real.norm_eq_abs] at this; linarith [neg_abs_le (ell X x₀)]
      have h6 : Real.log r < (2 * R + E) / d := by
        rw [lt_div_iff₀ hd]; nlinarith
      calc r = Real.exp (Real.log r) := (Real.exp_log hr).symm
        _ ≤ ρ := Real.exp_le_exp.2 h6.le
    rw [(ev_cone X bt hyc).self_of_nhds]
    have h1 := (hdec x₀ hx₀ r hr).1
    have hrn : 0 < r ^ n := pow_pos hr _
    have hmn : 0 ≤ min r r⁻¹ := le_min hr.le (inv_nonneg.2 hr.le)
    have h2 : ‖bt (r • x₀)‖ ≤ max c 0 * ((r ^ n)⁻¹ * min r r⁻¹) := by
      rw [← le_div_iff₀ hrn] at h1
      refine h1.trans ?_
      rw [div_eq_mul_inv, mul_comm (r ^ n)⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hmn (inv_nonneg.2 hrn.le))
    calc ‖bt (r • x₀)‖ * kap X R (r • x₀) ≤ ‖bt (r • x₀)‖ * 1 :=
          mul_le_mul_of_nonneg_left (kap_le_one X R _) (norm_nonneg _)
      _ ≤ max c 0 * ((r ^ n)⁻¹ * min r r⁻¹) := by rw [mul_one]; exact h2
      _ = max c 0 * r * ((r ^ (n + 1))⁻¹ * min r r⁻¹) := by rw [pow_succ]; field_simp
      _ ≤ max c 0 * ρ * (A * G n (r * ‖x₀‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrρ (le_max_right _ _))
            (cmp n hr hm1 (hb x₀ hx₀).1 (hb x₀ hx₀).2)
            (mul_nonneg (inv_nonneg.2 (pow_pos hr _).le) hmn)
            (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]; ring
  · rw [om_eq_zero_of_notMem_raysOver X bt hC hCc hΦ hsupp hy0 hy, norm_zero, zero_mul]
    exact mul_nonneg hk0 hG

end bounds2

theorem finrank_H {n : ℕ} (o : Fin (n + 1) ≃ X.ι) : Module.finrank ℝ X.H = n + 1 := by
  rw [(ArtinGaloisProofs.z6quo.entryCoordinatesEquiv X).finrank_eq, Module.finrank_fintype_fun_eq_card, ← Fintype.card_congr o, Fintype.card_fin]

theorem kap_meas (R : ℝ) : Measurable (kap X R) := by
  unfold kap
  refine Measurable.ite (ArtinGaloisProofs.z6quo.cone_meas X) ?_ measurable_const
  exact contDiff_chi₂.continuous.measurable.comp ((Real.measurable_log.comp (contDiff_dete₂ X).continuous.measurable).div_const R)

theorem ae_ne0 {n : ℕ} (o : Fin (n + 1) ≃ X.ι) : ∀ᵐ y : X.H, y ≠ 0 := by
  have : Nontrivial X.H := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_H X o]; omega)
  have : (volume : Measure X.H).IsAddHaarMeasure := ArtinGaloisProofs.z6quo.haarH X
  have : (𝓝[≠] (0 : X.H)).NeBot := inferInstance
  have : NullSingletonClass (volume : Measure X.H) := Measure.IsAddHaarMeasure.nullSingletonClass volume
  rw [ae_iff]
  simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
  exact measure_singleton 0


theorem pt_fg {n : ℕ} (bt : X.H → X.H [⋀^Fin n]→L[ℝ] ℂ) {k2 : ℝ}
    (hk2 : ∀ R : ℝ, 0 < R → ∀ y : X.H, y ≠ 0 → ‖om' X bt y‖ * ‖fderiv ℝ (kap X R) y‖ ≤ k2 / R * G n ‖y‖)
    {R : ℝ} (hR : 0 < R) (w : Fin n → X.H) (u : X.H) {y : X.H} (hy : y ≠ 0) :
    ‖om' X bt y w * fderiv ℝ (fun x => (kap X R x : ℂ)) y u‖ ≤ k2 / R * (∏ j, ‖w j‖) * ‖u‖ * G n ‖y‖ := by
  set W := ∏ j, ‖w j‖
  have hW : 0 ≤ W := Finset.prod_nonneg fun j _ => norm_nonneg _
  by_cases hz : om' X bt y w = 0
  · rw [hz, zero_mul, norm_zero]
    have h := hk2 R hR y hy
    have : 0 ≤ k2 / R * G n ‖y‖ := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans h
    have hG := G_nonneg n (norm_nonneg y)
    nlinarith [mul_nonneg (mul_nonneg this hW) (norm_nonneg u)]
  have hyc : y ∈ X.cone := by
    by_contra hc
    exact hz (by simp [om', hc])
  have hkd : HasFDerivAt (fun x => (kap X R x : ℂ))
      (Complex.ofRealCLM.comp (deriv chi (ell X y / R) • (R⁻¹ • fderiv ℝ (ell X) y))) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y (kap_hasFDeriv X hyc)
  rw [hkd.fderiv, norm_mul]
  have e2 : (Complex.ofRealCLM.comp (deriv chi (ell X y / R) • (R⁻¹ • fderiv ℝ (ell X) y))) u =
      ((fderiv ℝ (kap X R) y u : ℝ) : ℂ) := by
    rw [(kap_hasFDeriv X hyc).fderiv]; rfl
  rw [e2, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖om' X bt y w‖ ≤ ‖om' X bt y‖ * W := (om' X bt y).le_opNorm w
  have h2 : |fderiv ℝ (kap X R) y u| ≤ ‖fderiv ℝ (kap X R) y‖ * ‖u‖ := by
    rw [← Real.norm_eq_abs]; exact (fderiv ℝ (kap X R) y).le_opNorm u
  have h3 := hk2 R hR y hy
  calc ‖om' X bt y w‖ * |fderiv ℝ (kap X R) y u| ≤ (‖om' X bt y‖ * W) * (‖fderiv ℝ (kap X R) y‖ * ‖u‖) :=
        mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (norm_nonneg _) hW)
    _ = (‖om' X bt y‖ * ‖fderiv ℝ (kap X R) y‖) * W * ‖u‖ := by ring
    _ ≤ (k2 / R * G n ‖y‖) * W * ‖u‖ := by gcongr
    _ = _ := by ring

section main
variable {n : ℕ} (o : Fin (n + 1) ≃ X.ι) (bt : X.H → X.H [⋀^Fin n]→L[ℝ] ℂ) {C : Set X.H} (hC : IsCompact C)
  (hCc : C ⊆ X.cone) (hbt : ContDiffOn ℝ ∞ bt X.cone)
  (hsupp : ∀ x ∈ X.cone, bt x ≠ 0 → x ∈ RaysOver X C) (c : ℝ)
  (hdec : ∀ x ∈ C, ∀ r : ℝ, 0 < r → ‖bt (r • x)‖ * r ^ n ≤ c * min r r⁻¹ ∧
    ‖fderiv ℝ bt (r • x)‖ * r ^ (n + 1) ≤ c * min r r⁻¹)
include o hC hCc hbt hsupp hdec

theorem pt_f {k1 : ℝ} (hk1 : ∀ y : X.H, y ≠ 0 → ‖fderiv ℝ (om' X bt) y‖ ≤ k1 * G n ‖y‖)
    (w : Fin n → X.H) (u : X.H) {y : X.H} (hy : y ≠ 0) :
    ‖fderiv ℝ (fun x => om' X bt x w) y u‖ ≤ k1 * ‖u‖ * (∏ j, ‖w j‖) * G n ‖y‖ := by
  have hΦ : Nonempty X.Φ := ⟨(o 0).1⟩
  rw [fderiv_continuousAlternatingMap_apply_const_apply (differentiableAt_om X bt hC hCc hΦ hbt hsupp hy)]
  have hW : 0 ≤ ∏ j, ‖w j‖ := Finset.prod_nonneg fun j _ => norm_nonneg _
  calc ‖fderiv ℝ (om' X bt) y u w‖ ≤ ‖fderiv ℝ (om' X bt) y‖ * ‖u‖ * ∏ j, ‖w j‖ :=
        ((fderiv ℝ (om' X bt) y u).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right ((fderiv ℝ (om' X bt) y).le_opNorm u) hW)
    _ ≤ k1 * G n ‖y‖ * ‖u‖ * ∏ j, ‖w j‖ := by gcongr; exact hk1 y hy
    _ = _ := by ring

theorem ibp (R : ℝ) (hR : 0 < R) (w : Fin n → X.H) (u : X.H) :
    Integrable (fun y => fderiv ℝ (fun x => om' X bt x w) y u * (kap X R y : ℂ)) ∧
    Integrable (fun y => om' X bt y w * fderiv ℝ (fun x => (kap X R x : ℂ)) y u) ∧
    ∫ y, om' X bt y w * fderiv ℝ (fun x => (kap X R x : ℂ)) y u =
      -∫ y, fderiv ℝ (fun x => om' X bt x w) y u * (kap X R y : ℂ) := by
  have hΦ : Nonempty X.Φ := ⟨(o 0).1⟩
  have hne := ae_ne0 X o
  obtain ⟨k1, hk10, hk1⟩ := bdF X bt hC hCc hΦ hsupp c hdec
  obtain ⟨k2, hk20, hk2⟩ := bdK X bt hC hCc hΦ hsupp c hdec
  obtain ⟨k3, hk30, hk3⟩ := bdO X bt hC hCc hΦ hsupp c hdec R hR
  have hGi := G_int X n (finrank_H X o)
  set W := ∏ j, ‖w j‖
  have hW : 0 ≤ W := Finset.prod_nonneg fun j _ => norm_nonneg _
  have hdf : ∀ y : X.H, y ≠ 0 → DifferentiableAt ℝ (fun x => om' X bt x w) y := fun y hy =>
    (differentiableAt_om X bt hC hCc hΦ hbt hsupp hy).continuousAlternatingMap_apply_const w
  have hkd : ∀ y ∈ X.cone, HasFDerivAt (fun x => (kap X R x : ℂ))
      (Complex.ofRealCLM.comp (deriv chi (ell X y / R) • (R⁻¹ • fderiv ℝ (ell X) y))) y := fun y hy =>
    Complex.ofRealCLM.hasFDerivAt.comp y (kap_hasFDeriv X hy)
  have hk0 : (fun x => (kap X R x : ℂ)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [kap_zero_near X hΦ hR] with y hy
    simp [hy]
  have hmf : Measurable (fun y => om' X bt y w) := by
    refine measurable_of_continuousOn_compl_singleton 0 fun y hy => ?_
    exact (hdf y hy).continuousAt.continuousWithinAt
  have hI1 : Integrable (fun y => fderiv ℝ (fun x => om' X bt x w) y u * (kap X R y : ℂ)) := by
    refine Integrable.mono' ((hGi.const_mul (k1 * ‖u‖ * W))) ?_ ?_
    · exact ((measurable_fderiv_apply_const ℝ _ u).mul (Complex.measurable_ofReal.comp (kap_meas X R))).aestronglyMeasurable
    · filter_upwards [hne] with y hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kap_nonneg X R y)]
      calc ‖fderiv ℝ (fun x => om' X bt x w) y u‖ * kap X R y ≤ ‖fderiv ℝ (fun x => om' X bt x w) y u‖ * 1 :=
            mul_le_mul_of_nonneg_left (kap_le_one X R y) (norm_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact pt_f X o bt hC hCc hbt hsupp c hdec hk1 w u hy
  have hI2 : Integrable (fun y => om' X bt y w * fderiv ℝ (fun x => (kap X R x : ℂ)) y u) := by
    refine Integrable.mono' ((hGi.const_mul (k2 / R * W * ‖u‖))) ?_ ?_
    · exact (hmf.mul (measurable_fderiv_apply_const ℝ _ u)).aestronglyMeasurable
    · filter_upwards [hne] with y hy
      exact pt_fg X bt hk2 hR w u hy
  have hI3 : Integrable (fun y => om' X bt y w * (kap X R y : ℂ)) := by
    refine Integrable.mono' ((hGi.const_mul (k3 * W))) ?_ ?_
    · exact (hmf.mul (Complex.measurable_ofReal.comp (kap_meas X R))).aestronglyMeasurable
    · filter_upwards [hne] with y hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kap_nonneg X R y)]
      have h1 : ‖om' X bt y w‖ ≤ ‖om' X bt y‖ * W := (om' X bt y).le_opNorm w
      calc ‖om' X bt y w‖ * kap X R y ≤ ‖om' X bt y‖ * W * kap X R y :=
            mul_le_mul_of_nonneg_right h1 (kap_nonneg X R y)
        _ = (‖om' X bt y‖ * kap X R y) * W := by ring
        _ ≤ (k3 * G n ‖y‖) * W := mul_le_mul_of_nonneg_right (hk3 y hy) hW
        _ = _ := by ring
  refine ⟨hI1, hI2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hI1 hI2 hI3 ?_ ?_⟩
  · intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact (notMem_tsupport_iff_eventuallyEq.2 hk0) hy
    exact hdf y hy0
  · intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hk0
    by_cases hyS : y ∈ RaysOver X C
    · exact (hkd y (sc_sub X hCc hyS)).differentiableAt
    · exfalso
      refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hy
      filter_upwards [om_eventuallyEq_zero_of_notMem_raysOver X bt hC hCc hΦ hsupp hy0 hyS] with z hz
      simp [hz]

theorem eucl : Integrable (X.cone.indicator fun x => extDeriv bt x fun i => X.e (o i)) ∧
    ∫ x, X.cone.indicator (fun x => extDeriv bt x fun i => X.e (o i)) x = 0 := by
  have hΦ : Nonempty X.Φ := ⟨(o 0).1⟩
  have hne := ae_ne0 X o
  obtain ⟨k1, hk10, hk1⟩ := bdF X bt hC hCc hΦ hsupp c hdec
  obtain ⟨k2, hk20, hk2⟩ := bdK X bt hC hCc hΦ hsupp c hdec
  have hGi := G_int X n (finrank_H X o)
  set v : Fin (n + 1) → X.H := fun i => X.e (o i) with hv
  set P := ∏ i, ‖v i‖
  have hP : 0 ≤ P := Finset.prod_nonneg fun j _ => norm_nonneg _
  set F : X.H → ℂ := fun y => extDeriv (om' X bt) y v
  have e1 : ∀ y : X.H, y ≠ 0 → X.cone.indicator (fun x => extDeriv bt x v) y = F y := by
    intro y hy
    by_cases hc : y ∈ X.cone
    · rw [Set.indicator_of_mem hc]
      exact congrArg (fun L => L v) (ev_cone X bt hc).extDeriv_eq.symm
    · rw [Set.indicator_of_notMem hc]
      have := (om_eventuallyEq_zero_of_notMem_raysOver X bt hC hCc hΦ hsupp hy (fun h => hc (sc_sub X hCc h))).extDeriv_eq
      show (0 : ℂ) = extDeriv (om' X bt) y v
      rw [this]
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have e2 : ∀ y : X.H, y ≠ 0 → F y = ∑ i, (-1) ^ i.val • fderiv ℝ (fun x => om' X bt x (i.removeNth v)) y (v i) :=
    fun y hy => extDeriv_apply (differentiableAt_om X bt hC hCc hΦ hbt hsupp hy) v
  have hFm : AEStronglyMeasurable F := by
    refine AEStronglyMeasurable.congr ?_ (Filter.EventuallyEq.symm (hne.mono fun y hy => e2 y hy))
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    exact (measurable_fderiv_apply_const ℝ _ (v i)).aestronglyMeasurable.const_smul _
  have hFb : ∀ y : X.H, y ≠ 0 → ‖F y‖ ≤ (n + 1) * k1 * P * G n ‖y‖ := by
    intro y hy
    calc ‖F y‖ ≤ ‖extDeriv (om' X bt) y‖ * P := (extDeriv (om' X bt) y).le_opNorm v
      _ ≤ ((n + 1) * ‖fderiv ℝ (om' X bt) y‖) * P :=
          mul_le_mul_of_nonneg_right (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _) hP
      _ ≤ ((n + 1) * (k1 * G n ‖y‖)) * P := by gcongr; exact hk1 y hy
      _ = _ := by ring
  have hF : Integrable F := Integrable.mono' (hGi.const_mul ((n + 1) * k1 * P)) hFm
    (hne.mono fun y hy => hFb y hy)
  have key : ∀ (k : ℕ) (z : ℂ), ‖(-1 : ℤ) ^ k • z‖ = ‖z‖ := fun k z => by
    rcases neg_one_pow_eq_or ℤ k with h | h <;> simp [h]
  set B := ∑ i : Fin (n + 1), k2 * (∏ j, ‖i.removeNth v j‖) * ‖v i‖ * ∫ y : X.H, G n ‖y‖
  have hI : ∀ R : ℝ, 0 < R → ‖∫ y, F y * (kap X R y : ℂ)‖ ≤ B / R := by
    intro R hR
    have hib := fun i : Fin (n + 1) => ibp X o bt hC hCc hbt hsupp c hdec R hR (i.removeNth v) (v i)
    have e3 : (fun y => F y * (kap X R y : ℂ)) =ᵐ[volume] fun y => ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val •
        (fderiv ℝ (fun x => om' X bt x (i.removeNth v)) y (v i) * (kap X R y : ℂ)) := by
      filter_upwards [hne] with y hy
      rw [e2 y hy, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc]
    rw [integral_congr_ae e3, integral_finsetSum (f := fun (i : Fin (n + 1)) (y : X.H) => (-1 : ℤ) ^ i.val •
        (fderiv ℝ (fun x => om' X bt x (i.removeNth v)) y (v i) * (kap X R y : ℂ))) _ fun i _ => ((hib i).1.smul _)]
    refine (norm_sum_le _ _).trans ?_
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [integral_const_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      ← neg_eq_iff_eq_neg.2 (hib i).2.2, norm_neg]
    refine (norm_integral_le_of_norm_le (hGi.const_mul (k2 / R * (∏ j, ‖i.removeNth v j‖) * ‖v i‖))
      (hne.mono fun y hy => pt_fg X bt hk2 hR (i.removeNth v) (v i) hy)).trans (le_of_eq ?_)
    rw [integral_const_mul]; field_simp
  have hlim : Tendsto (fun k : ℕ => ∫ y, F y * (kap X ((k : ℝ) + 1) y : ℂ)) atTop (𝓝 (∫ y, F y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖F y‖) (fun k => ?_) hF.norm (fun k => ?_) ?_
    · exact hFm.mul (Complex.measurable_ofReal.comp (kap_meas X _)).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kap_nonneg X _ y)]
      exact mul_le_of_le_one_right (norm_nonneg _) (kap_le_one X _ y)
    · filter_upwards [hne] with y hy
      by_cases hc : y ∈ X.cone
      · have := ((Complex.continuous_ofReal.tendsto 1).comp (kap_tendsto X hc)).const_mul (F y)
        simpa using this
      · have h0 : F y = 0 := by rw [← e1 y hy, Set.indicator_of_notMem hc]
        simp [h0]
  have h0 : Tendsto (fun k : ℕ => ∫ y, F y * (kap X ((k : ℝ) + 1) y : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => hI _ (by positivity)) ?_
    exact tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hF0 : ∫ y, F y = 0 := tendsto_nhds_unique hlim h0
  have e4 : X.cone.indicator (fun x => extDeriv bt x v) =ᵐ[volume] F := hne.mono fun y hy => e1 y hy
  exact ⟨hF.congr e4.symm, (integral_congr_ae e4).trans hF0⟩

end main

end ArtinGaloisProofs.z6div
