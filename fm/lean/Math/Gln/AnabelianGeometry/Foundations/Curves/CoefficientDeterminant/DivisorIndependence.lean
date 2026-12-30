import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.InductionStep

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem determinantComparisonData_base_det_ne_zero (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) {Φ : C.Frm} {D : C.Dv} (X : DeterminantComparisonData Φ D) :
    X.dt₀ ≠ 0 := by
  rw [DeterminantComparisonData.dt₀, Ne, coeffMatrix_det_eq_zero_iff_dim_ne_zero hC hc Φ Φ.D₀ (2 • X.E) X.n X.f X.e₀ X.hD₀, not_not]
  exact Φ.hℓ

theorem det_cross_mul_eq_of_divisor_eq (hc : C.HasLaurentCoefficients) {Φ : C.Frm} {D : C.Dv} (X Y : DeterminantComparisonData Φ D) (h : X.E = Y.E) :
    Y.dt * X.dt₀ = X.dt * Y.dt₀ := by
  obtain ⟨E, n, f, e, e₀, me, me₀, hD, hD₀⟩ := X
  obtain ⟨E', n', f', e', e₀', me', me₀', hD', hD₀'⟩ := Y
  simp only at h
  subst h
  exact coeffMatrix_det_mul_eq_of_same_divisor hc Φ f e e₀ f' e' e₀' me me₀ me' me₀'

theorem det_ratio_eq_of_add_single (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) {Φ : C.Frm} {D : C.Dv} (X Y : DeterminantComparisonData Φ D)
    (V : C.CurvePlace₂) (h : Y.E = X.E + Finsupp.single V 1) : Y.dt * X.dt₀ = X.dt * Y.dt₀ := by
  have hB : 2 • Y.E = 2 • X.E + Finsupp.single V 2 := by
    rw [h, smul_add, Finsupp.smul_single]
    norm_num
  exact det_mul_det_eq_of_add_double_point hC hc Φ V hB X.hD X.hD₀ X.f X.e X.e₀ Y.f Y.e Y.e₀ X.me X.me₀ Y.me Y.me₀

theorem det_cross_mul_eq_trans {Φ : C.Frm} {D : C.Dv} {X Y Z : DeterminantComparisonData Φ D}
    (h1 : Y.dt * X.dt₀ = X.dt * Y.dt₀) (h2 : Z.dt * Y.dt₀ = Y.dt * Z.dt₀) (hY : Y.dt₀ ≠ 0) :
    Z.dt * X.dt₀ = X.dt * Z.dt₀ := by
  apply mul_right_cancel₀ hY
  linear_combination X.dt₀ * h2 + Z.dt₀ * h1

theorem deg_nonneg_of_nonneg_of_place_deg_one (hd : ∀ V : C.CurvePlace₂, V.deg = 1) {Δ : C.Dv} (h : 0 ≤ Δ) :
    0 ≤ B.HDiv.deg Δ := by
  rw [divisor_deg_eq_sum_of_support_subset₂ hd Δ (subset_refl _)]
  exact Finset.sum_nonneg fun V _ => h V

theorem deg_single_one_of_place_deg_one₂ (hd : ∀ V : C.CurvePlace₂, V.deg = 1) (V : C.CurvePlace₂) :
    B.HDiv.deg (Finsupp.single V 1 : C.Dv) = 1 := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hd]
  norm_num

theorem det_cross_mul_eq_of_divisor_le (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {D : C.Dv} (hdeg : D.deg = (C.g : ℤ) - 1)
    (N : ℕ) : ∀ X Y : DeterminantComparisonData Φ D, X.E ≤ Y.E → B.HDiv.deg (Y.E - X.E) = N →
      Y.dt * X.dt₀ = X.dt * Y.dt₀ := by
  have hd := place_deg_eq_one_of_hasLaurentCoefficients hc Φ
  induction N with
  | zero =>
    intro X Y hle hN
    apply det_cross_mul_eq_of_divisor_eq hc X Y
    have h0 : ∀ V, (Y.E - X.E) V = 0 := by
      have hs := divisor_deg_eq_sum_of_support_subset₂ hd (Y.E - X.E) (subset_refl _)
      rw [hN] at hs
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun V _ => by
        rw [Finsupp.sub_apply]; linarith [hle V])).1 hs.symm
      intro V
      by_cases hV : V ∈ (Y.E - X.E).support
      · exact this V hV
      · exact Finsupp.notMem_support_iff.1 hV
    ext V
    have := h0 V
    rw [Finsupp.sub_apply] at this
    linarith
  | succ N ih =>
    intro X Y hle hN
    have hne : Y.E - X.E ≠ 0 := by
      intro h; rw [h] at hN
      have : B.HDiv.deg (0 : C.Dv) = 0 := by simp [B.HDiv.deg]
      rw [this] at hN; omega
    obtain ⟨V, hV⟩ := Finsupp.ne_iff.1 hne
    rw [Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at hV
    have hVp : X.E V + 1 ≤ Y.E V := by have := hle V; omega
    let E' : C.Dv := Y.E - Finsupp.single V 1
    have hXE : X.E ≤ E' := by
      intro W
      simp only [E', Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs with hW
      · subst hW; omega
      · simpa using hle W
    have h2 : 2 • X.E ≤ 2 • E' := by
      intro W; simp only [Finsupp.smul_apply, nsmul_eq_mul]; have := hXE W; push_cast; linarith
    obtain ⟨Z, hZ⟩ := exists_determinantComparisonData hC hc Φ hdeg E' (X.hD.trans h2) (X.hD₀.trans h2)
    have hdZ : B.HDiv.deg (Z.E - X.E) = N := by
      have hadd := (B.degHom Ω C.F).map_sub (Y.E - X.E) (Finsupp.single V 1)
      change B.HDiv.deg (Y.E - X.E - Finsupp.single V 1) =
        B.HDiv.deg (Y.E - X.E) - B.HDiv.deg (Finsupp.single V 1 : C.Dv) at hadd
      rw [hZ, show E' - X.E = Y.E - X.E - Finsupp.single V 1 by simp only [E']; abel, hadd, hN,
        deg_single_one_of_place_deg_one₂ hd]
      push_cast; ring
    have r1 := ih X Z (hZ ▸ hXE) hdZ
    have r2 := det_ratio_eq_of_add_single hC hc Z Y V (by rw [hZ]; simp [E'])
    exact det_cross_mul_eq_trans r1 r2 (determinantComparisonData_base_det_ne_zero hC hc Z)

theorem determinantRatioIndependent_holds : DeterminantRatioIndependent := by
  intro K Ω _ _ _ C hC hc Φ D hdeg X Y
  have hd := place_deg_eq_one_of_hasLaurentCoefficients hc Φ
  let E₃ : C.Dv := X.E.mapRange abs abs_zero + Y.E.mapRange abs abs_zero
  have hX : X.E ≤ E₃ := by
    intro V
    simp only [E₃, Finsupp.add_apply, Finsupp.mapRange_apply]
    linarith [le_abs_self (X.E V), abs_nonneg (Y.E V)]
  have hY : Y.E ≤ E₃ := by
    intro V
    simp only [E₃, Finsupp.add_apply, Finsupp.mapRange_apply]
    linarith [le_abs_self (Y.E V), abs_nonneg (X.E V)]
  have h2X : 2 • X.E ≤ 2 • E₃ := by
    intro W; simp only [Finsupp.smul_apply, nsmul_eq_mul]; have := hX W; push_cast; linarith
  obtain ⟨Z, hZ⟩ := exists_determinantComparisonData hC hc Φ hdeg E₃ (X.hD.trans h2X) (X.hD₀.trans h2X)
  have nonneg : ∀ W : DeterminantComparisonData Φ D, W.E ≤ Z.E → 0 ≤ B.HDiv.deg (Z.E - W.E) := fun W h =>
    deg_nonneg_of_nonneg_of_place_deg_one hd (fun V => by rw [Finsupp.sub_apply]; simp only [Finsupp.coe_zero, Pi.zero_apply]; linarith [h V])
  have rX := det_cross_mul_eq_of_divisor_le hC hc Φ hdeg _ X Z (hZ ▸ hX) (Int.toNat_of_nonneg (nonneg X (hZ ▸ hX))).symm
  have rY := det_cross_mul_eq_of_divisor_le hC hc Φ hdeg _ Y Z (hZ ▸ hY) (Int.toNat_of_nonneg (nonneg Y (hZ ▸ hY))).symm
  exact det_cross_mul_eq_trans rX rY.symm (determinantComparisonData_base_det_ne_zero hC hc Z)

end Cv

end PadicSections.G.ThetaVarieties
