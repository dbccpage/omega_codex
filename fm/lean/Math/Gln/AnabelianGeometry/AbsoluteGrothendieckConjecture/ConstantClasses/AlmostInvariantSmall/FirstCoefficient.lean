import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantBound.UnitPartRelation

namespace AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.UniformSenBounds.Core MvPowerSeries

noncomputable section

variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [CharZero L]

theorem norm_twist_unitRatioExpCoeff_one_sub_le {g0 k0 : MvPowerSeries (Fin 1) L}
    (hg : g0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hk : k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (hg0 : g0 ≠ 0) (hk0 : k0 ≠ 0) {lam : L} (hlam : ‖lam‖ = 1) (m : L →+* L)
    (hm : ∀ x, ‖m x‖ = ‖x‖) {c βs β : L} (hc : c ≠ 0) (hβ : lam * m β = βs + β)
    (hexT : MvPowerSeries.C c * expSeriesOneVar βs ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (hsmall : ∀ n : ℕ, 1 ≤ n → ‖βs ^ n / (n.factorial : L)‖ < 1) {ε' : ℝ} (hε' : ε' < 1)
    (hclose : polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ))
      (twistedSeries lam m g0 * (MvPowerSeries.C c * expSeriesOneVar βs) * k0 - g0 * twistedSeries lam m k0) ≤
        ε' * polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (g0 * twistedSeries lam m k0)) :
    ‖lam * m (unitRatioExpCoeff g0 k0 β 1) - unitRatioExpCoeff g0 k0 β 1‖ ≤ ε' := by
  have hlam0 : lam ≠ 0 := by intro h; rw [h, norm_zero] at hlam; exact zero_ne_one hlam
  set tw := twistedSeries lam m with htw
  set A := weierstrassUnitPart g0 with hA
  set B := weierstrassUnitPart k0 with hB
  set Bi := unitPartInv k0 with hBidef
  set W := unitPartRatio g0 k0 with hW
  set E := MvPowerSeries.C c * expSeriesOneVar βs with hE
  obtain ⟨htgT, htg0⟩ := twistedSeries_mem_and_ne_zero hlam hm hg hg0
  obtain ⟨htkT, htk0⟩ := twistedSeries_mem_and_ne_zero hlam hm hk hk0
  have hE0 : E ≠ 0 := (hasWeierstrassDegree_C_mul_expSeriesOneVar hc hsmall hexT).1
  have hEw := hasWeierstrassDegree_C_mul_expSeriesOneVar hc hsmall hexT
  obtain ⟨Ng, hNg⟩ := weierstrassUnitPart_tw hlam m hm hg hg0
  obtain ⟨Nk, hNk⟩ := weierstrassUnitPart_tw hlam m hm hk hk0
  have hG1T : g0 * tw k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) := mul_mem hg htkT
  have hG10 : g0 * tw k0 ≠ 0 := mul_ne_zero_of_mem_tateAlgebra hg htkT hg0 htk0
  have hprodMemTate : tw g0 * E ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) := mul_mem htgT hexT
  have hG2a0 : tw g0 * E ≠ 0 := mul_ne_zero_of_mem_tateAlgebra htgT hexT htg0 hE0
  have hG2T : tw g0 * E * k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)) := mul_mem hprodMemTate hk
  have hup1 : weierstrassUnitPart (g0 * tw k0) = A * (MvPowerSeries.C (lam ^ Nk) * tw B) := by
    rw [weierstrassUnitPart_mul hg htkT hg0 htk0, hNk]
  have hup2 : weierstrassUnitPart (tw g0 * E * k0) = MvPowerSeries.C (lam ^ Ng) * tw A * E * B := by
    rw [weierstrassUnitPart_mul hprodMemTate hk hG2a0 hk0, weierstrassUnitPart_mul htgT hexT htg0 hE0, hNg,
      weierstrassUnitPart_unit hexT hEw]
  obtain ⟨q, hqT, hqle, hstab⟩ := weierstrassUnitPart_stable hG1T hG2T hG10 hε' hclose
  rw [hup1, hup2] at hstab
  obtain ⟨-, hBBi⟩ := unitPartInv_spec hk hk0
  have htwB : tw Bi * tw B = 1 := by rw [htw, ← twistedSeries_mul, hBBi, twistedSeries_one]
  have htwW : tw W = tw A * tw Bi := by rw [hW, unitPartRatio, htw, twistedSeries_mul]
  set a' := lam ^ Ng with ha'
  set b' := lam ^ Nk with hb'
  have key : MvPowerSeries.C a' * tw W * E = MvPowerSeries.C b' * W * (1 + q) := by
    rw [htwW, hW, unitPartRatio]
    linear_combination (Bi * tw Bi) * hstab - (MvPowerSeries.C a' * tw A * tw Bi * E) * hBBi +
      (MvPowerSeries.C b' * A * Bi * (1 + q)) * htwB
  set V := unitRatioExp g0 k0 β with hV
  have htwV : tw V = tw W * expSeriesOneVar βs * expSeriesOneVar β := by
    rw [hV, unitRatioExp, htw, twistedSeries_mul, twF_exp1, hβ, exp1_add]; ring
  have keyV : MvPowerSeries.C (a' * c) * tw V = MvPowerSeries.C b' * (V + V * q) := by
    rw [htwV, map_mul]
    have : V = W * expSeriesOneVar β := rfl
    rw [this]
    linear_combination (expSeriesOneVar β) * key
  have hcoefn : ∀ j : ℕ, a' * c * (lam ^ j * m (coeff (Finsupp.single 0 j) V)) =
      b' * (coeff (Finsupp.single 0 j) V + coeff (Finsupp.single 0 j) (V * q)) := by
    intro j
    have := congrArg (coeff (Finsupp.single 0 j)) keyV
    rwa [coeff_C_mul, coeff_C_mul, map_add, coeff_twF, Finsupp.single_eq_same] at this
  obtain ⟨hWT, hW00, hWle⟩ := unitPartRatio_props hg hk hg0 hk0
  have hV0 : coeff (0 : Fin 1 →₀ ℕ) V = coeff 0 W := coeff_zero_unitRatioExp g0 k0 β
  have hV00 : coeff (0 : Fin 1 →₀ ℕ) V ≠ 0 := by rw [hV0]; exact hW00
  have hq0 : ‖coeff (0 : Fin 1 →₀ ℕ) q‖ ≤ ε' := (norm_coeff_le_polyradiusGaussNorm_one hqT 0).trans hqle
  have hq0lt : ‖coeff (0 : Fin 1 →₀ ℕ) q‖ < 1 := lt_of_le_of_lt hq0 hε'
  have h1q : ‖1 + coeff (0 : Fin 1 →₀ ℕ) q‖ = 1 := by
    have hne : ‖coeff (0 : Fin 1 →₀ ℕ) q‖ ≠ ‖(1 : L)‖ := by rw [norm_one]; exact ne_of_lt hq0lt
    rw [add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one,
      max_eq_right hq0lt.le]
  have h1q0 : 1 + coeff (0 : Fin 1 →₀ ℕ) q ≠ 0 := by
    intro h; rw [h, norm_zero] at h1q; exact zero_ne_one h1q
  have hc0 : a' * c * m (coeff (0 : Fin 1 →₀ ℕ) V) =
      b' * (coeff (0 : Fin 1 →₀ ℕ) V * (1 + coeff (0 : Fin 1 →₀ ℕ) q)) := by
    have := hcoefn 0
    rw [Finsupp.single_zero, pow_zero, one_mul, coeff_zero_mul_oneVar] at this
    rw [this]; ring
  have ha'0 : a' ≠ 0 := pow_ne_zero _ hlam0
  have hb'0 : b' ≠ 0 := pow_ne_zero _ hlam0
  set Vn := coeff (Finsupp.single 0 1) V with hVn
  set Pn := coeff (Finsupp.single 0 1) (V * q) with hPn
  set V0 := coeff (0 : Fin 1 →₀ ℕ) V with hyp318
  set q0 := coeff (0 : Fin 1 →₀ ℕ) q with hyp470
  have hid : lam * m (unitRatioExpCoeff g0 k0 β 1) - unitRatioExpCoeff g0 k0 β 1 = (Pn - Vn * q0) / (V0 * (1 + q0)) := by
    have hn := hcoefn 1
    rw [← hVn, ← hPn, pow_one] at hn
    have e1 : lam * m Vn = b' * (Vn + Pn) / (a' * c) := by
      rw [eq_div_iff (mul_ne_zero ha'0 hc)]; linear_combination hn
    have e0 : m V0 = b' * (V0 * (1 + q0)) / (a' * c) := by
      rw [eq_div_iff (mul_ne_zero ha'0 hc)]; linear_combination hc0
    show lam * m (Vn / V0) - Vn / V0 = _
    rw [map_div₀, ← mul_div_assoc, e1, e0]
    field_simp
    ring
  have hP1 : Pn - Vn * q0 = V0 * coeff (Finsupp.single 0 1) q := by
    rw [hPn, coeff_mul1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, Finsupp.single_zero]
    rw [hVn, hyp318, hyp470]; ring
  rw [hid, hP1, norm_div, norm_mul, norm_mul, h1q, mul_one]
  have hV0pos : 0 < ‖V0‖ := norm_pos_iff.mpr hV00
  rw [mul_div_cancel_left₀ _ hV0pos.ne']
  exact (norm_coeff_le_polyradiusGaussNorm_one hqT _).trans hqle

theorem v1_norm {g0 k0 : MvPowerSeries (Fin 1) L}
    (hg : g0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ))) (hk : k0 ∈ polyradiusTateAlgebra L 1 (fun _ => (1 : ℝ)))
    (hg0 : g0 ≠ 0) (hk0 : k0 ≠ 0) {β : L} (hβ : 1 < ‖β‖) :
    ‖unitRatioExpCoeff g0 k0 β 1‖ = ‖β‖ := by
  obtain ⟨-, hW00, hWle⟩ := unitPartRatio_props hg hk hg0 hk0
  have hV1 : coeff (Finsupp.single 0 1) (unitRatioExp g0 k0 β) =
      coeff (0 : Fin 1 →₀ ℕ) (unitPartRatio g0 k0) * β + coeff (Finsupp.single 0 1) (unitPartRatio g0 k0) := by
    rw [unitRatioExp, coeff_mul1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, exp1_coeff, Finsupp.single_zero]
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
    try rw [Finsupp.single_zero]
    ring
  have hv : unitRatioExpCoeff g0 k0 β 1 = β + coeff (Finsupp.single 0 1) (unitPartRatio g0 k0) / coeff (0 : Fin 1 →₀ ℕ) (unitPartRatio g0 k0) := by
    rw [unitRatioExpCoeff, hV1, coeff_zero_unitRatioExp]
    field_simp
  have hw : ‖coeff (Finsupp.single 0 1) (unitPartRatio g0 k0) / coeff (0 : Fin 1 →₀ ℕ) (unitPartRatio g0 k0)‖ < ‖β‖ := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hW00)]
    calc ‖coeff (Finsupp.single 0 1) (unitPartRatio g0 k0)‖ ≤ ‖coeff (0 : Fin 1 →₀ ℕ) (unitPartRatio g0 k0)‖ := hWle _
      _ = 1 * ‖coeff (0 : Fin 1 →₀ ℕ) (unitPartRatio g0 k0)‖ := (one_mul _).symm
      _ < ‖β‖ * ‖coeff (0 : Fin 1 →₀ ℕ) (unitPartRatio g0 k0)‖ := mul_lt_mul_of_pos_right hβ (norm_pos_iff.mpr hW00)
  rw [hv, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hw.ne', max_eq_left hw.le]

end

end AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂
