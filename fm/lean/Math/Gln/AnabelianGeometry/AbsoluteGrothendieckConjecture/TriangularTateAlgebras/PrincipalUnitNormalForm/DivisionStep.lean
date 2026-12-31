import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.PrincipalUnitNormalForm.DivisibleExponentPart

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries AbsoluteGrothendieck.SenFunctionGaussPoints.U

noncomputable section

theorem a_E_le {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra K R] {p : ℕ} (hp : p.Prime) {ι : Type*}
    (s : Finset ι) (v : ι → R) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hv : ∀ i ∈ s, ‖v i‖ ≤ c)
    (hb : ‖∑ i ∈ s, v i‖ ≤ c) :
    ‖(1 + ∑ i ∈ s, v i) ^ p - 1 - ∑ i ∈ s, v i ^ p - (p : K) • ∑ i ∈ s, v i‖ ≤
      ‖(p : K)‖ * c ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have hε : ∀ j : ℕ, j ≠ 0 → j < n + 2 → ‖((n + 2).choose j : R)‖ ≤ ‖((n + 2 : ℕ) : K)‖ :=
    fun j h0 hj => a_norm_choose (K := K) hp h0 hj
  set b := ∑ i ∈ s, v i
  rw [a_one_add_pow, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  have e : 1 + ((n + 2 : ℕ) : R) * b + ∑ m ∈ Finset.range n, b ^ (m + 2) *
      ((n + 2).choose (m + 2) : R) + b ^ (n + 2) - 1 - ∑ i ∈ s, v i ^ (n + 2) -
      ((n + 2 : ℕ) : R) * b = ∑ m ∈ Finset.range n, b ^ (m + 2) * ((n + 2).choose (m + 2) : R) +
      (b ^ (n + 2) - ∑ i ∈ s, v i ^ (n + 2)) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (a_binom_rest_le n hε (norm_nonneg _) (hb.trans hc1)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (norm_nonneg _))
  · exact (a_sum_pow_sub_le s v n hε (norm_nonneg _) hc0 hv).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1 (by omega)) (norm_nonneg _))

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] (p : ℕ) [Fact p.Prime] {g : ℕ}

theorem a_step (w : TA K (Fin g)) (hw0 : constantCoeff w.val = 0) (hw1 : ‖w‖ < 1)
    (hwp : ‖(p : K)‖ ^ p ≤ ‖w‖ ^ (p - 1)) {ep : ℝ} (hep : 0 < ep) :
    ∃ q w₁ e : TA K (Fin g),
      1 + w = q ^ p * (1 + w₁) ∧ constantCoeff q.val = 1 ∧ ‖q - 1‖ < 1 ∧
      constantCoeff w₁.val = 0 ∧ ‖w₁‖ ≤ ‖w‖ ∧ w₁ = a_D p w ep + e ∧
      ‖e‖ ≤ max (‖(p : K)‖ * ‖a_b p w ep‖ ^ 2) (‖w‖ * ‖a_D p w ep‖) := by
  have hp := (Fact.out : p.Prime)
  set b := a_b p w ep with hbdef
  set s := ‖b‖ with hsdef
  have hs1 : s < 1 := a_s_lt p w hw1 ep
  have hps : ‖(p : K)‖ * s ≤ ‖w‖ := a_ps_le p w hwp ep
  set U := (1 + b) ^ p with hU
  set E := U - 1 - largePDivisiblePart p w ep - (p : K) • b with hEdef
  have hE : ‖E‖ ≤ ‖(p : K)‖ * s ^ 2 :=
    a_E_le (K := K) hp (largeCoeffExponents p w ep) (a_m p w) (norm_nonneg _) hs1.le
      (fun I hI => a_m_le_b p w ep hI) le_rfl
  have hE' : ‖E‖ ≤ ‖w‖ := hE.trans ((mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) hs1.le) (norm_nonneg _)).trans hps)
  have hU1 : ‖U - 1‖ ≤ ‖w‖ := by
    have e : U - 1 = largePDivisiblePart p w ep + (p : K) • b + E := by rw [hEdef]; abel
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hE')
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_largePDivisiblePart_le p w ep) ?_)
    rw [norm_smul]; exact hps
  have hb0 : constantCoeff b.val = 0 := a_b_const p w hep hw0
  have hq0 : constantCoeff (1 + b).val = 1 := by
    rw [polyradiusTateAlgebra₂.val_add, polyradiusTateAlgebra₂.val_one, map_add, map_one, hb0, add_zero]
  obtain ⟨v, hv, huv, hvn⟩ := exists_inv U.restricted
    (by rw [← polyradiusTateAlgebra₂.val_one, ← polyradiusTateAlgebra₂.val_sub, ← tateAlgebra_norm_eq_gaussNorm]; exact hU1.trans_lt hw1)
  set V : TA K (Fin g) := polyradiusTateAlgebra₂.mk v hv
  have hVv : V.val = v := rfl
  have huV : U * V = 1 := polyradiusTateAlgebra₂.ext (by rw [polyradiusTateAlgebra₂.val_mul, hVv, huv]; rfl)
  have hV : ‖V - 1‖ ≤ ‖w‖ := by
    rw [tateAlgebra_norm_eq_gaussNorm, polyradiusTateAlgebra₂.val_sub, hVv, polyradiusTateAlgebra₂.val_one, hvn, ← polyradiusTateAlgebra₂.val_one,
      ← polyradiusTateAlgebra₂.val_sub, ← tateAlgebra_norm_eq_gaussNorm]
    exact hU1
  have hcU : constantCoeff U.val = 1 := by rw [a_val_pow, map_pow, hq0, one_pow]
  have hcV : constantCoeff V.val = 1 := by
    have h := congrArg (fun f : TA K (Fin g) => constantCoeff f.val) huV
    simp only [polyradiusTateAlgebra₂.val_mul, polyradiusTateAlgebra₂.val_one, map_mul, map_one, hcU, one_mul] at h
    exact h
  refine ⟨1 + b, (1 + w) * V - 1, -E + (a_D p w ep - E) * (V - 1), ?_, hq0, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-(1 + w)) * huV
  · rw [add_sub_cancel_left]; exact hs1
  · simp only [polyradiusTateAlgebra₂.val_sub, polyradiusTateAlgebra₂.val_mul, polyradiusTateAlgebra₂.val_add, polyradiusTateAlgebra₂.val_one, map_sub,
      map_mul, map_add, map_one, hw0, hcV]
    ring
  · have e : (1 + w) * V - 1 = (w - (U - 1)) * V := by linear_combination huV
    rw [e]
    refine (norm_mul_le _ _).trans ?_
    have hVn : ‖V‖ ≤ 1 := by
      have e2 : V = 1 + (V - 1) := by abel
      rw [e2]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (by rw [norm_one]) (hV.trans hw1.le))
    calc ‖w - (U - 1)‖ * ‖V‖ ≤ ‖w‖ * 1 :=
          mul_le_mul ((a_norm_sub_le _ _).trans (max_le le_rfl hU1)) hVn (norm_nonneg _)
            (norm_nonneg _)
      _ = ‖w‖ := mul_one _
  · have hD : a_D p w ep = w - largePDivisiblePart p w ep - (p : K) • b := rfl
    rw [hD, hEdef]
    linear_combination huV
  · set D := a_D p w ep
    have h3 : ‖(D - E) * (V - 1)‖ ≤ max (‖(p : K)‖ * s ^ 2) (‖w‖ * ‖D‖) := by
      calc ‖(D - E) * (V - 1)‖ ≤ ‖D - E‖ * ‖V - 1‖ := norm_mul_le _ _
        _ ≤ max ‖D‖ ‖E‖ * ‖w‖ := mul_le_mul (a_norm_sub_le _ _) hV (norm_nonneg _)
            (le_max_of_le_left (norm_nonneg _))
        _ ≤ max (‖(p : K)‖ * s ^ 2) (‖w‖ * ‖D‖) := by
            rcases le_total ‖D‖ ‖E‖ with h | h
            · rw [max_eq_right h]
              exact le_max_of_le_left ((mul_le_of_le_one_right (norm_nonneg _) hw1.le).trans hE)
            · rw [max_eq_left h, mul_comm]; exact le_max_right _ _
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h3)
    rw [norm_neg]; exact le_max_of_le_left hE

end

end AbsoluteGrothendieck.UltrametricPolydiscs
