import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
open MvPowerSeries

variable {K B : Type} [NormedField K] [NormedCommRing B] [NormedAlgebra K B] {g : ℕ}

theorem one_le_norm_natCast_mul (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K] {n : ℕ}
    (hn : n ≠ 0) : 1 ≤ ‖(n : K)‖ * n := by
  have : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 hn), Padic.valuation_natCast, zpow_neg,
    zpow_natCast, one_le_inv_mul₀ (by positivity)]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd

theorem pderiv_left (f : MvPowerSeries (Fin g) K) (j : Fin g) :
    pderiv (.inl j) (left f) = left (pderiv j f) := by
  rw [left, pderiv_subst fun _ => constantCoeff_X _]
  simp [pderiv_X, Pi.single_apply, left]

theorem pderiv_right (f : MvPowerSeries (Fin g) K) (j : Fin g) : pderiv (.inl j) (right f) = 0 := by
  rw [right, pderiv_subst fun _ => constantCoeff_X _]
  simp

def remainder (G : ThetaLaw K g) : MvPowerSeries (Fin g ⊕ Fin g) K :=
  G.coboundary G.logTheta - ∑ i, left (G.log i) * right (G.zeta i)

variable [IsUltrametricDist K] [IsUltrametricDist B] [NormOneClass B] [CompleteSpace B]

theorem exists_norm_evalAt_sub_zero_le (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {f : MvPowerSeries (Fin g ⊕ Fin g) K} (hf : IsConvergent f)
    (hd : ∀ j, BoundedBy 1 (pderiv (.inl j) f)) {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) :
    ∃ M, ∀ a b : Fin g → B, ‖a‖ ≤ r → ‖b‖ < 1 →
      ‖evalAt (Sum.elim a b) f - evalAt (Sum.elim 0 b) f‖ ≤ M := by
  obtain ⟨M, hM⟩ := (tendsto_self_mul_const_pow_of_lt_one h0 hr).bddAbove_range
  have hM0 : 0 ≤ M := hM ⟨0, by simp⟩
  refine ⟨M, fun a b ha hb => ?_⟩
  have hab := norm_sumElim_lt (ha.trans_lt hr) hb
  rw [← ((hf.hasSum hab).sub (hf.hasSum (norm_sumElim_lt (a := 0) (by simp) hb))).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hM0 fun d => ?_
  by_cases h : ∀ j, d (.inl j) = 0
  · simpa [h] using hM0
  obtain ⟨j, hj⟩ := not_forall.1 h
  have hz : ∏ i, Sum.elim (0 : Fin g → B) b i ^ d i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (.inl j)) (zero_pow hj)
  have hc : ‖coeff d f‖ * ‖(d (.inl j) : K)‖ ≤ 1 := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + Finsupp.single (.inl j) 1 :=
      ⟨_, (Finsupp.sub_add_single_one_cancel hj).symm⟩
    simpa [coeff_pderiv] using hd j e
  rw [hz, smul_zero, sub_zero, norm_smul]
  refine (mul_le_mul ?_ ?_ (norm_nonneg _) (Nat.cast_nonneg _)).trans (hM ⟨d (.inl j), rfl⟩)
  · refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_natCast_mul (K := K) p hj)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hc
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (.inl j)), ← mul_one (r ^ _)]
    refine norm_mul_le_of_le ((norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm a j).trans ha) _)) ?_
    exact mem_closedBall_zero_iff.1 <| (Submonoid.unitClosedBall B).prod_mem fun i _ =>
      Submonoid.pow_mem _ (mem_closedBall_zero_iff.2 ((norm_le_pi_norm _ i).trans hab.le)) _

variable [CharZero K] {G : ThetaLaw K g} (hG : IsIntegralLaw G)
include hG

theorem pderiv_remainder (j : Fin g) : pderiv (.inl j) (remainder G) =
    ∑ i, G.coboundary (G.zeta i) * left (pderiv j (G.log i)) := by
  have hs := (isFormalPoint_add hG).hasSubst
  have hz i : left (pderiv j (G.log i)) = pderiv (.inl j) (subst G.add (G.log i)) := by
    rw [hG.log_add, map_add, pderiv_left, pderiv_right, add_zero]
  have h₁ : pderiv (.inl j) (subst G.add G.logTheta) =
      ∑ i, subst G.add (G.zeta i) * left (pderiv j (G.log i)) := by
    simp only [hz, pderiv_subst hG.constantCoeff_add, hG.pderiv_logTheta]
    simp only [← substAlgHom_apply hs, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have h₂ : left (pderiv j G.logTheta) = ∑ i, left (G.zeta i) * left (pderiv j (G.log i)) := by
    simp only [hG.pderiv_logTheta, left, ← substAlgHom_apply (hasSubst_X (K := K) (σ := Fin g) _),
      map_sum, map_mul]
  simp [remainder, ThetaLaw.coboundary, h₁, pderiv_left, pderiv_right, h₂, sub_mul]

theorem exists_norm_biextension_sub_le (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {r : ℝ}
    (h0 : 0 ≤ r) (hr : r < 1) : ∃ M, ∀ a b : Fin g → B, ‖a‖ ≤ r → ‖b‖ < 1 →
      ‖evalAt (addAt G a b) G.logTheta - evalAt a G.logTheta - evalAt b G.logTheta -
        ∑ i, evalAt a (G.log i) * evalAt b (G.zeta i)‖ ≤ M := by
  have hs := isConvergent_logTheta hG p
  have hz := isConvergent_formalLog hG p
  have hζ := isConvergent_zeta hG p
  have hm i := (isConvergent_left (hz i)).mul (isConvergent_right (hζ i))
  have he {a b : Fin g → B} (h : ‖Sum.elim a b‖ < 1) : evalAt (Sum.elim a b) (remainder G) =
      evalAt (addAt G a b) G.logTheta - evalAt a G.logTheta - evalAt b G.logTheta -
        ∑ i, evalAt a (G.log i) * evalAt b (G.zeta i) := by
    rw [remainder, evalAt_sub (isConvergent_coboundary hG hs) (.sum _ hm) h,
      evalAt_coboundary hG hs h, evalAt_sum _ hm h]
    simp only [evalAt_mul (isConvergent_left (hz _)) (isConvergent_right (hζ _)) h,
      evalAt_left (hz _) h, evalAt_right (hζ _) h]
  have hd j : BoundedBy 1 (pderiv (.inl j) (remainder G)) := fun d => by
    rw [pderiv_remainder hG, map_sum]
    refine (unitBall K).sum_mem fun i _ => ?_
    have h : BoundedBy 1 (G.coboundary (G.zeta i)) := quasiLog_natAdd G i ▸ hG.coboundary_mem _
    exact (h.mul ((boundedBy_pderiv_formalLog hG i j).subst (isFormalPoint_X Sum.inl).1
      (isFormalPoint_X _).2) d).trans_eq (one_mul 1)
  obtain ⟨M, hM⟩ := exists_norm_evalAt_sub_zero_le (B := B) (f := remainder G) p
    ((isConvergent_coboundary hG hs).sub (.sum _ hm)) hd h0 hr
  refine ⟨M, fun a b ha hb => ?_⟩
  simpa [he (norm_sumElim_lt (ha.trans_lt hr) hb), he (norm_sumElim_lt (a := 0) (by simp) hb),
    zero_addAt hG hb, evalAt_origin, hG.constantCoeff_logTheta, constantCoeff_formalLog hG]
    using hM a b ha hb

end MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
