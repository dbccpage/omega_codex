import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

lemma normNat_ge (n : ℕ) (hn : 1 ≤ n) :
    (p : ℝ) ^ (-((n : ℤ) - 1)) ≤ ‖(n : ℤ_[p])‖ := by
  have h0 : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn' : ‖(n : ℤ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by
    rw [PadicInt.norm_def, PadicInt.coe_natCast, Padic.norm_eq_zpow_neg_valuation h0,
      Padic.valuation_natCast]
  rw [hn']
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  apply zpow_le_zpow_right₀ hp1.le
  have hv : padicValNat p n < n := by
    have h1 : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h2 : n < p ^ n := Nat.lt_pow_self hp.out.one_lt
    by_contra hc
    push Not at hc
    have := Nat.pow_le_pow_right hp.out.pos hc
    omega
  omega

lemma choose_norm (s m : ℕ) :
    ‖(((s + 1).choose (m + 2) : ℕ) : ℤ_[p])‖ ≤ ‖((s + 1 : ℕ) : ℤ_[p])‖ * (p : ℝ) ^ ((m : ℤ) + 1) := by
  have key : ((s + 1 : ℕ) : ℤ_[p]) * ((s.choose (m + 1) : ℕ) : ℤ_[p]) =
      (((s + 1).choose (m + 2) : ℕ) : ℤ_[p]) * ((m + 2 : ℕ) : ℤ_[p]) := by
    exact_mod_cast Nat.add_one_mul_choose_eq s (m + 1)
  have hn := normNat_ge p (m + 2) (by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpos : 0 < ‖((m + 2 : ℕ) : ℤ_[p])‖ := lt_of_lt_of_le (by positivity) hn
  have e : ‖(((s + 1).choose (m + 2) : ℕ) : ℤ_[p])‖ * ‖((m + 2 : ℕ) : ℤ_[p])‖ ≤
      ‖((s + 1 : ℕ) : ℤ_[p])‖ := by
    rw [← norm_mul, ← key, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  have h3 : ‖(((s + 1).choose (m + 2) : ℕ) : ℤ_[p])‖ ≤
      ‖((s + 1 : ℕ) : ℤ_[p])‖ / ‖((m + 2 : ℕ) : ℤ_[p])‖ := by
    rw [le_div_iff₀ hpos]; exact e
  refine h3.trans ?_
  rw [div_le_iff₀ hpos]
  have hz : ((m : ℤ) + 1) + (-(((m + 2 : ℕ) : ℤ) - 1)) = 0 := by push_cast; ring
  calc ‖((s + 1 : ℕ) : ℤ_[p])‖
      = ‖((s + 1 : ℕ) : ℤ_[p])‖ * ((p : ℝ) ^ ((m : ℤ) + 1) * (p : ℝ) ^ (-(((m + 2 : ℕ) : ℤ) - 1))) := by
        rw [← zpow_add₀ hp0.ne', hz, zpow_zero, mul_one]
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hn (by positivity)

lemma one_pow_apply {ι : Type} (n : ℕ) (L : Module.End ℤ_[p] (Lat p ι)) (t : ℕ) (x : Lat p ι) :
    (One p n L ^ t) x = ∑ m ∈ Finset.range (t + 1),
      (((t.choose m : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (n * m)) • (L ^ m) x := by
  have hc : Commute (((p : ℤ_[p]) ^ n) • L) 1 := Commute.one_right _
  rw [One, add_comm, hc.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_pow, mul_one, Module.End.mul_apply, Module.End.natCast_apply, smul_pow, map_nsmul,
    LinearMap.smul_apply, ← pow_mul, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul]

theorem mat3 : CongruencePowerNormBound p := by
  intro h L k t x i
  rw [one_pow_apply, Finset.sum_apply]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  cases t with
  | zero => simp
  | succ s =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Pi.smul_apply, smul_eq_mul, Nat.choose_zero_right,
      mul_zero, pow_zero, mul_one, Module.End.one_apply, Nat.cast_one, one_mul]
    have hsimp : ∀ (S a b : ℤ_[p]), S + a + b - b - a = S := by intros; ring
    have e1 : (((s + 1).choose (0 + 1) : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ ((k + 2) * (0 + 1)) *
        (L ^ (0 + 1)) x i = ((s + 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (k + 2) * L x i := by simp
    rw [e1, hsimp]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro m _
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
    rw [norm_mul, norm_mul, PadicInt.norm_p_pow]
    calc ‖(((s + 1).choose (m + 1 + 1) : ℕ) : ℤ_[p])‖ * (p : ℝ) ^ (-(((k + 2) * (m + 1 + 1) : ℕ) : ℤ)) *
          ‖(L ^ (m + 1 + 1)) x i‖
        ≤ ‖(((s + 1).choose (m + 2) : ℕ) : ℤ_[p])‖ * (p : ℝ) ^ (-(((k + 2) * (m + 1 + 1) : ℕ) : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
      _ ≤ (‖((s + 1 : ℕ) : ℤ_[p])‖ * (p : ℝ) ^ ((m : ℤ) + 1)) *
            (p : ℝ) ^ (-(((k + 2) * (m + 1 + 1) : ℕ) : ℤ)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (choose_norm p s m) (by positivity)
      _ = ‖((s + 1 : ℕ) : ℤ_[p])‖ * (p : ℝ) ^ (((m : ℤ) + 1) + (-(((k + 2) * (m + 1 + 1) : ℕ) : ℤ))) := by
          rw [mul_assoc, ← zpow_add₀ hp0.ne']
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          apply zpow_le_zpow_right₀ hp1
          push_cast
          nlinarith [Int.natCast_nonneg k, Int.natCast_nonneg m, mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg m)]
end
end AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
