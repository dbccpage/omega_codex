import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantBound.FactorialNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantBound.UnitPartRelation

namespace AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.UniformSenBounds.Core MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CharZero L]

theorem one_le_norm_natCast_of_coprime₃ (hp : ‖(p : L)‖ = (p : ℝ)⁻¹) {m : ℕ} (hm : Nat.Coprime p m) :
    1 ≤ ‖(m : L)‖ := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hm
  have hc : (a : L) * (p : L) + (b : L) * (m : L) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → L) hab
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h1 := IsUltrametricDist.norm_add_le_max ((a : L) * (p : L)) ((b : L) * (m : L))
  rw [hc, norm_one, norm_mul, norm_mul, hp] at h1
  have ha := IsUltrametricDist.norm_intCast_le_one L a
  have hb := IsUltrametricDist.norm_intCast_le_one L b
  by_contra hlt
  push Not at hlt
  have e1 : ‖(a : L)‖ * (p : ℝ)⁻¹ < 1 :=
    (mul_le_of_le_one_left (by positivity) ha).trans_lt hp1
  have e2 : ‖(b : L)‖ * ‖(m : L)‖ < 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt hlt
  have := max_lt e1 e2
  linarith

theorem expConvergenceRadius_pow_le_norm_factorial₂ (hp : ‖(p : L)‖ = (p : ℝ)⁻¹) {n : ℕ} (hn : 1 ≤ n) :
    expConvergenceRadius p ^ (n - 1) ≤ ‖((n.factorial : ℕ) : L)‖ := by
  have hpr : p.Prime := Fact.out
  set m := n.factorial with hmdef
  have hm0 : m ≠ 0 := Nat.factorial_ne_zero n
  set v := m.factorization p with hv
  have hsplit : p ^ v * (m / p ^ v) = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : Nat.Coprime p (m / p ^ v) := Nat.coprime_ordCompl hpr hm0
  have hnorm : ‖(m : L)‖ = (p : ℝ)⁻¹ ^ v * ‖((m / p ^ v : ℕ) : L)‖ := by
    conv_lhs => rw [← hsplit]
    rw [Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, hp]
  have hv' : v = padicValNat p m := by rw [hv, Nat.factorization_def m hpr]
  have hleg : (p - 1) * v < n := by
    rw [hv']; exact sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega)
  have hpR : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlegR : ((p : ℝ) - 1) * (v : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have : (p - 1) * v ≤ n - 1 := by omega
    have h2 : (((p - 1 : ℕ) : ℝ)) * (v : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub hpr.one_le, Nat.cast_one] at h2
  have hom : expConvergenceRadius p ^ (n - 1) ≤ (p : ℝ)⁻¹ ^ v := by
    unfold expConvergenceRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le hpR.le ?_
    rw [neg_div, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, one_mul, le_div_iff₀ hp1]
    linarith
  rw [hnorm]
  calc expConvergenceRadius p ^ (n - 1) ≤ (p : ℝ)⁻¹ ^ v := hom
    _ = (p : ℝ)⁻¹ ^ v * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_norm_natCast_of_coprime₃ hp hcop) (by positivity)

theorem fact_ge' (hp : ‖(p : L)‖ = (p : ℝ)⁻¹) (n : ℕ) :
    expConvergenceRadius p ^ n ≤ ‖((n.factorial : ℕ) : L)‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine le_trans ?_ (expConvergenceRadius_pow_le_norm_factorial₂ hp hn)
    exact pow_le_pow_of_le_one (expConvergenceRadius_pos₂ p).le (expConvergenceRadius_lt_one₂ p).le (Nat.sub_le n 1)

theorem norm_pow_div_factorial_le₃ (hp : ‖(p : L)‖ = (p : ℝ)⁻¹) (b : L) (n : ℕ) :
    ‖b ^ n / ((n.factorial : ℕ) : L)‖ ≤ (‖b‖ / expConvergenceRadius p) ^ n := by
  have hf := fact_ge' hp (L := L) n
  have hpos : 0 < expConvergenceRadius p ^ n := pow_pos (expConvergenceRadius_pos₂ p) n
  rw [norm_div, norm_pow, div_pow]
  exact div_le_div_of_nonneg_left (by positivity) hpos hf

theorem fact_pow_le (hp : ‖(p : L)‖ = (p : ℝ)⁻¹) (r : ℕ) :
    ‖(((p ^ r).factorial : ℕ) : L)‖ ≤ expConvergenceRadius p ^ (p ^ r - 1) := by
  have hpr : p.Prime := Fact.out
  set m := (p ^ r).factorial with hmdef
  set v := m.factorization p with hv
  have hsplit : p ^ v * (m / p ^ v) = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hnorm : ‖(m : L)‖ = (p : ℝ)⁻¹ ^ v * ‖((m / p ^ v : ℕ) : L)‖ := by
    conv_lhs => rw [← hsplit]
    rw [Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, hp]
  have hv' : v = padicValNat p m := by rw [hv, Nat.factorization_def m hpr]
  have hleg : (p - 1) * v = p ^ r - 1 := by rw [hv']; exact val_fact_pow r
  have hpR : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlegR : ((p : ℝ) - 1) * (v : ℝ) = ((p ^ r - 1 : ℕ) : ℝ) := by
    have h2 : (((p - 1 : ℕ) : ℝ)) * (v : ℝ) = ((p ^ r - 1 : ℕ) : ℝ) := by exact_mod_cast hleg
    rwa [Nat.cast_sub hpr.one_le, Nat.cast_one] at h2
  have hom : (p : ℝ)⁻¹ ^ v = expConvergenceRadius p ^ (p ^ r - 1) := by
    unfold expConvergenceRadius
    rw [← Real.rpow_natCast (x := (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))), ← Real.rpow_mul (by positivity),
      inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← hlegR]
    congr 1
    field_simp
  rw [hnorm, ← hom]
  calc (p : ℝ)⁻¹ ^ v * ‖((m / p ^ v : ℕ) : L)‖ ≤ (p : ℝ)⁻¹ ^ v * 1 :=
        mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one L _) (by positivity)
    _ = (p : ℝ)⁻¹ ^ v := mul_one _

theorem exp_big (hp : ‖(p : L)‖ = (p : ℝ)⁻¹) {x : ℝ} (hx : expConvergenceRadius p < x) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ b : L, x ≤ ‖b‖ → 1 < ‖b ^ N / ((N.factorial : ℕ) : L)‖ := by
  have hpr : p.Prime := Fact.out
  have hom := expConvergenceRadius_pos₂ p
  set q := x / expConvergenceRadius p with hq
  have hq1 : 1 < q := by rw [hq, one_lt_div hom]; exact hx
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (expConvergenceRadius p)⁻¹ hq1
  set N := p ^ k with hN
  have hkN : k ≤ N := (Nat.lt_pow_self hpr.one_lt).le
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ hpr.pos
  refine ⟨N, hN1, fun b hb => ?_⟩
  have hf := fact_pow_le hp (L := L) k
  have hfpos : 0 < ‖(((p ^ k).factorial : ℕ) : L)‖ := by
    rw [norm_pos_iff]; exact_mod_cast Nat.factorial_ne_zero _
  have hqN : q ^ k ≤ q ^ N := pow_le_pow_right₀ hq1.le hkN
  have hbN : x ^ N = expConvergenceRadius p * q ^ N * expConvergenceRadius p ^ (N - 1) := by
    have : x = q * expConvergenceRadius p := by rw [hq, div_mul_cancel₀ _ hom.ne']
    rw [this, mul_pow]
    have h2 : expConvergenceRadius p ^ N = expConvergenceRadius p * expConvergenceRadius p ^ (N - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h2]; ring
  rw [norm_div, norm_pow, lt_div_iff₀ hfpos, one_mul]
  calc ‖(((p ^ k).factorial : ℕ) : L)‖ ≤ expConvergenceRadius p ^ (N - 1) := hf
    _ = 1 * expConvergenceRadius p ^ (N - 1) := (one_mul _).symm
    _ < expConvergenceRadius p * q ^ N * expConvergenceRadius p ^ (N - 1) := by
        refine mul_lt_mul_of_pos_right ?_ (pow_pos hom _)
        have : (expConvergenceRadius p)⁻¹ < q ^ N := lt_of_lt_of_le hk hqN
        calc (1 : ℝ) = expConvergenceRadius p * (expConvergenceRadius p)⁻¹ := (mul_inv_cancel₀ hom.ne').symm
          _ < expConvergenceRadius p * q ^ N := mul_lt_mul_of_pos_left this hom
    _ = x ^ N := hbN.symm
    _ ≤ ‖b‖ ^ N := pow_le_pow_left₀ (hom.trans hx).le hb N

end

end AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂
