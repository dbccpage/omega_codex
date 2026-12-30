import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionBounds

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem expConvergenceRadius_pos₂ (p : ℕ) [Fact p.Prime] : 0 < expConvergenceRadius p :=
  Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem expConvergenceRadius_lt_one₂ (p : ℕ) [Fact p.Prime] : expConvergenceRadius p < 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine Real.rpow_lt_one_of_one_lt_of_neg hp ?_
  have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  exact div_neg_of_neg_of_pos (by norm_num) this

theorem one_le_norm_natCast_of_coprime (S : W4Base p Cp G) {m : ℕ} (hm : Nat.Coprime p m) : 1 ≤ ‖(m : Cp)‖ := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hm
  have hc : (a : Cp) * (p : Cp) + (b : Cp) * (m : Cp) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Cp) hab
  have hp : ‖(p : Cp)‖ = (p : ℝ)⁻¹ := S.norm_p
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h1 := IsUltrametricDist.norm_add_le_max ((a : Cp) * (p : Cp)) ((b : Cp) * (m : Cp))
  rw [hc, norm_one, norm_mul, norm_mul, hp] at h1
  have ha := IsUltrametricDist.norm_intCast_le_one Cp a
  have hb := IsUltrametricDist.norm_intCast_le_one Cp b
  by_contra hlt
  push Not at hlt
  have e1 : ‖(a : Cp)‖ * (p : ℝ)⁻¹ < 1 :=
    (mul_le_of_le_one_left (by positivity) ha).trans_lt hp1
  have e2 : ‖(b : Cp)‖ * ‖(m : Cp)‖ < 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt hlt
  have := max_lt e1 e2
  linarith

theorem norm_fact_ge (S : W4Base p Cp G) {n : ℕ} (hn : 1 ≤ n) :
    expConvergenceRadius p ^ (n - 1) ≤ ‖((n.factorial : ℕ) : Cp)‖ := by
  have hpr : p.Prime := Fact.out
  set m := n.factorial with hmdef
  have hm0 : m ≠ 0 := Nat.factorial_ne_zero n
  set v := m.factorization p with hv
  have hsplit : p ^ v * (m / p ^ v) = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : Nat.Coprime p (m / p ^ v) := Nat.coprime_ordCompl hpr hm0
  have hnorm : ‖(m : Cp)‖ = (p : ℝ)⁻¹ ^ v * ‖((m / p ^ v : ℕ) : Cp)‖ := by
    conv_lhs => rw [← hsplit]
    rw [Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, S.norm_p]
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
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_norm_natCast_of_coprime S hcop) (by positivity)

theorem norm_fact_ge' (S : W4Base p Cp G) (n : ℕ) :
    expConvergenceRadius p ^ n ≤ ‖((n.factorial : ℕ) : Cp)‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine le_trans ?_ (norm_fact_ge S hn)
    exact pow_le_pow_of_le_one (expConvergenceRadius_pos₂ p).le (expConvergenceRadius_lt_one₂ p).le (Nat.sub_le n 1)

theorem norm_pow_div_factorial_le₂ (S : W4Base p Cp G) (b : Cp) (n : ℕ) :
    ‖b ^ n / ((n.factorial : ℕ) : Cp)‖ ≤ (‖b‖ / expConvergenceRadius p) ^ n := by
  have hf := norm_fact_ge' S n
  have hpos : 0 < expConvergenceRadius p ^ n := pow_pos (expConvergenceRadius_pos₂ p) n
  rw [norm_div, norm_pow, div_pow]
  exact div_le_div_of_nonneg_left (by positivity) hpos hf

theorem norm_pow_div_factorial_lt_one (S : W4Base p Cp G) {b : Cp} (hb : ‖b‖ < expConvergenceRadius p) {n : ℕ} (hn : 1 ≤ n) :
    ‖b ^ n / ((n.factorial : ℕ) : Cp)‖ < 1 := by
  have hf := norm_fact_ge S (n := n) hn
  have hom := expConvergenceRadius_pos₂ p
  have hpos : 0 < expConvergenceRadius p ^ (n - 1) := pow_pos hom _
  rw [norm_div, norm_pow, div_lt_one (hpos.trans_le hf)]
  have hbn : ‖b‖ ^ n < expConvergenceRadius p ^ n := pow_lt_pow_left₀ hb (norm_nonneg _) (by omega)
  have : expConvergenceRadius p ^ n ≤ expConvergenceRadius p ^ (n - 1) :=
    pow_le_pow_of_le_one hom.le (expConvergenceRadius_lt_one₂ p).le (Nat.sub_le n 1)
  linarith

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
