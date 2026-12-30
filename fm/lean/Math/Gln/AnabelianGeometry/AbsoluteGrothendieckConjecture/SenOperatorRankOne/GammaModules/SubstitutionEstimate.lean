import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.Substitution

namespace AbsoluteGrothendieck.SenOperatorRankOne.A

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two Finsupp

noncomputable section

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]

theorem oneVarCoeff_bound_mul {r : ℝ} (hr : 0 < r) {h1 h2 : MvPowerSeries (Fin 1) Cp} {C1 C2 : ℝ}
    (b1 : ∀ m, ‖oneVarMvSeriesCoeff h1 m‖ * r ^ m ≤ C1) (b2 : ∀ m, ‖oneVarMvSeriesCoeff h2 m‖ * r ^ m ≤ C2) :
    ∀ m, ‖oneVarMvSeriesCoeff (h1 * h2) m‖ * r ^ m ≤ C1 * C2 := by
  intro m
  have hC1 : 0 ≤ C1 := (by positivity : (0 : ℝ) ≤ ‖oneVarMvSeriesCoeff h1 0‖ * r ^ 0).trans (b1 0)
  have hC2 : 0 ≤ C2 := (by positivity : (0 : ℝ) ≤ ‖oneVarMvSeriesCoeff h2 0‖ * r ^ 0).trans (b2 0)
  have hrm : 0 < r ^ m := pow_pos hr m
  rw [oneVarMvSeriesCoeff, coeff_single_mul_eq_sum_antidiagonal, ← le_div_iff₀ hrm]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg hC1 hC2) hrm.le) fun ij hij => ?_
  rw [le_div_iff₀ hrm, norm_mul]
  have hm : m = ij.1 + ij.2 := (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm
  rw [hm, pow_add]
  calc ‖coeff (single 0 ij.1) h1‖ * ‖coeff (single 0 ij.2) h2‖ * (r ^ ij.1 * r ^ ij.2) =
        (‖oneVarMvSeriesCoeff h1 ij.1‖ * r ^ ij.1) * (‖oneVarMvSeriesCoeff h2 ij.2‖ * r ^ ij.2) := by ring
    _ ≤ C1 * C2 := mul_le_mul (b1 _) (b2 _) (by positivity) hC1

theorem oneVarCoeff_bound_add {r : ℝ} {h1 h2 : MvPowerSeries (Fin 1) Cp} {C : ℝ}
    (hr : 0 ≤ r) (b1 : ∀ m, ‖oneVarMvSeriesCoeff h1 m‖ * r ^ m ≤ C) (b2 : ∀ m, ‖oneVarMvSeriesCoeff h2 m‖ * r ^ m ≤ C) :
    ∀ m, ‖oneVarMvSeriesCoeff (h1 + h2) m‖ * r ^ m ≤ C := by
  intro m
  rw [oneVarMvSeriesCoeff, map_add]
  calc ‖coeff (single 0 m) h1 + coeff (single 0 m) h2‖ * r ^ m
      ≤ max ‖oneVarMvSeriesCoeff h1 m‖ ‖oneVarMvSeriesCoeff h2 m‖ * r ^ m :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)
    _ ≤ C := by
        rw [max_mul_of_nonneg _ _ (by positivity)]
        exact max_le (b1 m) (b2 m)

theorem oneVarCoeff_X_eq_ite (m : ℕ) : oneVarMvSeriesCoeff (X 0 : MvPowerSeries (Fin 1) Cp) m = if m = 1 then 1 else 0 := by
  rw [oneVarMvSeriesCoeff, coeff_X]
  by_cases h : m = 1
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    exact h (by simpa using congrArg (fun I : Fin 1 →₀ ℕ => I 0) h')

theorem coeff_X_pow_fin_one (n m : ℕ) :
    oneVarMvSeriesCoeff ((X 0 : MvPowerSeries (Fin 1) Cp) ^ n) m = if m = n then 1 else 0 := by
  rw [oneVarMvSeriesCoeff, X_pow_eq, coeff_monomial]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    exact h (by simpa using congrArg (fun I : Fin 1 →₀ ℕ => I 0) h')

theorem gaussNorm_subst_sub_self_le (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (g : MvPowerSeries (Fin 1) Cp)
    (hg0 : constantCoeff g = 0) (hg1 : ∀ n, ‖oneVarMvSeriesCoeff g n‖ ≤ 1) (f : MvPowerSeries (Fin 1) Cp)
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (MvPowerSeries.subst (fun _ : Fin 1 => g) f - f) ≤
      polyradiusGaussNorm (fun _ : Fin 1 => r) (g - MvPowerSeries.X 0) / r *
        polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  set D := g - (X 0 : MvPowerSeries (Fin 1) Cp) with hD
  set G := polyradiusGaussNorm (fun _ : Fin 1 => r) D with hG
  have hcD : ∀ n, ‖oneVarMvSeriesCoeff D n‖ ≤ 1 := by
    intro n
    rw [hD, oneVarMvSeriesCoeff, map_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hg1 n) ?_)
    rw [norm_neg]
    have := oneVarCoeff_X_eq_ite (Cp := Cp) n
    rw [oneVarMvSeriesCoeff] at this
    rw [this]; split_ifs <;> simp
  have hDmem : D ∈ tateAlgebraEqualRadius Cp 1 r := by
    rw [mem_tateAlgebraEqualRadius_iff_tendsto]
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
    exact mul_le_of_le_one_left (by positivity) (hcD n)
  have bD : ∀ m, ‖oneVarMvSeriesCoeff D m‖ * r ^ m ≤ G := fun m => norm_oneVarCoeff_mul_pow_le_gaussNorm r D hDmem m
  have bg : ∀ m, ‖oneVarMvSeriesCoeff g m‖ * r ^ m ≤ r := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [oneVarMvSeriesCoeff, single_zero, coeff_zero_eq_constantCoeff_apply, hg0, norm_zero, zero_mul]
      exact hr0.le
    · calc ‖oneVarMvSeriesCoeff g m‖ * r ^ m ≤ 1 * r ^ m := mul_le_mul_of_nonneg_right (hg1 m) (by positivity)
        _ ≤ r := by rw [one_mul]; exact pow_le_of_le_one hr0.le hr1.le hm.ne'
  have bX : ∀ m, ‖oneVarMvSeriesCoeff (X 0 : MvPowerSeries (Fin 1) Cp) m‖ * r ^ m ≤ r := by
    intro m
    rw [oneVarCoeff_X_eq_ite]
    split_ifs with h
    · subst h; simp
    · simp; exact hr0.le
  have bgpow : ∀ n m, ‖oneVarMvSeriesCoeff (g ^ n) m‖ * r ^ m ≤ r ^ n := by
    intro n
    induction n with
    | zero =>
      intro m
      rw [pow_zero, pow_zero, oneVarMvSeriesCoeff, coeff_one]
      split_ifs with h
      · have : m = 0 := by simpa using congrArg (fun I : Fin 1 →₀ ℕ => I 0) h
        subst this; simp
      · simp
    | succ n ih =>
      intro m
      rw [pow_succ, pow_succ]
      exact oneVarCoeff_bound_mul hr0 ih bg m
  have bdiff : ∀ n, 1 ≤ n → ∀ m,
      ‖oneVarMvSeriesCoeff (g ^ n - (X 0 : MvPowerSeries (Fin 1) Cp) ^ n) m‖ * r ^ m ≤ r ^ (n - 1) * G := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simpa [hD] using bD
    | succ n hn ih =>
      have e : g ^ (n + 1) - (X 0 : MvPowerSeries (Fin 1) Cp) ^ (n + 1) =
          g ^ n * D + (g ^ n - (X 0) ^ n) * X 0 := by rw [hD]; ring
      rw [e]
      refine oneVarCoeff_bound_add hr0.le (oneVarCoeff_bound_mul hr0 (bgpow n) bD) ?_
      have h2 := oneVarCoeff_bound_mul hr0 ih bX
      intro m
      refine (h2 m).trans (le_of_eq ?_)
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp [pow_succ]
      ring
  have hG0 : 0 ≤ G := discGaussNorm_nonneg r D
  have hF0 : 0 ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f := discGaussNorm_nonneg r f
  have hC : 0 ≤ G / r * polyradiusGaussNorm (fun _ : Fin 1 => r) f := by positivity
  refine discGaussNorm_le_of_forall_coeff r _ hC _ fun m => ?_
  have hfm : oneVarMvSeriesCoeff f m =
      ∑ n ∈ Finset.range (m + 1), oneVarMvSeriesCoeff f n * oneVarMvSeriesCoeff ((X 0 : MvPowerSeries (Fin 1) Cp) ^ n) m := by
    simp_rw [coeff_X_pow_fin_one, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have hc : oneVarMvSeriesCoeff (subst (fun _ : Fin 1 => g) f - f) m =
      ∑ n ∈ Finset.range (m + 1), oneVarMvSeriesCoeff f n * oneVarMvSeriesCoeff (g ^ n - (X 0) ^ n) m := by
    have e1 : oneVarMvSeriesCoeff (subst (fun _ : Fin 1 => g) f - f) m =
        oneVarMvSeriesCoeff (subst (fun _ : Fin 1 => g) f) m - oneVarMvSeriesCoeff f m := map_sub (coeff _) _ _
    rw [e1, subst_c g hg0 hg1, hfm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← mul_sub]
    congr 1
  have hrm : 0 < r ^ m := pow_pos hr0 m
  rw [hc, ← le_div_iff₀ hrm]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hC hrm.le) fun n _ => ?_
  rw [le_div_iff₀ hrm, norm_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; exact hC
  have h1 := bdiff n hn m
  have h2 := norm_oneVarCoeff_mul_pow_le_gaussNorm r f hf n
  calc ‖oneVarMvSeriesCoeff f n‖ * ‖oneVarMvSeriesCoeff (g ^ n - X 0 ^ n) m‖ * r ^ m
      = ‖oneVarMvSeriesCoeff f n‖ * (‖oneVarMvSeriesCoeff (g ^ n - X 0 ^ n) m‖ * r ^ m) := by ring
    _ ≤ ‖oneVarMvSeriesCoeff f n‖ * (r ^ (n - 1) * G) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (‖oneVarMvSeriesCoeff f n‖ * r ^ n) * (G / r) := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        field_simp
        simp [pow_succ]
        ring
    _ ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f * (G / r) :=
        mul_le_mul_of_nonneg_right h2 (div_nonneg hG0 hr0.le)
    _ = G / r * polyradiusGaussNorm (fun _ : Fin 1 => r) f := by ring

end

end AbsoluteGrothendieck.SenOperatorRankOne.A
