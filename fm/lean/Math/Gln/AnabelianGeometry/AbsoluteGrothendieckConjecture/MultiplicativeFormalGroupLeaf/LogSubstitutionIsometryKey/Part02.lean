import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.LogTermNorms

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

open MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

def scaledLogSeries (K : Type*) [Field K] (p n : ℕ) : MvPowerSeries (Fin 1) K :=
  fun I => if I 0 = 0 then 0 else (-1 : K) ^ (I 0 + 1) * (p : K) ^ n / (I 0 : K)

def scaledLogLeadingTerm (K : Type*) [Field K] (p n : ℕ) : MvPowerSeries (Fin 1) K :=
  fun I => if I 0 = p ^ (n + 1) then
    (-1 : K) ^ (p ^ (n + 1) + 1) * (p : K) ^ n / ((p ^ (n + 1) : ℕ) : K) else 0

theorem finsupp_fin_one_eq_single₅ (I : Fin 1 →₀ ℕ) : I = Finsupp.single 0 (I 0) :=
  Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; simp

theorem finsupp_fin_one_prod_const_pow (c : ℝ) (t : Fin 1 →₀ ℕ) :
    t.prod (fun (i : Fin 1) (k : ℕ) => (fun _ : Fin 1 => c) i ^ k) = c ^ t 0 := by
  conv_lhs => rw [finsupp_fin_one_eq_single₅ t]
  rw [Finsupp.prod_single_index (by simp)]

theorem coeff_scaledLogSeries {K : Type*} [Field K] (p n : ℕ) (t : Fin 1 →₀ ℕ) :
    coeff t (scaledLogSeries K p n) =
      if t 0 = 0 then 0 else (-1 : K) ^ (t 0 + 1) * (p : K) ^ n / (t 0 : K) := rfl

theorem coeff_scaledLogLeadingTerm {K : Type*} [Field K] (p n : ℕ) (t : Fin 1 →₀ ℕ) :
    coeff t (scaledLogLeadingTerm K p n) = if t 0 = p ^ (n + 1) then
      (-1 : K) ^ (p ^ (n + 1) + 1) * (p : K) ^ n / ((p ^ (n + 1) : ℕ) : K) else 0 := rfl

theorem norm_neg_one_pow_mul {K : Type*} [NormedField K] (j : ℕ) (x : K) :
    ‖(-1 : K) ^ j * x‖ = ‖x‖ := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

theorem norm_prime_pow_div_natCast_le {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ}
    (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (n k : ℕ) (hk : 1 ≤ k) :
    ‖(p : K) ^ n / (k : K)‖ ≤ k := by
  obtain ⟨v, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := k) (by omega) p hp.one_lt.ne'
  have hlt : ‖(p : K)‖ < 1 := by
    rw [hpK]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hc1 : (1 : ℝ) ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hk
    · exact_mod_cast h
  have hP1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have : (((p ^ v * c : ℕ)) : K) = (p : K) ^ v * (c : K) := by push_cast; ring
  rw [this, norm_div, norm_mul, norm_pow, norm_pow, norm_natCast_eq_one_of_not_prime_dvd hp hlt hc, hpK, mul_one,
    inv_pow, inv_pow, div_inv_eq_mul]
  have h1 : ((p : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP1)
  have h3 : (0 : ℝ) ≤ (p : ℝ) ^ v := by positivity
  have h2 : (p : ℝ) ^ v ≤ ((p ^ v * c : ℕ) : ℝ) := by
    push_cast; nlinarith
  calc ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ v ≤ 1 * (p : ℝ) ^ v := mul_le_mul_of_nonneg_right h1 h3
    _ ≤ _ := by rw [one_mul]; exact h2

theorem levelRadius_nonneg₂ (p n : ℕ) : 0 ≤ levelRadius p n := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem contractionBound_nonneg (p : ℕ) : 0 ≤ contractionBound p := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem scaledLogSeries_tate {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ}
    (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ) :
    scaledLogSeries K p n ∈ tateAlgebraEqualRadius K 1 (levelRadius p n) := by
  show MvPowerSeries.IsRestricted _ _
  unfold MvPowerSeries.IsRestricted
  have hr0 := levelRadius_nonneg₂ p n
  have hr1 := (levelRadius_bounds hp n).2
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) * levelRadius p n ^ k) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  have hinj : Function.Injective (fun t : Fin 1 →₀ ℕ => t 0) := fun a b h => by
    rw [finsupp_fin_one_eq_single₅ a, finsupp_fin_one_eq_single₅ b]
    simp only at h
    rw [h]
  have hmap : Tendsto (fun t : Fin 1 →₀ ℕ => t 0) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite
  refine squeeze_zero (fun t => ?_) (fun t => ?_) (hlim.comp hmap)
  · rw [finsupp_fin_one_prod_const_pow]; exact mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)
  · rw [finsupp_fin_one_prod_const_pow, coeff_scaledLogSeries]
    simp only [Function.comp]
    split_ifs with h0
    · rw [norm_zero, zero_mul]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)
    · rw [mul_div_assoc, norm_neg_one_pow_mul]
      exact mul_le_mul_of_nonneg_right (norm_prime_pow_div_natCast_le hp hpK n (t 0) (by omega))
        (pow_nonneg hr0 _)

theorem gauss_err {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ) :
    polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (scaledLogSeries K p n - scaledLogLeadingTerm K p n) ≤ contractionBound p := by
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  apply ciSup_le
  intro t
  beta_reduce
  rw [finsupp_fin_one_prod_const_pow, map_sub, coeff_scaledLogSeries, coeff_scaledLogLeadingTerm]
  have hth := contractionBound_nonneg p
  by_cases h0 : t 0 = 0
  · have hq : t 0 ≠ p ^ (n + 1) := by
      rw [h0]; exact (pow_pos hp.pos _).ne
    rw [if_pos h0, if_neg hq, sub_zero, norm_zero, zero_mul]; exact hth
  · by_cases hq : t 0 = p ^ (n + 1)
    · rw [if_neg h0, if_pos hq, hq, sub_self, norm_zero, zero_mul]; exact hth
    · rw [if_neg h0, if_neg hq, sub_zero, mul_div_assoc, norm_neg_one_pow_mul]
      exact scaledLogSeries_norm hp hp3 hpK n (t 0) (by omega) hq

theorem gauss_lead {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ}
    (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ) :
    polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (scaledLogLeadingTerm K p n) = 1 := by
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  have hr0 := levelRadius_nonneg₂ p n
  have hval : ∀ t : Fin 1 →₀ ℕ, ‖coeff t (scaledLogLeadingTerm K p n)‖ *
      t.prod (fun (i : Fin 1) (k : ℕ) => (fun _ : Fin 1 => levelRadius p n) i ^ k) =
      if t 0 = p ^ (n + 1) then 1 else 0 := by
    intro t
    rw [finsupp_fin_one_prod_const_pow, coeff_scaledLogLeadingTerm]
    split_ifs with hq
    · rw [mul_div_assoc, norm_neg_one_pow_mul, hq]; exact scaledLogSeries_norm_q hp hpK n
    · rw [norm_zero, zero_mul]
  beta_reduce
  simp_rw [hval]
  apply le_antisymm
  · apply ciSup_le
    intro t
    split_ifs <;> norm_num
  · have hbdd : BddAbove (Set.range fun t : Fin 1 →₀ ℕ => if t 0 = p ^ (n + 1) then (1 : ℝ) else 0) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      dsimp only
      split_ifs <;> norm_num
    refine le_ciSup_of_le hbdd (Finsupp.single 0 (p ^ (n + 1))) ?_
    simp

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
