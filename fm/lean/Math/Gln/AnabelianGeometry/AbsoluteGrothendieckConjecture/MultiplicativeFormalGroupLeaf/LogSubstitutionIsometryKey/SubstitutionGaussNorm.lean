import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.Part02

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

open MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℝ}

theorem isNonarchimedean_norm_fun : IsNonarchimedean (fun a : K => ‖a‖) :=
  fun a b => IsUltrametricDist.norm_add_le_max a b

theorem hasGaussNorm_of_mem_oneVarTateAlgebra {f : MvPowerSeries (Fin 1) K} (hf : f ∈ tateAlgebraEqualRadius K 1 r) :
    HasGaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r) f :=
  Filter.Tendsto.bddAbove_range_of_cofinite hf

theorem oneVarGaussNorm_nonneg (f : MvPowerSeries (Fin 1) K) :
    0 ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f :=
  gaussNorm_nonneg _ _ f (fun _ => norm_nonneg _)

theorem norm_coeff_mul_pow_le_oneVarGaussNorm {f : MvPowerSeries (Fin 1) K}
    (hf : f ∈ tateAlgebraEqualRadius K 1 r) (t : Fin 1 →₀ ℕ) :
    ‖coeff t f‖ * r ^ t 0 ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  have := le_gaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r) f (hasGaussNorm_of_mem_oneVarTateAlgebra hf) t
  rw [finsupp_fin_one_prod_const_pow] at this
  exact this

theorem oneVarGaussNorm_mul_le (hr : 0 ≤ r) {f g : MvPowerSeries (Fin 1) K}
    (hf : f ∈ tateAlgebraEqualRadius K 1 r) (hg : g ∈ tateAlgebraEqualRadius K 1 r) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (f * g) ≤
      polyradiusGaussNorm (fun _ : Fin 1 => r) f * polyradiusGaussNorm (fun _ : Fin 1 => r) g :=
  gaussNorm_mul_le _ _ f g (fun _ => hr) (fun _ => norm_nonneg _) (fun a b => (norm_mul a b).le)
    isNonarchimedean_norm_fun norm_zero (hasGaussNorm_of_mem_oneVarTateAlgebra hf) (hasGaussNorm_of_mem_oneVarTateAlgebra hg)

theorem oneVarGaussNorm_add_le_max (hr : 0 ≤ r) {f g : MvPowerSeries (Fin 1) K}
    (hf : f ∈ tateAlgebraEqualRadius K 1 r) (hg : g ∈ tateAlgebraEqualRadius K 1 r) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (f + g) ≤
      max (polyradiusGaussNorm (fun _ : Fin 1 => r) f) (polyradiusGaussNorm (fun _ : Fin 1 => r) g) :=
  gaussNorm_add_le_max _ _ f g (fun _ => hr) (fun _ => norm_nonneg _) isNonarchimedean_norm_fun
    (hasGaussNorm_of_mem_oneVarTateAlgebra hf) (hasGaussNorm_of_mem_oneVarTateAlgebra hg)

theorem oneVarGaussNorm_one_le :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (1 : MvPowerSeries (Fin 1) K) ≤ 1 := by
  unfold polyradiusGaussNorm gaussNorm
  apply ciSup_le
  intro t
  beta_reduce
  rw [finsupp_fin_one_prod_const_pow, coeff_one]
  split_ifs with h
  · rw [h]; simp
  · simp

theorem gauss_pow_le_one (hr : 0 ≤ r) {b : MvPowerSeries (Fin 1) K}
    (hb : b ∈ tateAlgebraEqualRadius K 1 r) (hb1 : polyradiusGaussNorm (fun _ : Fin 1 => r) b ≤ 1) :
    ∀ d : ℕ, polyradiusGaussNorm (fun _ : Fin 1 => r) (b ^ d) ≤ 1
  | 0 => by rw [pow_zero]; exact oneVarGaussNorm_one_le
  | d + 1 => by
      rw [pow_succ]
      refine (oneVarGaussNorm_mul_le hr (pow_mem hb d) hb).trans ?_
      have h1 := gauss_pow_le_one hr hb hb1 d
      have h0 := oneVarGaussNorm_nonneg (r := r) (b ^ d)
      nlinarith [oneVarGaussNorm_nonneg (r := r) b]

theorem gauss_pow_sub (hr : 0 ≤ r) {a b : MvPowerSeries (Fin 1) K}
    (ha : a ∈ tateAlgebraEqualRadius K 1 r) (hb : b ∈ tateAlgebraEqualRadius K 1 r)
    (ha1 : polyradiusGaussNorm (fun _ : Fin 1 => r) a ≤ 1) (hb1 : polyradiusGaussNorm (fun _ : Fin 1 => r) b ≤ 1) :
    ∀ d : ℕ, polyradiusGaussNorm (fun _ : Fin 1 => r) (a ^ d - b ^ d) ≤
      polyradiusGaussNorm (fun _ : Fin 1 => r) (a - b)
  | 0 => by
      rw [pow_zero, pow_zero, sub_self]
      unfold polyradiusGaussNorm
      rw [gaussNorm_zero _ _ norm_zero]
      exact oneVarGaussNorm_nonneg _
  | d + 1 => by
      have hE : a ^ (d + 1) - b ^ (d + 1) = a ^ d * (a - b) + (a ^ d - b ^ d) * b := by ring
      rw [hE]
      have hab : a - b ∈ tateAlgebraEqualRadius K 1 r := sub_mem ha hb
      have hd : a ^ d - b ^ d ∈ tateAlgebraEqualRadius K 1 r := sub_mem (pow_mem ha d) (pow_mem hb d)
      refine (oneVarGaussNorm_add_le_max hr (mul_mem (pow_mem ha d) hab) (mul_mem hd hb)).trans ?_
      apply max_le
      · refine (oneVarGaussNorm_mul_le hr (pow_mem ha d) hab).trans ?_
        have h1 := gauss_pow_le_one hr ha ha1 d
        have h0 := oneVarGaussNorm_nonneg (r := r) (a - b)
        nlinarith [oneVarGaussNorm_nonneg (r := r) (a ^ d)]
      · refine (oneVarGaussNorm_mul_le hr hd hb).trans ?_
        have h1 := gauss_pow_sub hr ha hb ha1 hb1 d
        have h0 := oneVarGaussNorm_nonneg (r := r) (a ^ d - b ^ d)
        nlinarith [oneVarGaussNorm_nonneg (r := r) b, oneVarGaussNorm_nonneg (r := r) (a - b)]

theorem hasSubst_fin_one_of_constantCoeff_zero {a : MvPowerSeries (Fin 1) K} (ha0 : constantCoeff a = 0) :
    HasSubst (fun _ : Fin 1 => a) :=
  hasSubst_of_constantCoeff_zero fun _ => ha0

theorem finsupp_fin_one_prod_series_pow (a : MvPowerSeries (Fin 1) K) (d : Fin 1 →₀ ℕ) :
    (d.prod fun (_ : Fin 1) (k : ℕ) => a ^ k) = a ^ d 0 := by
  conv_lhs => rw [finsupp_fin_one_eq_single₅ d]
  rw [Finsupp.prod_single_index (by simp)]

theorem coeff_subst_fin_one_eq_finsum {a : MvPowerSeries (Fin 1) K} (ha0 : constantCoeff a = 0)
    (f : MvPowerSeries (Fin 1) K) (e : Fin 1 →₀ ℕ) :
    coeff e (subst (fun _ : Fin 1 => a) f) =
      ∑ᶠ d : Fin 1 →₀ ℕ, coeff d f • coeff e (a ^ d 0) := by
  rw [coeff_subst (hasSubst_fin_one_of_constantCoeff_zero ha0)]
  simp_rw [finsupp_fin_one_prod_series_pow]

theorem subst_finite {a : MvPowerSeries (Fin 1) K} (ha0 : constantCoeff a = 0)
    (f : MvPowerSeries (Fin 1) K) (e : Fin 1 →₀ ℕ) :
    (Function.support fun d : Fin 1 →₀ ℕ => coeff d f • coeff e (a ^ d 0)).Finite := by
  have := coeff_subst_finite (hasSubst_fin_one_of_constantCoeff_zero ha0) f e
  simp_rw [finsupp_fin_one_prod_series_pow] at this
  exact this

theorem gauss_subst_sub (hr : 0 ≤ r) {a b : MvPowerSeries (Fin 1) K}
    (ha : a ∈ tateAlgebraEqualRadius K 1 r) (hb : b ∈ tateAlgebraEqualRadius K 1 r)
    (ha0 : constantCoeff a = 0) (hb0 : constantCoeff b = 0)
    (ha1 : polyradiusGaussNorm (fun _ : Fin 1 => r) a ≤ 1) (hb1 : polyradiusGaussNorm (fun _ : Fin 1 => r) b ≤ 1)
    (f : MvPowerSeries (Fin 1) K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ d, ‖coeff d f‖ ≤ M) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (subst (fun _ : Fin 1 => a) f - subst (fun _ : Fin 1 => b) f)
      ≤ M * polyradiusGaussNorm (fun _ : Fin 1 => r) (a - b) := by
  unfold polyradiusGaussNorm gaussNorm
  apply ciSup_le
  intro e
  beta_reduce
  rw [finsupp_fin_one_prod_const_pow, map_sub, coeff_subst_fin_one_eq_finsum ha0, coeff_subst_fin_one_eq_finsum hb0,
    ← finsum_sub_distrib (subst_finite ha0 f e) (subst_finite hb0 f e)]
  have hfin : (Function.support fun d : Fin 1 →₀ ℕ =>
      coeff d f • coeff e (a ^ d 0) - coeff d f • coeff e (b ^ d 0)).Finite :=
    ((subst_finite ha0 f e).union (subst_finite hb0 f e)).subset
      (Function.support_sub _ _)
  rw [finsum_eq_sum _ hfin]
  have hre : 0 ≤ r ^ e 0 := pow_nonneg hr _
  have hG := oneVarGaussNorm_nonneg (r := r) (a - b)
  rcases hre.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact mul_nonneg hM hG
  · have hterm : ∀ d ∈ hfin.toFinset,
        ‖coeff d f • coeff e (a ^ d 0) - coeff d f • coeff e (b ^ d 0)‖ ≤
          M * (polyradiusGaussNorm (fun _ : Fin 1 => r) (a - b) / r ^ e 0) := by
      intro d _
      rw [← smul_sub, ← map_sub, norm_smul]
      have hc := norm_coeff_mul_pow_le_oneVarGaussNorm (sub_mem (pow_mem ha (d 0)) (pow_mem hb (d 0))) e
      have hp := gauss_pow_sub hr ha hb ha1 hb1 (d 0)
      have h2 : ‖coeff e (a ^ d 0 - b ^ d 0)‖ ≤
          polyradiusGaussNorm (fun _ : Fin 1 => r) (a - b) / r ^ e 0 := by
        rw [le_div_iff₀ hpos]; linarith
      exact mul_le_mul (hf d) h2 (norm_nonneg _) hM
    have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hM (div_nonneg hG hre)) hterm
    calc _ ≤ M * (polyradiusGaussNorm (fun _ : Fin 1 => r) (a - b) / r ^ e 0) * r ^ e 0 :=
          mul_le_mul_of_nonneg_right hsum hre
      _ = M * polyradiusGaussNorm (fun _ : Fin 1 => r) (a - b) := by field_simp
      _ = _ := rfl

theorem gauss_subst_le (hr : 0 ≤ r) {a : MvPowerSeries (Fin 1) K}
    (ha : a ∈ tateAlgebraEqualRadius K 1 r) (ha0 : constantCoeff a = 0)
    (ha1 : polyradiusGaussNorm (fun _ : Fin 1 => r) a ≤ 1)
    (f : MvPowerSeries (Fin 1) K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ d, ‖coeff d f‖ ≤ M) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (subst (fun _ : Fin 1 => a) f) ≤ M := by
  unfold polyradiusGaussNorm gaussNorm
  apply ciSup_le
  intro e
  beta_reduce
  rw [finsupp_fin_one_prod_const_pow, coeff_subst_fin_one_eq_finsum ha0, finsum_eq_sum _ (subst_finite ha0 f e)]
  have hre : 0 ≤ r ^ e 0 := pow_nonneg hr _
  rcases hre.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact hM
  · have hterm : ∀ d ∈ (subst_finite ha0 f e).toFinset,
        ‖coeff d f • coeff e (a ^ d 0)‖ ≤ M * (1 / r ^ e 0) := by
      intro d _
      rw [norm_smul]
      have hc := norm_coeff_mul_pow_le_oneVarGaussNorm (pow_mem ha (d 0)) e
      have hp := gauss_pow_le_one hr ha ha1 (d 0)
      have h2 : ‖coeff e (a ^ d 0)‖ ≤ 1 / r ^ e 0 := by
        rw [le_div_iff₀ hpos]; linarith
      exact mul_le_mul (hf d) h2 (norm_nonneg _) hM
    have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hM (div_nonneg zero_le_one hre)) hterm
    calc _ ≤ M * (1 / r ^ e 0) * r ^ e 0 := mul_le_mul_of_nonneg_right hsum hre
      _ = _ := by field_simp

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
