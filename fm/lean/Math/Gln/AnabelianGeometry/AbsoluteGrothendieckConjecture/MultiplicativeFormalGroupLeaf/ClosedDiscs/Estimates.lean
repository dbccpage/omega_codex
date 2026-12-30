import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.PolydiscBundle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Properties

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ Filter Topology Finsupp

noncomputable section

section Basic

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]

def natEquivOneVarExponent : ℕ ≃ (Fin 1 →₀ ℕ) where
  toFun n := single 0 n
  invFun I := I 0
  left_inv n := by simp
  right_inv I := (finOne_eq_single I).symm

abbrev oneVarMvSeriesCoeff (f : MvPowerSeries (Fin 1) Cp) (n : ℕ) : Cp := coeff (single 0 n) f

theorem single_fin_one_prod_pow (r : ℝ) (n : ℕ) :
    (single (0 : Fin 1) n).prod (fun i e => (fun _ : Fin 1 => r) i ^ e) = r ^ n := by
  rw [prod_single_index (by simp)]

theorem map_cofinite : map natEquivOneVarExponent (cofinite : Filter ℕ) = cofinite :=
  le_antisymm natEquivOneVarExponent.injective.tendsto_cofinite natEquivOneVarExponent.surjective.le_map_cofinite

theorem mem_tateAlgebraEqualRadius_iff_tendsto (r : ℝ) (f : MvPowerSeries (Fin 1) Cp) :
    f ∈ tateAlgebraEqualRadius Cp 1 r ↔ Tendsto (fun n : ℕ => ‖oneVarMvSeriesCoeff f n‖ * r ^ n) atTop (𝓝 0) := by
  change IsRestricted (fun _ : Fin 1 => r) f ↔ _
  rw [IsRestricted, ← map_cofinite, tendsto_map'_iff, Nat.cofinite_eq_atTop]
  refine Iff.of_eq ?_
  congr 1
  funext n
  simp only [Function.comp_apply]
  show ‖coeff (single 0 n) f‖ * (single (0 : Fin 1) n).prod _ = _
  rw [single_fin_one_prod_pow]

theorem discGaussNorm_eq_iSup (r : ℝ) (f : MvPowerSeries (Fin 1) Cp) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) f = ⨆ n : ℕ, ‖oneVarMvSeriesCoeff f n‖ * r ^ n := by
  unfold polyradiusGaussNorm gaussNorm
  rw [← natEquivOneVarExponent.iSup_comp]
  congr 1
  funext n
  show ‖coeff (single 0 n) f‖ * (single (0 : Fin 1) n).prod _ = _
  rw [single_fin_one_prod_pow]

theorem discGaussNorm_le_of_forall_coeff (r C : ℝ) (hC : 0 ≤ C) (f : MvPowerSeries (Fin 1) Cp)
    (h : ∀ n, ‖oneVarMvSeriesCoeff f n‖ * r ^ n ≤ C) : polyradiusGaussNorm (fun _ : Fin 1 => r) f ≤ C := by
  rw [discGaussNorm_eq_iSup]
  exact Real.iSup_le h hC

theorem norm_oneVarCoeff_mul_pow_le_gaussNorm (r : ℝ) (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r)
    (n : ℕ) : ‖oneVarMvSeriesCoeff f n‖ * r ^ n ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  rw [discGaussNorm_eq_iSup]
  have ht := (mem_tateAlgebraEqualRadius_iff_tendsto r f).1 hf
  rw [← Nat.cofinite_eq_atTop] at ht
  exact le_ciSup ht.bddAbove_range_of_cofinite n

theorem discGaussNorm_nonneg (r : ℝ) (f : MvPowerSeries (Fin 1) Cp) :
    0 ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f :=
  gaussNorm_nonneg _ _ _ (fun a => norm_nonneg a)

theorem ultrametric_norm_natCast_le_one₂ (n : ℕ) : ‖(n : Cp)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one.mp inferInstance) n

end Basic

section Binomial

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]

theorem bin_c_le (ι : ℤ_[p] →+* Cp) (hι : ∀ x, ‖ι x‖ ≤ 1) (b : ℤ_[p]) (n : ℕ) :
    ‖oneVarMvSeriesCoeff (padicBinomialSeries₂ ι b) n‖ ≤ 1 := norm_coeff_padicBinomialSeries_le_one ι hι b _

theorem binomialSeries_mem_tateAlgebra (ι : ℤ_[p] →+* Cp) (hι : ∀ x, ‖ι x‖ ≤ 1) (b : ℤ_[p]) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : padicBinomialSeries₂ ι b ∈ tateAlgebraEqualRadius Cp 1 r := by
  rw [mem_tateAlgebraEqualRadius_iff_tendsto]
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  calc ‖oneVarMvSeriesCoeff (padicBinomialSeries₂ ι b) n‖ * r ^ n ≤ 1 * r ^ n :=
        mul_le_mul_of_nonneg_right (bin_c_le ι hι b n) (by positivity)
    _ = r ^ n := one_mul _

theorem bin_c_zero (ι : ℤ_[p] →+* Cp) (b : ℤ_[p]) : oneVarMvSeriesCoeff (padicBinomialSeries₂ ι b) 0 = 1 := by
  rw [oneVarMvSeriesCoeff, coeff_padicBinomialSeries]
  simp

theorem gauss_bin (ι : ℤ_[p] →+* Cp) (hι : ∀ x, ‖ι x‖ ≤ 1) (b : ℤ_[p]) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ ι b) = 1 := by
  refine le_antisymm (discGaussNorm_le_of_forall_coeff r 1 zero_le_one _ fun n => ?_) ?_
  · calc ‖oneVarMvSeriesCoeff (padicBinomialSeries₂ ι b) n‖ * r ^ n ≤ 1 * 1 :=
          mul_le_mul (bin_c_le ι hι b n) (pow_le_one₀ hr0 hr1.le) (by positivity)
            zero_le_one
      _ = 1 := one_mul _
  · have h := norm_oneVarCoeff_mul_pow_le_gaussNorm r _ (binomialSeries_mem_tateAlgebra ι hι b r hr0 hr1) 0
    rwa [bin_c_zero, norm_one, pow_zero, one_mul] at h

theorem bin_sub_c (ι : ℤ_[p] →+* Cp) (b : ℤ_[p]) (n : ℕ) :
    oneVarMvSeriesCoeff (padicBinomialSeries₂ ι b - 1) n = if n = 0 then 0 else oneVarMvSeriesCoeff (padicBinomialSeries₂ ι b) n := by
  rcases n with _ | n
  · rw [oneVarMvSeriesCoeff, map_sub, ← oneVarMvSeriesCoeff, bin_c_zero, single_zero, coeff_zero_one]; simp
  · rw [oneVarMvSeriesCoeff, map_sub, coeff_one, if_neg (by simp), sub_zero, if_neg (Nat.succ_ne_zero n)]

theorem gauss_bin_sub (ι : ℤ_[p] →+* Cp) (hι : ∀ x, ‖ι x‖ ≤ 1) (b : ℤ_[p]) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ ι b - 1) ≤ r := by
  refine discGaussNorm_le_of_forall_coeff r r hr0 _ fun n => ?_
  rw [bin_sub_c]
  split_ifs with hn
  · simp [hr0]
  · calc ‖oneVarMvSeriesCoeff (padicBinomialSeries₂ ι b) n‖ * r ^ n ≤ 1 * r :=
          mul_le_mul (bin_c_le ι hι b n) (pow_le_of_le_one hr0 hr1.le hn) (by positivity)
            zero_le_one
      _ = r := one_mul _

theorem binomialSeries_sub_one_mem_tateAlgebra (ι : ℤ_[p] →+* Cp) (hι : ∀ x, ‖ι x‖ ≤ 1) (b : ℤ_[p]) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : padicBinomialSeries₂ ι b - 1 ∈ tateAlgebraEqualRadius Cp 1 r :=
  Subring.sub_mem _ (binomialSeries_mem_tateAlgebra ι hι b r hr0 hr1) (Subring.one_mem _)

theorem bin_small (ι : ℤ_[p] →+* Cp) (hι : ∀ x, ‖ι x‖ ≤ 1) (hιc : Continuous ι) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 (0 : ℤ_[p]), polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ ι b - 1) ≤ ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr1
  have hk : ∀ k ∈ Finset.range N, ∀ᶠ b in 𝓝 (0 : ℤ_[p]),
      ‖ι (Ring.choose b (k + 1))‖ ≤ ε := by
    intro k _
    have ht := (hιc.comp (PadicInt.continuous_choose (k + 1))).norm.tendsto 0
    simp only [Function.comp_apply, Ring.choose_zero_succ, map_zero, norm_zero] at ht
    exact ht (Iic_mem_nhds hε)
  filter_upwards [(Finset.range N).eventually_all.2 hk] with b hb
  refine discGaussNorm_le_of_forall_coeff r ε hε.le _ fun n => ?_
  rw [bin_sub_c]
  split_ifs with hn
  · simp [hε.le]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    by_cases hkN : k < N
    · have h1 := hb k (Finset.mem_range.2 hkN)
      calc ‖oneVarMvSeriesCoeff (padicBinomialSeries₂ ι b) (k + 1)‖ * r ^ (k + 1) ≤ ε * 1 := by
            refine mul_le_mul ?_ (pow_le_one₀ hr0 hr1.le) (by positivity) hε.le
            rw [oneVarMvSeriesCoeff, coeff_padicBinomialSeries, single_eq_same]
            exact h1
        _ = ε := mul_one _
    · replace hkN := not_lt.1 hkN
      calc ‖oneVarMvSeriesCoeff (padicBinomialSeries₂ ι b) (k + 1)‖ * r ^ (k + 1) ≤ 1 * r ^ N :=
            mul_le_mul (bin_c_le ι hι b _) (pow_le_pow_of_le_one hr0 hr1.le (by omega))
              (by positivity) zero_le_one
        _ ≤ ε := by rw [one_mul]; exact hN.le

end Binomial

section Deriv

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]

def twistedInvariantDerivation (x : Cp) (f : MvPowerSeries (Fin 1) Cp) : MvPowerSeries (Fin 1) Cp :=
  (1 + X 0) * pderiv (R := Cp) 0 f + C x * f

theorem twistedInvariantDerivation_c (x : Cp) (f : MvPowerSeries (Fin 1) Cp) (n : ℕ) :
    oneVarMvSeriesCoeff (twistedInvariantDerivation x f) n =
      oneVarMvSeriesCoeff f (n + 1) * ((n : Cp) + 1) + (n : Cp) * oneVarMvSeriesCoeff f n + x * oneVarMvSeriesCoeff f n := by
  rw [twistedInvariantDerivation, oneVarMvSeriesCoeff, map_add, coeff_one_add_X_mul_pderiv₂, coeff_C_mul]

theorem twistedInvariantDerivation_c_le (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (x : Cp)
    (f : MvPowerSeries (Fin 1) Cp) (n : ℕ) :
    ‖oneVarMvSeriesCoeff (twistedInvariantDerivation x f) n‖ * r ^ n ≤
      max r⁻¹ ‖x‖ * max (‖oneVarMvSeriesCoeff f (n + 1)‖ * r ^ (n + 1)) (‖oneVarMvSeriesCoeff f n‖ * r ^ n) := by
  have hR : 0 < r ^ n := pow_pos hr0 n
  have hA : 0 ≤ ‖oneVarMvSeriesCoeff f (n + 1)‖ := norm_nonneg _
  have hB : 0 ≤ ‖oneVarMvSeriesCoeff f n‖ := norm_nonneg _
  have hri : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).2 hr1
  have hM1 : 1 ≤ max r⁻¹ ‖x‖ := le_max_of_le_left hri
  have hMr : r⁻¹ ≤ max r⁻¹ ‖x‖ := le_max_left _ _
  have hMx : ‖x‖ ≤ max r⁻¹ ‖x‖ := le_max_right _ _
  have h1 : ‖oneVarMvSeriesCoeff f (n + 1) * ((n : Cp) + 1)‖ ≤ ‖oneVarMvSeriesCoeff f (n + 1)‖ := by
    rw [norm_mul]
    have := ultrametric_norm_natCast_le_one₂ (Cp := Cp) (n + 1)
    push_cast at this
    exact mul_le_of_le_one_right hA this
  have h2 : ‖(n : Cp) * oneVarMvSeriesCoeff f n‖ ≤ ‖oneVarMvSeriesCoeff f n‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left hB (ultrametric_norm_natCast_le_one₂ n)
  have h3 : ‖x * oneVarMvSeriesCoeff f n‖ = ‖x‖ * ‖oneVarMvSeriesCoeff f n‖ := norm_mul _ _
  have hsum : ‖oneVarMvSeriesCoeff (twistedInvariantDerivation x f) n‖ ≤
      max (max ‖oneVarMvSeriesCoeff f (n + 1)‖ ‖oneVarMvSeriesCoeff f n‖) (‖x‖ * ‖oneVarMvSeriesCoeff f n‖) := by
    rw [twistedInvariantDerivation_c]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ h3.le)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h1 h2)
  generalize ‖oneVarMvSeriesCoeff f (n + 1)‖ = A at *
  generalize ‖oneVarMvSeriesCoeff f n‖ = B at *
  generalize ‖oneVarMvSeriesCoeff (twistedInvariantDerivation x f) n‖ = Z at *
  generalize max r⁻¹ ‖x‖ = M at *
  have hmax : 0 ≤ max (A * r ^ (n + 1)) (B * r ^ n) := le_max_of_le_right (by positivity)
  calc Z * r ^ n ≤ max (max A B) (‖x‖ * B) * r ^ n :=
        mul_le_mul_of_nonneg_right hsum hR.le
    _ ≤ M * max (A * r ^ (n + 1)) (B * r ^ n) := by
        rw [max_mul_of_nonneg _ _ hR.le, max_mul_of_nonneg _ _ hR.le]
        refine max_le (max_le ?_ ?_) ?_
        · have e : A * r ^ n = r⁻¹ * (A * r ^ (n + 1)) := by
            rw [pow_succ]; field_simp
          rw [e]
          exact mul_le_mul hMr (le_max_left _ _) (by positivity) (by positivity)
        · calc B * r ^ n = 1 * (B * r ^ n) := (one_mul _).symm
            _ ≤ M * max (A * r ^ (n + 1)) (B * r ^ n) :=
              mul_le_mul hM1 (le_max_right _ _) (by positivity) (by positivity)
        · rw [mul_assoc]
          exact mul_le_mul hMx (le_max_right _ _) (by positivity) (by positivity)

theorem gaussNorm_twistedDerivation_le_max_inv_radius (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (x : Cp)
    (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) :
    twistedInvariantDerivation x f ∈ tateAlgebraEqualRadius Cp 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (twistedInvariantDerivation x f) ≤
        max r⁻¹ ‖x‖ * polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  have hM : 0 ≤ max r⁻¹ ‖x‖ := le_max_of_le_right (norm_nonneg _)
  have ht := (mem_tateAlgebraEqualRadius_iff_tendsto r f).1 hf
  refine ⟨?_, ?_⟩
  · rw [mem_tateAlgebraEqualRadius_iff_tendsto]
    have hU : Tendsto (fun n : ℕ => max r⁻¹ ‖x‖ *
        max (‖oneVarMvSeriesCoeff f (n + 1)‖ * r ^ (n + 1)) (‖oneVarMvSeriesCoeff f n‖ * r ^ n)) atTop (𝓝 0) := by
      have := (((tendsto_add_atTop_iff_nat 1).2 ht).max ht).const_mul (max r⁻¹ ‖x‖)
      simpa using this
    exact squeeze_zero (fun n => by positivity) (fun n => twistedInvariantDerivation_c_le r hr0 hr1 x f n) hU
  · refine discGaussNorm_le_of_forall_coeff r _ (mul_nonneg hM (discGaussNorm_nonneg r f)) _ fun n => ?_
    refine (twistedInvariantDerivation_c_le r hr0 hr1 x f n).trans (mul_le_mul_of_nonneg_left ?_ hM)
    exact max_le (norm_oneVarCoeff_mul_pow_le_gaussNorm r f hf _) (norm_oneVarCoeff_mul_pow_le_gaussNorm r f hf _)

theorem inv_le_rpow_half_of_mem_admissibleNormRadii (p : ℕ) (hp : 0 < p) (r : ℝ) (hr : r ∈ admissibleNormRadii Cp p) :
    r⁻¹ ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨h1, _, _⟩ := hr
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq : 0 < (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hp' _
  calc r⁻¹ ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := inv_anti₀ hq h1
    _ = (p : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_neg hp'.le, inv_inv]

theorem gaussNorm_twistedDerivation_le_max_sqrt_p (p : ℕ) (hp : 0 < p) (r : ℝ) (hr : r ∈ admissibleNormRadii Cp p) (x : Cp)
    (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) :
    twistedInvariantDerivation x f ∈ tateAlgebraEqualRadius Cp 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (twistedInvariantDerivation x f) ≤
        max ((p : ℝ) ^ (1 / 2 : ℝ)) ‖x‖ * polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hp) _) hr.1
  obtain ⟨h1, h2⟩ := gaussNorm_twistedDerivation_le_max_inv_radius r hr0 hr.2.1.le x f hf
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right
    (max_le_max (inv_le_rpow_half_of_mem_admissibleNormRadii p hp r hr) le_rfl) (discGaussNorm_nonneg r f))⟩

end Deriv

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two
