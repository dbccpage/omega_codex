import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.HasseDerivatives.TaylorMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy

open MvPowerSeries Finset Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

lemma finOne_prod_pow_eq (r : ℝ) (t : Fin 1 →₀ ℕ) :
    t.prod ((fun _ : Fin 1 => r) · ^ ·) = r ^ (t 0) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero r)]
  simp

lemma isNonarchimedean_norm_of_ultrametric : IsNonarchimedean (fun a : K => ‖a‖) := IsUltrametricDist.isNonarchimedean_norm

lemma seriesHasseDeriv_term (m : ℕ) {r : ℝ} (hr : 0 < r) (f : MvPowerSeries (Fin 1) K)
    (t : Fin 1 →₀ ℕ) :
    ‖coeff t (seriesHasseDeriv m f)‖ * t.prod ((fun _ : Fin 1 => r) · ^ ·) ≤
      (r ^ m)⁻¹ * (‖coeff (t + oneVarExponent m) f‖ *
        (t + oneVarExponent m).prod ((fun _ : Fin 1 => r) · ^ ·)) := by
  rw [finOne_prod_pow_eq, finOne_prod_pow_eq, seriesHasseDeriv_coeff, Finsupp.add_apply, oneVarExponent_zero_apply, pow_add]
  have hc : ‖((t 0 + m).choose m : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
  have hrm : 0 < r ^ m := pow_pos hr m
  have hrt : 0 ≤ r ^ (t 0) := (pow_pos hr _).le
  calc ‖((t 0 + m).choose m : K) * coeff (t + oneVarExponent m) f‖ * r ^ (t 0)
      ≤ ‖coeff (t + oneVarExponent m) f‖ * r ^ (t 0) := by
        apply mul_le_mul_of_nonneg_right _ hrt
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hc
    _ = (r ^ m)⁻¹ * (‖coeff (t + oneVarExponent m) f‖ * (r ^ (t 0) * r ^ m)) := by
        field_simp

lemma hasGauss_hasse (m : ℕ) {r : ℝ} (hr : 0 < r) {f : MvPowerSeries (Fin 1) K}
    (hf : HasGaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r) f) :
    HasGaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r) (seriesHasseDeriv m f) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨(r ^ m)⁻¹ * B, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine (seriesHasseDeriv_term m hr f t).trans ?_
  exact mul_le_mul_of_nonneg_left (hB ⟨t + oneVarExponent m, rfl⟩) (inv_nonneg.mpr (pow_pos hr m).le)

theorem gauss_hasse (m : ℕ) {r : ℝ} (hr : 0 < r) {f : MvPowerSeries (Fin 1) K}
    (hf : HasGaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r) f) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (seriesHasseDeriv m f) ≤
      (r ^ m)⁻¹ * polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  unfold polyradiusGaussNorm
  refine Real.iSup_le (fun t => ?_) (mul_nonneg (inv_nonneg.mpr (pow_pos hr m).le)
    (gaussNorm_nonneg _ _ _ (fun a => norm_nonneg a)))
  refine (seriesHasseDeriv_term m hr f t).trans ?_
  exact mul_le_mul_of_nonneg_left (le_gaussNorm _ _ f hf (t + oneVarExponent m))
    (inv_nonneg.mpr (pow_pos hr m).le)

lemma mem_tate1_iff {r : ℝ} (f : MvPowerSeries (Fin 1) K) :
    f ∈ tateAlgebraEqualRadius K 1 r ↔ MvPowerSeries.IsRestricted (fun _ : Fin 1 => r) f := Iff.rfl

lemma hasGauss_of_mem {r : ℝ} {f : MvPowerSeries (Fin 1) K} (hf : f ∈ tateAlgebraEqualRadius K 1 r) :
    HasGaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r) f :=
  ((mem_tate1_iff f).mp hf).bddAbove_range_of_cofinite

theorem seriesHasseDeriv_mem (m : ℕ) {r : ℝ} (hr : 0 < r) {f : MvPowerSeries (Fin 1) K}
    (hf : f ∈ tateAlgebraEqualRadius K 1 r) : seriesHasseDeriv m f ∈ tateAlgebraEqualRadius K 1 r := by
  rw [mem_tate1_iff] at hf ⊢
  have h2 : Tendsto (fun t : Fin 1 →₀ ℕ => ‖coeff (t + oneVarExponent m) f‖ *
      (t + oneVarExponent m).prod ((fun _ : Fin 1 => r) · ^ ·)) cofinite (𝓝 0) :=
    hf.comp (add_left_injective (oneVarExponent m)).tendsto_cofinite
  have h3 := h2.const_mul (r ^ m)⁻¹
  rw [mul_zero] at h3
  exact squeeze_zero (fun t => mul_nonneg (norm_nonneg _)
    (by rw [finOne_prod_pow_eq]; exact (pow_pos hr _).le)) (seriesHasseDeriv_term m hr f) h3

lemma coeff_u (t : Fin 1 →₀ ℕ) :
    coeff t (oneAddXSeries : MvPowerSeries (Fin 1) K) =
      (if t 0 = 0 then 1 else 0) + (if t 0 = 1 then 1 else 0) := by
  rw [← oneVarExponent_apply t]
  simp only [oneAddXSeries, map_add, coeff_one, coeff_X, oneVarExponent_zero_apply]
  congr 1
  · simp [oneVarExponent]
  · simp [oneVarExponent]

lemma oneAddXSeries_term {r : ℝ} (hr1 : r ≤ 1) (t : Fin 1 →₀ ℕ) :
    ‖coeff t (oneAddXSeries : MvPowerSeries (Fin 1) K)‖ * t.prod ((fun _ : Fin 1 => r) · ^ ·) ≤ 1 := by
  rw [finOne_prod_pow_eq, coeff_u]
  rcases Nat.lt_or_ge (t 0) 2 with h | h
  · interval_cases h' : t 0
    · simp
    · simpa using hr1
  · rw [if_neg (by omega), if_neg (by omega)]
    simp

lemma oneAddXSeries_mem (r : ℝ) : (oneAddXSeries : MvPowerSeries (Fin 1) K) ∈ tateAlgebraEqualRadius K 1 r := by
  refine add_mem (one_mem _) ?_
  rw [mem_tate1_iff]
  exact MvPowerSeries.isRestricted_monomial _ _ _

theorem gauss_u {r : ℝ} (hr1 : r ≤ 1) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (oneAddXSeries : MvPowerSeries (Fin 1) K) = 1 := by
  unfold polyradiusGaussNorm
  apply le_antisymm
  · exact Real.iSup_le (oneAddXSeries_term hr1) zero_le_one
  · have hbd : HasGaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r)
        (oneAddXSeries : MvPowerSeries (Fin 1) K) := ⟨1, by rintro _ ⟨t, rfl⟩; exact oneAddXSeries_term hr1 t⟩
    have := le_gaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r) _ hbd 0
    rw [finOne_prod_pow_eq, coeff_u] at this
    simpa using this

lemma polyradiusGaussNorm_finOne_mul_le {r : ℝ} (hr0 : 0 ≤ r) {f g : MvPowerSeries (Fin 1) K}
    (hf : HasGaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r) f)
    (hg : HasGaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r) g) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (f * g) ≤
      polyradiusGaussNorm (fun _ : Fin 1 => r) f * polyradiusGaussNorm (fun _ : Fin 1 => r) g :=
  gaussNorm_mul_le _ _ f g (fun _ => hr0) (fun a => norm_nonneg a) (fun a b => norm_mul_le a b)
    isNonarchimedean_norm_of_ultrametric norm_zero hf hg

lemma polyradiusGaussNorm_finOne_nonneg (r : ℝ) (f : MvPowerSeries (Fin 1) K) :
    0 ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f :=
  gaussNorm_nonneg _ _ _ (fun a => norm_nonneg a)

lemma gauss_u_pow (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) ((oneAddXSeries : MvPowerSeries (Fin 1) K) ^ m) ≤ 1 := by
  induction m with
  | zero =>
    unfold polyradiusGaussNorm
    refine Real.iSup_le (fun t => ?_) zero_le_one
    rw [pow_zero, finOne_prod_pow_eq, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | succ k ih =>
    rw [pow_succ]
    refine (polyradiusGaussNorm_finOne_mul_le hr0 (hasGauss_of_mem (pow_mem (oneAddXSeries_mem r) k))
      (hasGauss_of_mem (oneAddXSeries_mem r))).trans ?_
    rw [gauss_u hr1, mul_one]
    exact ih

theorem gauss_u_hasse (m : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {f : MvPowerSeries (Fin 1) K}
    (hf : HasGaussNorm (fun a : K => ‖a‖) (fun _ : Fin 1 => r) f) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (oneAddXSeries ^ m * seriesHasseDeriv m f) ≤
      (r ^ m)⁻¹ * polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  refine (polyradiusGaussNorm_finOne_mul_le hr.le (hasGauss_of_mem (pow_mem (oneAddXSeries_mem r) m))
    (hasGauss_hasse m hr hf)).trans ?_
  calc polyradiusGaussNorm (fun _ : Fin 1 => r) ((oneAddXSeries : MvPowerSeries (Fin 1) K) ^ m) *
        polyradiusGaussNorm (fun _ : Fin 1 => r) (seriesHasseDeriv m f)
      ≤ 1 * polyradiusGaussNorm (fun _ : Fin 1 => r) (seriesHasseDeriv m f) :=
        mul_le_mul_of_nonneg_right (gauss_u_pow m hr.le hr1) (polyradiusGaussNorm_finOne_nonneg r _)
    _ ≤ (r ^ m)⁻¹ * polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
        rw [one_mul]
        exact gauss_hasse m hr hf

theorem De'_coeff_bound (m : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {f : MvPowerSeries (Fin 1) K} (hf : f ∈ tateAlgebraEqualRadius K 1 r) :
    coeff (Finsupp.single 0 m) (hasseMulTaylor f) ∈ tateAlgebraEqualRadius K 1 r ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (coeff (Finsupp.single 0 m) (hasseMulTaylor f)) ≤
        (r ^ m)⁻¹ * polyradiusGaussNorm (fun _ : Fin 1 => r) f := by
  rw [De'_coeff_single]
  exact ⟨mul_mem (pow_mem (oneAddXSeries_mem r) m) (seriesHasseDeriv_mem m hr hf),
    gauss_u_hasse m hr hr1 (hasGauss_of_mem hf)⟩

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy
