import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.FourierSupport

noncomputable section
namespace GeneralLinearForms.Arcs.FinitePlaceFourierBounds
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

variable {v : Place E}

lemma mem_K {x : GL (Fin r) (Loc v)} : x ∈ maximalCompact r v ↔ (∀ i j, ‖x.1 i j‖ ≤ 1) ∧ ‖x.1.det‖ = 1 := by
  rw [← Grand.Jacquet.exists_compact_iff]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨k, hk, e⟩ => Units.ext e ▸ hk⟩

lemma meas_K : MeasurableSet (maximalCompact r v : Set (GL (Fin r) (Loc v))) := by
  have : (maximalCompact r v : Set (GL (Fin r) (Loc v))) = (⋂ i, ⋂ j, {x | ‖x.1 i j‖ ≤ 1}) ∩ {x | ‖x.1.det‖ = 1} := by
    ext x; simp [mem_K]
  rw [this]
  refine IsClosed.measurableSet (.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le ?_ continuous_const)
    (isClosed_eq ?_ continuous_const))
  · exact (Units.continuous_val.matrix_elem i j).norm
  · exact Units.continuous_val.matrix_det.norm

lemma zl_le_mul_volume_closedBall (H : St_haar E) (e : ℤ) (Ψ : Mv r v → ℂ) (X : ℂ) (f : GA r E → ℂ) (A b c ρ : ℝ) (y : Mv r v) (hf : IsUniformlyBoundedBy f A)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : ∀ x, ‖Ψ x‖ ≤ 1) (h : ∀ x : GL (Fin r) (Loc v), Ψ (of.symm x.1) ≠ 0 →
      (x ∈ maximalCompact r v ∧ ‖X ^ ordAt x.1.det‖ * ‖x.1.det‖ ^ (((r : ℝ) - 1) / 2) ≤ b) ∨
      (‖of.symm x.1 - y‖ ≤ ρ ∧ ‖X ^ ordAt x.1.det‖ * ‖x.1.det‖ ^ (((r : ℝ) - 1) / 2) ≤ c * ‖x.1.det‖ ^ r)) :
    IsUniformlyBoundedBy (zl e Ψ X f) ((b + 2 ^ r * c * volume.real (Metric.closedBall (0 : Mv r v) ρ)) * A) := by
  intro g
  have hA : 0 ≤ A := (norm_nonneg _).trans (hf g)
  let F : Mv r v → ℝ≥0∞ := (Metric.closedBall y ρ).indicator fun _ => .ofReal (c * A)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm_eq_enorm, zl, H.int]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc _ ≤ ∫⁻ x, (maximalCompact r v : Set (GL (Fin r) (Loc v))).indicator (fun _ => .ofReal (b * A)) x +
        F (of.symm x.1) * ‖x.1.det‖ₑ ^ r ∂muAt r v := by
        refine lintegral_mono fun x => ?_
        by_cases h0 : Ψ (of.symm x.1) = 0
        · simp [h0]
        have k : ‖Ψ (of.symm x.1) * X ^ ordAt x.1.det * (‖x.1.det‖ ^ (((r : ℝ) - 1) / 2) : ℝ) * f (g * matrixAt v (x ^ e))‖ ≤
            ‖X ^ ordAt x.1.det‖ * ‖x.1.det‖ ^ (((r : ℝ) - 1) / 2) * A := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have := h1 (of.symm x.1); have := hf (g * matrixAt v (x ^ e))
          calc _ ≤ 1 * ‖X ^ ordAt x.1.det‖ * ‖x.1.det‖ ^ (((r : ℝ) - 1) / 2) * A := by gcongr
            _ = _ := by ring
        simp only
        rw [← ofReal_norm_eq_enorm]
        rcases h x h0 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · refine le_add_right ?_
          rw [Set.indicator_of_mem h2]
          exact ENNReal.ofReal_le_ofReal (k.trans (by gcongr))
        · refine le_add_left ?_
          simp only [F]
          rw [Set.indicator_of_mem (by simpa [dist_eq_norm] using h2), ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (k.trans ?_)
          calc _ ≤ c * ‖x.1.det‖ ^ r * A := by gcongr
            _ = _ := by ring
    _ ≤ .ofReal (b * A) + 2 ^ r * (.ofReal (c * A) * volume (Metric.closedBall (0 : Mv r v) ρ)) := by
        rw [lintegral_add_left (measurable_const.indicator meas_K), lintegral_indicator_const meas_K, H.one, mul_one]
        gcongr
        refine (H.le r v F).trans_eq ?_
        simp only [F]
        rw [lintegral_indicator_const measurableSet_closedBall, ← add_zero y, ← vadd_eq_add, ← Metric.vadd_closedBall, measure_vadd]
    _ = _ := by
        have := (isCompact_closedBall (0 : Mv r v) ρ).measure_lt_top (μ := volume)
        rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_toReal this.ne, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show (2 : ℝ≥0∞) ^ r = .ofReal (2 ^ r) by simp [ENNReal.ofReal_pow], ← ENNReal.ofReal_mul (by positivity), Measure.real]
        congr 1; ring

lemma det_ne (x : GL (Fin r) (Loc v)) : x.1.det ≠ 0 := x.det_ne_zero

lemma det_le (Ht : St_ht E) (ξ A : Matrix (Fin r) (Fin r) (Loc v)) (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖(ξ + A).det‖ ≤ htAt ξ := by
  refine le_csSup ⟨(3 * ‖(1 : Loc v)‖) ^ r * htAt ξ, ?_⟩ ⟨A, h, rfl⟩
  rintro _ ⟨B, hB, rfl⟩
  exact Ht.det _ r ξ B 1 (by simp) (by simpa using hB)

lemma det_le_one (Ht : St_ht E) (A : Matrix (Fin r) (Fin r) (Loc v)) (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  have := det_le Ht ((0 : Mat r r E).map (ev v)) A h
  rw [(Ht.fin r 0 v).2.2 (by simp)] at this
  simpa using this

lemma near (Ht : St_ht E) (H : St_haar E) (hr : 1 ≤ r) (ξ : Mat r r E) (X : ℂ) (f : GA r E → ℂ) (A : ℝ) (hf : IsUniformlyBoundedBy f A)
    (hX : ‖X‖ ≤ (pnorm v : ℝ) ^ (-(r : ℝ))) : IsUniformlyBoundedBy (zl 1 (truncatedLocalMatrixCharacter v ξ) X f) (2 ^ r * A) := by
  have := zl_le_mul_volume_closedBall H 1 (truncatedLocalMatrixCharacter v ξ) X f A 0 1 1 0 hf le_rfl zero_le_one (fun x => by
    rw [norm_localMatrixCharacter_eq_indicator]; exact Set.indicator_le_self' (f := 1) (by simp) x) fun x hx => .inr <| by
      have h1 : ‖of.symm x.1‖ ≤ 1 := by by_contra h; exact hx (if_neg h)
      have h2 : ‖x.1.det‖ ≤ 1 := det_le_one Ht _ fun i j => ((norm_le_pi_norm (of.symm x.1 i) j).trans (norm_le_pi_norm _ i)).trans h1
      have h3 : 0 ≤ ordAt x.1.det := by
        rw [norm_ord (det_ne x), zpow_le_one_iff_right₀ (one_lt_pnorm' v)] at h2; omega
      refine ⟨by simpa using h1, ?_⟩
      have h4 := norm_zpow_ord (X := ((pnorm v : ℝ) ^ (-(r : ℝ)) : ℝ)) (w := r) (det_ne x)
        (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
      rw [Real.rpow_natCast, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h4
      have h5 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h6 := Real.rpow_le_one (norm_nonneg _) h2 (show 0 ≤ ((r : ℝ) - 1) / 2 by linarith)
      rw [mul_comm 1, ← h4, norm_zpow]
      exact mul_le_mul (zpow_le_zpow_left₀ h3 (norm_nonneg _) hX) h6 (by positivity) (by positivity)
  simpa [Measure.real, vol_ball] using this

lemma far (Ht : St_ht E) (H : St_haar E) (hr : 1 ≤ r) (U : ℝ) (v : Place E) : ∃ b ≥ (1 : ℝ), (SelfDual (localAdditiveCharacter₂ (1 : E) v) → b = 1) ∧
    ∀ (ξ : Mat r r E) (X : ℂ) (f : GA r E → ℂ) (A u : ℝ), IsUniformlyBoundedBy f A → u ∈ Set.Icc ((r : ℝ) + 2) U → ‖X‖ = (pnorm v : ℝ) ^ (-(u + 1)) →
    IsUniformlyBoundedBy (zl (-1) (ft (truncatedLocalMatrixCharacter v ξ)) X f) (b * Real.exp (2 ^ r * ((pnorm v : ℝ) ^ 2)⁻¹) * htAt (ξ.map (ev v)) ^ ((r + 1) / 2 + u) * A) := by
  have h5 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have key : ∀ (X : ℂ) (u : ℝ), ‖X‖ = (pnorm v : ℝ) ^ (-(u + 1)) → ∀ x : GL (Fin r) (Loc v),
      ‖X ^ ordAt x.1.det‖ * ‖x.1.det‖ ^ (((r : ℝ) - 1) / 2) = ‖x.1.det‖ ^ (u - (r - 1) / 2) * ‖x.1.det‖ ^ r := fun X u hX x => by
    have := norm_pos_iff.2 (det_ne x)
    rw [norm_zpow_ord (det_ne x) hX, ← Real.rpow_natCast, ← Real.rpow_add this, ← Real.rpow_add this]
    congr 1; ring
  have ex : 1 ≤ Real.exp (2 ^ r * ((pnorm v : ℝ) ^ 2)⁻¹) := Real.one_le_exp (by positivity)
  have mono : ∀ {F : GA r E → ℂ} {f : GA r E → ℂ} {a b A : ℝ}, IsUniformlyBoundedBy f A → IsUniformlyBoundedBy F (a * A) → a ≤ b → IsUniformlyBoundedBy F (b * A) := fun hf hF h g =>
    (hF g).trans (mul_le_mul_of_nonneg_right h ((norm_nonneg _).trans (hf g)))
  have nrm : ∀ (ξ : Mat r r E) (x : GL (Fin r) (Loc v)) (ρ : ℝ), 0 ≤ ρ → (∀ i j, ‖ev v (ξ i j) - x.1 i j‖ ≤ ρ) →
      ‖of.symm x.1 - fun i j => ev v (ξ i j)‖ ≤ ρ := fun ξ x ρ h0 h =>
    (pi_norm_le_iff_of_nonneg h0).2 fun i => (pi_norm_le_iff_of_nonneg h0).2 fun j => by
      simpa [norm_sub_rev] using h i j
  have sp : ∀ (ξ : Mat r r E) (x : GL (Fin r) (Loc v)), x.1 = ξ.map (ev v) + (x.1 - ξ.map (ev v)) := fun ξ x => by simp
  by_cases hs : SelfDual (localAdditiveCharacter₂ (1 : E) v)
  · refine ⟨1, le_rfl, fun _ => rfl, fun ξ X f A u hf hu hX => ?_⟩
    have hu1 := hu.1
    have s : ∀ x : GL (Fin r) (Loc v), ft (truncatedLocalMatrixCharacter v ξ) (of.symm x.1) ≠ 0 → ∀ i j, ‖ev v (ξ i j) - x.1 i j‖ ≤ 1 := fun x hx i j =>
      (hs _).1 fun u hu => waveAt_eq_one_of_fourier_ne_zero ξ _ hx i j u hu
    obtain ⟨h1, h2, h3⟩ := Ht.fin r ξ v
    by_cases hi : ∀ i j, ‖ev v (ξ i j)‖ ≤ 1
    · refine mono hf (zl_le_mul_volume_closedBall H _ _ X f A 1 ((pnorm v : ℝ) ^ 2)⁻¹ 1 (fun i j => ev v (ξ i j)) hf zero_le_one (by positivity) (norm_fourier_localMatrixCharacter_le_one ξ)
        fun x hx => ?_) ?_
      · have a : ∀ i j, ‖x.1 i j‖ ≤ 1 := fun i j => by
          have := norm_sub_le_max (ev v (ξ i j)) (ev v (ξ i j) - x.1 i j)
          rw [sub_sub_cancel] at this
          exact this.trans (max_le (hi i j) (s x hx i j))
        rw [key X u hX]
        rcases (det_le_one Ht _ a).eq_or_lt with d | d
        · exact .inl ⟨mem_K.2 ⟨a, d⟩, by simp [d]⟩
        · refine .inr ⟨nrm ξ x 1 zero_le_one (s x hx), mul_le_mul_of_nonneg_right ?_ (by positivity)⟩
          refine (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 (det_ne x)) d.le (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)).trans ?_
          rw [Real.rpow_natCast, ← inv_pow]
          gcongr
          exact norm_lt_one_iff.1 d
      · rw [h3 hi, Measure.real, vol_ball]
        have := Real.add_one_le_exp (2 ^ r * ((pnorm v : ℝ) ^ 2)⁻¹)
        simp only [Real.one_rpow, ENNReal.toReal_one] at *
        linarith
    · push Not at hi
      obtain ⟨i, j, hi⟩ := hi
      have t : 2 ≤ htAt (ξ.map (ev v)) := by
        refine le_trans ?_ (h2 i j)
        have : ‖(ev v (ξ i j))⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hi
        rw [norm_lt_one_iff, norm_inv, inv_le_inv₀ (by linarith) (pnorm_pos v)] at this
        exact (two_le v).trans this
      refine mono hf (zl_le_mul_volume_closedBall H _ _ X f A 0 (htAt (ξ.map (ev v)) ^ (u - (r - 1) / 2)) 1 (fun i j => ev v (ξ i j)) hf le_rfl (by positivity)
        (norm_fourier_localMatrixCharacter_le_one ξ) fun x hx => .inr ⟨nrm ξ x 1 zero_le_one (s x hx), ?_⟩) ?_
      · rw [key X u hX]
        gcongr
        · linarith
        · rw [sp ξ x]; exact det_le Ht _ _ fun i j => by simpa [norm_sub_rev] using s x hx i j
      · rw [Measure.real, vol_ball, show ((r : ℝ) + 1) / 2 + u = r + (u - (r - 1) / 2) by ring, Real.rpow_add (by linarith), Real.rpow_natCast]
        simp only [ENNReal.toReal_one, mul_one, one_mul, zero_add]
        refine le_trans (by gcongr) (le_mul_of_one_le_left (by positivity) ex)
  · obtain ⟨t₀, ht₀⟩ := localAdditiveCharacter₂_ne_one (v := v) (one_ne_zero (α := E))
    obtain ⟨t, ht, ht'⟩ : ∃ t : Loc v, 1 ≤ ‖t‖ ∧ ‖t₀‖ ≤ ‖t‖ := by
      rcases le_total ‖t₀‖ 1 with h | h
      exacts [⟨1, by simp, by simpa using h⟩, ⟨t₀, h, le_rfl⟩]
    have t3 : 1 ≤ (3 * ‖t‖) ^ r := one_le_pow₀ (by linarith)
    refine ⟨max 1 (2 ^ r * ((3 * ‖t‖) ^ r) ^ U * volume.real (Metric.closedBall (0 : Mv r v) ‖t‖)), le_max_left _ _, fun h => absurd h hs,
      fun ξ X f A u hf hu hX => ?_⟩
    have hu1 := hu.1
    have hu2 := hu.2
    have s : ∀ x : GL (Fin r) (Loc v), ft (truncatedLocalMatrixCharacter v ξ) (of.symm x.1) ≠ 0 → ∀ i j, ‖ev v (ξ i j) - x.1 i j‖ ≤ ‖t‖ := fun x hx i j => by
      by_contra hc
      push Not at hc
      have hp : 0 < ‖ev v (ξ i j) - x.1 i j‖ := by linarith
      have := waveAt_eq_one_of_fourier_ne_zero ξ _ hx i j (t₀ / (ev v (ξ i j) - x.1 i j)) (by rw [norm_div, div_le_one hp]; linarith)
      rw [of_symm_apply, div_mul_cancel₀ _ (norm_pos_iff.1 hp)] at this
      exact ht₀ this
    have h1 := (Ht.fin r ξ v).1
    refine mono hf (zl_le_mul_volume_closedBall H _ _ X f A 0 (((3 * ‖t‖) ^ r) ^ U * htAt (ξ.map (ev v)) ^ ((r + 1) / 2 + u)) ‖t‖ (fun i j => ev v (ξ i j)) hf le_rfl
      (by positivity) (norm_fourier_localMatrixCharacter_le_one ξ) fun x hx => .inr ⟨nrm ξ x _ (norm_nonneg _) (s x hx), ?_⟩) ?_
    · rw [key X u hX]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc _ ≤ ((3 * ‖t‖) ^ r * htAt (ξ.map (ev v))) ^ (u - (r - 1) / 2) := by
            gcongr
            · linarith
            · rw [sp ξ x]; exact Ht.det _ r _ _ t ht fun i j => by simpa [norm_sub_rev] using s x hx i j
        _ ≤ _ := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
            gcongr <;> linarith
    · rw [zero_add]
      calc _ = 2 ^ r * ((3 * ‖t‖) ^ r) ^ U * volume.real (Metric.closedBall (0 : Mv r v) ‖t‖) * 1 * htAt (ξ.map (ev v)) ^ ((r + 1) / 2 + u) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _

lemma small {β : Multiset ℂ} (h : ∀ z ∈ β, ‖z‖ ^ 2 < pnorm v) {X : ℂ} {u : ℝ} (hu : 2 ≤ u) (hX : ‖X‖ = (pnorm v : ℝ) ^ u) :
    ∀ z ∈ β.map conj, ‖z * (pnorm v * X)⁻¹‖ ≤ ((pnorm v : ℝ) ^ 2)⁻¹ := by
  intro z' hz'
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hz'
  have q := two_le v
  have h1 : ‖z‖ ≤ pnorm v := by have := h z hz; nlinarith [norm_nonneg z]
  have h2 : (pnorm v : ℝ) ^ 2 ≤ ‖X‖ := by
    rw [hX, ← Real.rpow_natCast]; gcongr; linarith; exact_mod_cast hu
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_conj, Complex.norm_natCast]
  calc _ ≤ (pnorm v : ℝ) * (pnorm v * (pnorm v : ℝ) ^ 2)⁻¹ := by gcongr
    _ = _ := by field_simp

end GeneralLinearForms.Arcs.FinitePlaceFourierBounds

namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Change RamanujanBound.Cusp FinitePlaceFourierBounds Filter
open scoped Classical

theorem s_fin {E : Type} [Field E] [NumberField E] (Ht : St_ht E) (H : St_haar E) : St_fin E := by
  intro r hr U
  choose b b1 b2 hb using far Ht H hr U
  have fin : {v : Place E | ¬SelfDual (localAdditiveCharacter₂ (1 : E) v)}.Finite := eventually_selfDual one_ne_zero
  have sm : Summable fun v : Place E => ((pnorm v : ℝ) ^ 2)⁻¹ := by
    have := (GaussianFoundations.Statement.Hecke.summable_ideals E (σ := 2) one_lt_two).comp_injective (i := fun v : Place E => v.asIdeal)
      fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h
    simpa [Function.comp_def, pnorm] using this
  have h5 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨fun v => b v * Real.exp ((3 * r + 2 ^ r) * ((pnorm v : ℝ) ^ 2)⁻¹),
    (∏ v ∈ fin.toFinset, b v) * Real.exp ((3 * r + 2 ^ r) * ∑' v : Place E, ((pnorm v : ℝ) ^ 2)⁻¹),
    fun v => one_le_mul_of_one_le_of_one_le (b1 v) (Real.one_le_exp (by positivity)), fun T => ?_, fun v α β g s' L hs => ?_⟩
  · rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    have p : ∀ v, 0 ≤ b v := fun v => zero_le_one.trans (b1 v)
    have : ∏ v ∈ T, b v ≤ ∏ v ∈ fin.toFinset, b v := by
      refine (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_union_left (s₂ := fin.toFinset)) (fun v _ => p v) fun v _ _ => b1 v).trans_eq ?_
      exact (Finset.prod_subset Finset.subset_union_right fun v _ hv => b2 v (by simpa using hv)).symm
    have := Finset.prod_nonneg fun v (_ : v ∈ fin.toFinset) => p v
    gcongr
    exact sm.sum_le_tsum _ fun _ _ => by positivity
  have q := two_le v
  have q0 := pnorm_pos v
  have hu := hs.1
  set u := -s'.re with u_def
  have n0 : ‖placeNormNegPow v s'‖ = (pnorm v : ℝ) ^ u := by
    rw [placeNormNegPow, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast q0)]; simp [u]
  have p0 : 0 < ‖placeNormNegPow v s'‖ := by rw [n0]; positivity
  obtain ⟨c, δ, hc, hg⟩ := L.shape
  set t := ((pnorm v : ℝ) ^ 2)⁻¹
  have t0 : 0 ≤ t := by positivity
  have t1 : t ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (by nlinarith)
  have low := le_pol _ _ t t1 (small L.roots.2 (by linarith) n0)
  have cd : (β.card : ℝ) ≤ r := by exact_mod_cast L.roots.1
  rw [Multiset.card_map] at low
  refine ⟨?_, fun ξ X f A hX hf hA x₀ => ?_⟩
  · rw [hg _ (norm_pos_iff.1 p0)]
    refine mul_ne_zero (mul_ne_zero hc (zpow_ne_zero _ (norm_pos_iff.1 p0))) fun h => ?_
    rw [h] at low; simp at low; linarith
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA x₀)
  have hY : IsLocalZetaExpansion β (truncatedLocalMatrixCharacter v ξ) f (Classical.epsilon (IsLocalZetaExpansion β (truncatedLocalMatrixCharacter v ξ) f)) :=
    Classical.epsilon_spec ((L.poly _ f (isStep_localMatrixCharacter ξ) hf).imp fun _ h => h.1)
  have ey : ∀ X, yl β (truncatedLocalMatrixCharacter v ξ) X f x₀ = ∑ e ∈ (Classical.epsilon (IsLocalZetaExpansion β (truncatedLocalMatrixCharacter v ξ) f)).support,
      X ^ e * Classical.epsilon (IsLocalZetaExpansion β (truncatedLocalMatrixCharacter v ξ) f) e x₀ := fun X => by simp [yl, Finsupp.sum]
  rw [ey]
  refine max_laurent _ _ ((pnorm v : ℝ) ^ (-(r : ℝ))) (Real.exp (β.card * pnorm v) * (2 ^ r * A)) _ _ (by positivity) p0
    (fun X h0 h1 => ?_) (fun X h1 => ?_) X hX
  · have := congrFun (hY X h0 (by
      rw [Real.rpow_neg q0.le, Real.rpow_natCast] at h1
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity)))) x₀
    rw [← ey, yl, ← this, Pi.smul_apply, smul_eq_mul, norm_mul]
    refine mul_le_mul (pol_le _ _ _ fun z hz => ?_) (near Ht H hr ξ X f A hA h1 x₀) (norm_nonneg _) (by positivity)
    have h2 : ‖z‖ ≤ pnorm v := by have := L.roots.2 z hz; nlinarith [norm_nonneg z]
    have h3 : ‖X‖ ≤ 1 := h1.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
    rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg X]
  · have X0 : X ≠ 0 := norm_pos_iff.1 (h1 ▸ p0)
    rw [← ey, L.equation _ f X (isStep_localMatrixCharacter ξ) hf (by rw [h1, n0, ← Real.rpow_natCast]; gcongr <;> linarith), Pi.smul_apply, smul_eq_mul, norm_mul]
    have a1 := hb v ξ (pnorm v * X)⁻¹ f A u hA hs (by
      rw [norm_inv, norm_mul, Complex.norm_natCast, h1, n0, Real.rpow_neg q0.le (u + 1), Real.rpow_add q0, Real.rpow_one, mul_comm]) x₀
    have a2 : ‖g X‖ ≤ Real.exp (3 * r * t) * ‖g (placeNormNegPow v s')‖ := by
      have up := pol_le _ _ t (small L.roots.2 (by linarith) (h1.trans n0))
      rw [Multiset.card_map] at up
      rw [hg _ X0, hg _ (norm_pos_iff.1 p0), norm_mul, norm_mul, norm_mul, norm_mul, norm_zpow, norm_zpow, h1, mul_left_comm (Real.exp _)]
      gcongr
      calc _ ≤ Real.exp (β.card * t) * 1 := by simpa using up
        _ ≤ Real.exp (β.card * t) * _ := mul_le_mul_of_nonneg_left low (by positivity)
        _ ≤ _ := by rw [← mul_assoc, ← Real.exp_add]; gcongr; nlinarith
    have h1 := (Ht.fin r ξ v).1
    refine (mul_le_mul a2 a1 (norm_nonneg _) (by positivity)).trans_eq ?_
    simp only
    rw [add_mul, Real.exp_add, sub_eq_add_neg]; ring

end GeneralLinearForms.Arcs
