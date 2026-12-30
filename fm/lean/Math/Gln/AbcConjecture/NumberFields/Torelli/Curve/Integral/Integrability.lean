import Gln.AbcConjecture.NumberFields.Torelli.Curve.Integral.Parametrization

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace Surf
variable {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {P : S.C} {a b h k : S.C → ℂ} {p q : ℤ}

theorem integralC_g_cont {Q P : S.C} (hP : P ∈ (chartAt ℂ Q).source) (hc : S.SurfaceContDiffAt 0 1 1 h P) :
    ContinuousAt (S.rd 1 1 h Q ∘ chartAt ℂ Q) P := by
  have hz := (chartAt ℂ Q).map_source hP
  have := ((param_loc Q).surfaceContDiffAt_iff_contDiffAt_pull hz).1 (by rwa [integralA_loc_chart hP])
  exact ContinuousAt.comp (f := chartAt ℂ Q) this.continuousAt ((chartAt ℂ Q).continuousAt hP)

theorem measurable_dens (hc : ∀ᶠ P in cofinite, S.SurfaceContDiffAt 0 1 1 h P) : Measurable (S.dens h) := by
  classical
  have hF : {P | ¬ S.SurfaceContDiffAt 0 1 1 h P}.Finite := Filter.eventually_cofinite.1 hc
  set F := {P | ¬ S.SurfaceContDiffAt 0 1 1 h P}
  have hG : ∀ Q, Measurable ((S.base ⁻¹' {Q} ∩ Fᶜ).piecewise (S.rd 1 1 h Q ∘ chartAt ℂ Q) 0) := by
    intro Q
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
      ((integralA_meas_B Q).inter hF.measurableSet.compl)
    intro P hP
    exact (integralC_g_cont (integralA_sub_source Q hP.1) (not_not.1 hP.2)).continuousWithinAt
  have := hF.to_subtype
  refine measurable_of_restrict_of_restrict_compl hF.measurableSet (measurable_of_countable _) ?_
  have e : ∀ P ∈ Fᶜ, S.dens h P = ∑ Q ∈ integralA_T S,
      (S.base ⁻¹' {Q} ∩ Fᶜ).piecewise (S.rd 1 1 h Q ∘ chartAt ℂ Q) 0 P := by
    intro P hP
    rw [Finset.sum_eq_single (S.base P), Set.piecewise_eq_of_mem _ _ _ (show P ∈ S.base ⁻¹' {S.base P} ∩ Fᶜ from ⟨rfl, hP⟩)]
    · rfl
    · intro Q _ hQ; exact Set.piecewise_eq_of_notMem _ _ _ (fun h => hQ (mem_singleton_iff.1 h.1).symm)
    · intro h; exact (h (integralA_mem_T _)).elim
  convert (Finset.measurable_sum _ fun Q _ => hG Q).comp (measurable_subtype_coe (p := fun P => P ∈ Fᶜ)) using 1
  funext ⟨P, hP⟩
  exact e P hP

theorem dens_bdd (hc : ∀ P, S.SurfaceContDiffAt 0 1 1 h P) : ∃ A, ∀ P, ‖S.dens h P‖ ≤ A := by
  have hb : ∀ Q, ∃ A, ∀ P ∈ closure (S.base ⁻¹' {Q}), ‖(S.rd 1 1 h Q ∘ chartAt ℂ Q) P‖ ≤ A := fun Q =>
    isClosed_closure.isCompact.exists_bound_of_continuousOn fun P hP =>
      (integralC_g_cont ((base_spec.2 Q).2 hP) (hc P)).continuousWithinAt
  choose A hA using hb
  refine ⟨∑ Q ∈ integralA_T S, |A Q|, fun P => ?_⟩
  calc ‖S.dens h P‖ ≤ A (S.base P) := hA _ P (subset_closure rfl)
    _ ≤ |A (S.base P)| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun Q => |A Q|) (fun Q _ => abs_nonneg _) (integralA_mem_T P)

theorem areaIntegrable_of_surfaceContDiffAt (hc : ∀ P, S.SurfaceContDiffAt 0 1 1 h P) : S.AreaIntegrable h := by
  obtain ⟨A, hA⟩ := dens_bdd hc
  exact Integrable.of_bound (measurable_dens (Eventually.of_forall hc)).aestronglyMeasurable A
    (ae_of_all _ hA)

theorem integralC_dens_add : S.dens (fun P => h P + k P) = fun P => S.dens h P + S.dens k P := by
  funext P; simp only [dens_eq]; ring

theorem integralC_dens_sub : S.dens (fun P => h P - k P) = fun P => S.dens h P - S.dens k P := by
  funext P; simp only [dens_eq]; ring

theorem integralC_dens_const_mul (r : ℂ) : S.dens (fun P => r * h P) = fun P => r * S.dens h P := by
  funext P; simp only [dens_eq]; ring

theorem integralC_dens_fun_mul : S.dens (fun P => a P * h P) = fun P => a P * S.dens h P := by
  funext P; simp only [dens_eq]; ring

theorem integralC_dens_conj : S.dens (fun P => conj (h P)) = fun P => conj (S.dens h P) := by
  funext P; simp only [dens_eq, map_mul, Complex.conj_ofReal]

theorem integralC_dens_sum {ι : Type*} (s : Finset ι) (F : ι → S.C → ℂ) :
    S.dens (fun P => ∑ i ∈ s, F i P) = fun P => ∑ i ∈ s, S.dens (F i) P := by
  funext P; simp only [dens_eq, Finset.sum_mul]

theorem integralC_dens_ofReal (g : S.C → ℝ) :
    S.dens (fun P => (g P : ℂ)) = fun P => ((g P * S.wt P : ℝ) : ℂ) := by
  funext P; rw [dens_eq]; push_cast; ring

theorem integralC_int_ofReal (g : S.C → ℝ) :
    S.int (fun P => (g P : ℂ)) = ((∫ P, g P * S.wt P ∂S.area : ℝ) : ℂ) := by
  simp only [int, integralC_dens_ofReal]; exact integral_ofReal

theorem integralC_norm_dens (P : S.C) : ‖S.dens h P‖ = ‖h P‖ * S.wt P := by
  rw [dens_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_pos P).le]

theorem int_congr (e : h =ᶠ[cofinite] k) : S.int h = S.int k :=
  integral_congr_ae (ae_of_cofinite (e.mono fun P hP => by simp only [dens_eq, hP]))

theorem AreaIntegrable.congr (hi : S.AreaIntegrable h) (e : h =ᶠ[cofinite] k) : S.AreaIntegrable k :=
  MeasureTheory.Integrable.congr hi (ae_of_cofinite (e.mono fun P hP => by simp only [dens_eq, hP]))

theorem AreaIntegrable.add (hi : S.AreaIntegrable h) (hk : S.AreaIntegrable k) : S.AreaIntegrable fun P => h P + k P := by
  rw [AreaIntegrable, integralC_dens_add]; exact MeasureTheory.Integrable.add hi hk

theorem AreaIntegrable.sub (hi : S.AreaIntegrable h) (hk : S.AreaIntegrable k) : S.AreaIntegrable fun P => h P - k P := by
  rw [AreaIntegrable, integralC_dens_sub]; exact MeasureTheory.Integrable.sub hi hk

theorem AreaIntegrable.const_mul (hi : S.AreaIntegrable h) (r : ℂ) : S.AreaIntegrable fun P => r * h P := by
  rw [AreaIntegrable, integralC_dens_const_mul]; exact MeasureTheory.Integrable.const_mul hi r

theorem AreaIntegrable.conj (hi : S.AreaIntegrable h) : S.AreaIntegrable fun P => conj (h P) := by
  rw [AreaIntegrable, integralC_dens_conj]
  simpa using (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hi

theorem AreaIntegrable.sum {ι : Type*} (s : Finset ι) (F : ι → S.C → ℂ) (hi : ∀ i ∈ s, S.AreaIntegrable (F i)) :
    S.AreaIntegrable fun P => ∑ i ∈ s, F i P := by
  rw [AreaIntegrable, integralC_dens_sum]; exact integrable_finset_sum s hi

theorem AreaIntegrable.fun_mul (hi : S.AreaIntegrable h) (ha : AEStronglyMeasurable a S.area) {A : ℝ} (hA : ∀ P, ‖a P‖ ≤ A) :
    S.AreaIntegrable fun P => a P * h P := by
  rw [AreaIntegrable, integralC_dens_fun_mul]; exact MeasureTheory.Integrable.bdd_mul hi ha (ae_of_all _ hA)

theorem AreaIntegrable.mono (hi : S.AreaIntegrable h) (hk : AEStronglyMeasurable (S.dens k) S.area)
    (e : ∀ᶠ P in cofinite, ‖k P‖ ≤ ‖h P‖) : S.AreaIntegrable k :=
  MeasureTheory.Integrable.mono hi hk (ae_of_cofinite (e.mono fun P hP => by
    rw [integralC_norm_dens, integralC_norm_dens]; exact mul_le_mul_of_nonneg_right hP (wt_pos P).le))

theorem int_zero : S.int (fun _ => 0) = 0 := by simp [int, dens_eq]

theorem int_add (hi : S.AreaIntegrable h) (hk : S.AreaIntegrable k) : S.int (fun P => h P + k P) = S.int h + S.int k := by
  rw [int, integralC_dens_add, integral_add hi hk]; rfl

theorem int_sub (hi : S.AreaIntegrable h) (hk : S.AreaIntegrable k) : S.int (fun P => h P - k P) = S.int h - S.int k := by
  rw [int, integralC_dens_sub, integral_sub hi hk]; rfl

theorem int_const_mul (r : ℂ) : S.int (fun P => r * h P) = r * S.int h := by
  rw [int, integralC_dens_const_mul, integral_const_mul]; rfl

theorem int_conj : S.int (fun P => conj (h P)) = conj (S.int h) := by
  rw [int, integralC_dens_conj, integral_conj]; rfl

theorem int_sum {ι : Type*} (s : Finset ι) (F : ι → S.C → ℂ) (hi : ∀ i ∈ s, S.AreaIntegrable (F i)) :
    S.int (fun P => ∑ i ∈ s, F i P) = ∑ i ∈ s, S.int (F i) := by
  rw [int, integralC_dens_sum, integral_finset_sum _ hi]; rfl

theorem int_re_mono (hi : S.AreaIntegrable h) (hk : S.AreaIntegrable k) (e : ∀ᶠ P in cofinite, (h P).re ≤ (k P).re) :
    (S.int h).re ≤ (S.int k).re := by
  have h1 := integral_re (𝕜 := ℂ) hi
  have h2 := integral_re (𝕜 := ℂ) hk
  simp only [RCLike.re_to_complex] at h1 h2
  rw [int, int, ← h1, ← h2]
  refine integral_mono_ae (by simpa using hi.re) (by simpa using hk.re) (ae_of_cofinite (e.mono fun P hP => ?_))
  simp only [dens_eq, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_right hP (wt_pos P).le

theorem int_im_eq_zero (e : ∀ P, (h P).im = 0) : (S.int h).im = 0 := by
  have : h = fun P => ((h P).re : ℂ) := funext fun P => Complex.ext (by simp) (by simp [e P])
  rw [this, integralC_int_ofReal, ofReal_im]

theorem norm_int_le : ‖S.int h‖ ≤ (S.int fun P => (‖h P‖ : ℝ)).re := by
  rw [integralC_int_ofReal, ofReal_re]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext P; exact integralC_norm_dens P

theorem integralC_mul_conj (a : S.C → ℂ) :
    (fun P => a P * conj (a P)) = fun P => ((‖a P‖ ^ 2 : ℝ) : ℂ) := by
  funext P; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem integralC_int_mul_conj (a : S.C → ℂ) :
    S.int (fun P => a P * conj (a P)) = ((∫ P, ‖a P‖ ^ 2 * S.wt P ∂S.area : ℝ) : ℂ) := by
  rw [integralC_mul_conj, integralC_int_ofReal]

theorem formNormSq_eq_integral (a : S.C → ℂ) : S.nsq a = ∫ P, ‖a P‖ ^ 2 * S.wt P ∂S.area := by
  rw [nsq, integralC_int_mul_conj, ofReal_re]

theorem formNormSq_nonneg (a : S.C → ℂ) : 0 ≤ S.nsq a := by
  rw [formNormSq_eq_integral]
  exact integral_nonneg fun P => mul_nonneg (sq_nonneg _) (wt_pos P).le

theorem int_mul_conj (a : S.C → ℂ) : S.int (fun P => a P * conj (a P)) = S.nsq a := by
  rw [formNormSq_eq_integral, integralC_int_mul_conj]

theorem integralC_intble_sq (ha : S.AreaIntegrable fun P => a P * conj (a P)) :
    Integrable (fun P => ‖a P‖ ^ 2 * S.wt P) S.area := by
  rw [AreaIntegrable, integralC_mul_conj, integralC_dens_ofReal] at ha
  refine ha.re.congr (ae_of_all _ fun P => ?_)
  simp only [RCLike.re_to_complex, ofReal_re]

theorem eq_zero_of_formNormSq_eq_zero (hc : ∀ P, S.SurfaceContDiffAt 0 1 0 a P) (h0 : S.nsq a = 0) : a = 0 := by
  have hc' : ∀ P, S.SurfaceContDiffAt 0 1 1 (fun Q => a Q * conj (a Q)) P := fun P => by
    simpa using (hc P).mul (hc P).conj
  have hi' := integralC_intble_sq (areaIntegrable_of_surfaceContDiffAt hc')
  rw [formNormSq_eq_integral, integral_eq_zero_iff_of_nonneg
    (fun P => mul_nonneg (sq_nonneg _) (wt_pos P).le) hi'] at h0
  funext P
  by_contra hP
  have hN := (hc P).eventually_ne hP
  refine (Measure.measure_pos_of_mem_nhds S.area hN).ne' (measure_mono_null (fun Q hQ => ?_) (ae_iff.1 h0))
  simp only [mem_setOf_eq, Pi.zero_apply]
  exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hQ)) (wt_pos Q).ne'

theorem schwarz (ha : S.AreaIntegrable fun P => a P * conj (a P)) (hb : S.AreaIntegrable fun P => b P * conj (b P)) :
    ‖S.int fun P => a P * conj (b P)‖ ^ 2 ≤ S.nsq a * S.nsq b := by
  have hFa := integralC_intble_sq ha
  have hFb := integralC_intble_sq hb
  have hnn : ∀ (c : S.C → ℂ) P, 0 ≤ ‖c P‖ ^ 2 * S.wt P := fun c P => mul_nonneg (sq_nonneg _) (wt_pos P).le
  have hm : ∀ (c : S.C → ℂ), Integrable (fun P => ‖c P‖ ^ 2 * S.wt P) S.area →
      MemLp (fun P => Real.sqrt (‖c P‖ ^ 2 * S.wt P)) (ENNReal.ofReal 2) S.area := by
    intro c hc
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hc.1)]
    exact hc.congr (ae_of_all _ fun P => (Real.sq_sqrt (hnn c P)).symm)
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun P => Real.sqrt_nonneg _) (ae_of_all _ fun P => Real.sqrt_nonneg _) (hm a hFa) (hm b hFb)
  have e1 : ∀ P, Real.sqrt (‖a P‖ ^ 2 * S.wt P) * Real.sqrt (‖b P‖ ^ 2 * S.wt P) =
      ‖S.dens (fun P => a P * conj (b P)) P‖ := by
    intro P
    rw [integralC_norm_dens, ← Real.sqrt_mul (hnn a P), norm_mul, Complex.norm_conj,
      show ‖a P‖ ^ 2 * S.wt P * (‖b P‖ ^ 2 * S.wt P) = (‖a P‖ * ‖b P‖ * S.wt P) ^ 2 by ring]
    exact Real.sqrt_sq (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (wt_pos P).le)
  have e2 : ∀ (c : S.C → ℂ) P, Real.sqrt (‖c P‖ ^ 2 * S.wt P) ^ (2 : ℝ) = ‖c P‖ ^ 2 * S.wt P :=
    fun c P => by rw [Real.rpow_two, Real.sq_sqrt (hnn c P)]
  simp only [e1, e2] at hH
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  have hn := (norm_integral_le_integral_norm _).trans hH
  rw [formNormSq_eq_integral, formNormSq_eq_integral]
  have hA : 0 ≤ ∫ P, ‖a P‖ ^ 2 * S.wt P ∂S.area := integral_nonneg (hnn a)
  have hB : 0 ≤ ∫ P, ‖b P‖ ^ 2 * S.wt P ∂S.area := integral_nonneg (hnn b)
  calc ‖S.int fun P => a P * conj (b P)‖ ^ 2
      ≤ (Real.sqrt (∫ P, ‖a P‖ ^ 2 * S.wt P ∂S.area) * Real.sqrt (∫ P, ‖b P‖ ^ 2 * S.wt P ∂S.area)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]

theorem integral_meas (hm : AEStronglyMeasurable (S.dens h) S.area) (f : S.C → ℂ) :
    ∫ P, f P ∂S.meas h = S.int fun P => f P * (‖h P‖ : ℝ) := by
  rw [meas, integral_withDensity_eq_integral_toReal_smul₀ hm.enorm (ae_of_all _ fun _ => enorm_lt_top), int]
  congr 1; funext P
  rw [toReal_enorm, integralC_norm_dens, dens_eq, Complex.real_smul]; push_cast; ring

theorem integrable_meas (hm : AEStronglyMeasurable (S.dens h) S.area) (f : S.C → ℂ) :
    Integrable f (S.meas h) ↔ S.AreaIntegrable fun P => f P * (‖h P‖ : ℝ) := by
  rw [meas, integrable_withDensity_iff_integrable_smul₀' hm.enorm (ae_of_all _ fun _ => enorm_lt_top), AreaIntegrable]
  congr! 1; funext P
  rw [toReal_enorm, integralC_norm_dens, dens_eq, Complex.real_smul]; push_cast; ring

theorem AreaIntegrable.finite_meas (hi : S.AreaIntegrable h) : IsFiniteMeasure (S.meas h) :=
  isFiniteMeasure_withDensity hi.2.ne

end Surf
end AbcNumberFields.Torelli
