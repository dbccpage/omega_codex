import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Defs
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Differentials
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
section
open scoped Topology Pointwise
open MeasureTheory Filter
open SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspHeightOrbitBound
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]

theorem conv_eq (μ : Measure G) [IsTwoSidedHaarMeasure μ] (φ f : G → ℝ) (x : G) :
    ∫ z, φ z * f (x * z) ∂μ = ∫ w, φ (x⁻¹ * w) * f w ∂μ := by
  rw [← integral_mul_left_eq_self (fun w => φ (x⁻¹ * w) * f w) x]
  simp

theorem conv_cont (μ : Measure G) [IsTwoSidedHaarMeasure μ] (φ : G → ℝ) (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (f : G → ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ w, |f w| ≤ M) :
    Continuous fun x => ∫ z, φ z * f (x * z) ∂μ := by
  simp_rw [conv_eq μ φ f]
  obtain ⟨Mφ, hMφ⟩ := hφ.bounded_above_of_compact_support hs
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 1)
  have hMφ0 : 0 ≤ Mφ := le_trans (norm_nonneg _) (hMφ 1)
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨K₀, hK₀, hK₀n⟩ := exists_compact_mem_nhds x₀
  have hK' : IsCompact (K₀ * tsupport φ) := hK₀.mul hs
  have hc : ∀ w, Continuous fun x : G => φ (x⁻¹ * w) * f w := fun w =>
    (hφ.comp (continuous_inv.mul continuous_const)).mul continuous_const
  refine continuousAt_of_dominated (bound := (K₀ * tsupport φ).indicator fun _ => Mφ * M) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      ((hφ.comp (continuous_const.mul continuous_id)).measurable.mul hf).aestronglyMeasurable
  · filter_upwards [hK₀n] with x hx
    refine ae_of_all _ fun w => ?_
    by_cases hw : x⁻¹ * w ∈ tsupport φ
    · have hmem : w ∈ K₀ * tsupport φ := ⟨x, hx, x⁻¹ * w, hw, by group⟩
      rw [Set.indicator_of_mem hmem, norm_mul]
      exact mul_le_mul (hMφ _) (by rw [Real.norm_eq_abs]; exact hM w) (norm_nonneg _) hMφ0
    · rw [image_eq_zero_of_notMem_tsupport hw, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg hMφ0 hM0) _
  · exact (integrable_indicator_iff hK'.measurableSet).2 (integrableOn_const hK'.measure_lt_top.ne)
  · exact ae_of_all _ fun w => (hc w).continuousAt

end CuspHeightOrbitBound
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CuspCutoffLimit

variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ}

variable {μ : Measure G} [IsTwoSidedHaarMeasure μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}

def cut (μ : Measure G) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) (b : G × Gf → ℝ) (T : ℝ) (y : G × Gf) : ℝ :=
  ∫ z, Φ z ∅ ∅ * (if T < b (y.1 * z, y.2) then (1 : ℝ) else 0) ∂μ

theorem phi_inv (hΦ : EulerPoincareKernel S μ Φ) {k : G} (hk : k ∈ S.K) (z : G) : Φ (k * z) ∅ ∅ = Φ z ∅ ∅ := by
  rw [hΦ.eqL k hk z, Matrix.mul_apply, Finset.sum_eq_single ∅]
  · have : Lam (S.adp k) ∅ ∅ = 1 := by simp [Lam]
    rw [this, one_mul]
  · intro Q _ hQ
    rw [hΦ.deg z Q ∅ (by simpa using hQ), mul_zero]
  · simp

theorem cut_props (C : Cusps S Γ Kf m) (j₀ : Fin m) (hΦ : EulerPoincareKernel S μ Φ) : ∃ c M : ℝ, 0 ≤ c ∧ 0 ≤ M ∧ ∀ T : ℝ,
    (∀ y, Continuous fun x => cut μ Φ (C.b j₀) T (x, y)) ∧
    (∀ k ∈ S.K, ∀ u ∈ Kf, ∀ w : G × Gf, cut μ Φ (C.b j₀) T (w.1 * k, w.2 * u) = cut μ Φ (C.b j₀) T w) ∧
    (∀ γ ∈ Γ, γ.1 ∈ (C.par j₀).P → ∀ w, cut μ Φ (C.b j₀) T (γ * w) = cut μ Φ (C.b j₀) T w) ∧
    (∀ w, cut μ Φ (C.b j₀) T w ≠ 0 → T - c < C.b j₀ w) ∧
    (∀ w, T + c < C.b j₀ w → cut μ Φ (C.b j₀) T w = 1) ∧ ∀ w, |cut μ Φ (C.b j₀) T w| ≤ M := by
  have hφ := hΦ.cont ∅ ∅
  have hs := hΦ.cs ∅ ∅
  obtain ⟨c, hc0, hc⟩ := lipschitz_exists_height_bound_mul_compact C _ hs.isCompact
  have hint : Integrable (fun z => |Φ z ∅ ∅|) μ := (hφ.integrable_of_hasCompactSupport hs).abs
  refine ⟨c, ∫ z, |Φ z ∅ ∅| ∂μ, hc0, integral_nonneg fun _ => abs_nonneg _, fun T => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y
    refine CuspHeightOrbitBound.conv_cont μ _ hφ hs (fun w => if T < C.b j₀ (w, y) then (1 : ℝ) else 0) ?_ 1 ?_
    · exact Measurable.ite (measurableSet_lt measurable_const (C.meas j₀ y)) measurable_const measurable_const
    · intro w; split_ifs <;> simp
  · intro k hk u hu w
    have hb : ∀ a : G, C.b j₀ (a, w.2 * u) = C.b j₀ (a, w.2) := fun a => by
      simpa using C.right j₀ 1 S.K.one_mem u hu (a, w.2)
    unfold cut
    rw [← integral_mul_left_eq_self (fun z => Φ z ∅ ∅ * (if T < C.b j₀ (w.1 * z, w.2) then (1 : ℝ) else 0)) k]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hinv : Φ z ∅ ∅ = Φ (k * z) ∅ ∅ := (phi_inv hΦ hk z).symm
    show Φ z ∅ ∅ * (if T < C.b j₀ (w.1 * k * z, w.2 * u) then (1 : ℝ) else 0) =
      Φ (k * z) ∅ ∅ * (if T < C.b j₀ (w.1 * (k * z), w.2) then (1 : ℝ) else 0)
    rw [hb, mul_assoc w.1 k z, hinv]
  · intro γ hγ hP w
    unfold cut
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have e : ((γ * w).1 * z, (γ * w).2) = γ * (w.1 * z, w.2) := by ext <;> simp [mul_assoc]
    simp only [e, C.inv j₀ γ hγ hP]
  · intro w hne
    by_contra hle
    push_neg at hle
    apply hne
    unfold cut
    have : (fun z => Φ z ∅ ∅ * (if T < C.b j₀ (w.1 * z, w.2) then (1 : ℝ) else 0)) = fun _ => 0 := by
      funext z
      by_cases hz : z ∈ tsupport fun x => Φ x ∅ ∅
      · have := hc j₀ w z hz
        rw [if_neg (not_lt.2 (by linarith [(abs_le.1 this).2])), mul_zero]
      · have : Φ z ∅ ∅ = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => Φ x ∅ ∅) hz
        rw [this, zero_mul]
    rw [this]
    simp
  · intro w hw
    unfold cut
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) hΦ.one
    by_cases hz : z ∈ tsupport fun x => Φ x ∅ ∅
    · have := hc j₀ w z hz
      simp only []
      rw [if_pos (by linarith [(abs_le.1 this).1]), mul_one]
    · have : Φ z ∅ ∅ = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => Φ x ∅ ∅) hz
      simp only [this, zero_mul]
  · intro w
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    split_ifs <;> simp

end CuspCutoffLimit
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise
open MeasureTheory Filter Set
open LocalHarmonicAnalysis UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothingOperatorForms
section cvs
variable {G A : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {V W V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [CompleteSpace V']
  (μ : Measure G) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
def bilinearRightConvolution (m : V →L[ℝ] W →L[ℝ] V') (φ : G → V) (u : G → W) (x : G) : V' := ∫ z, m (φ (x⁻¹ * z)) (u z) ∂μ
variable {m : V →L[ℝ] W →L[ℝ] V'} {φ : G → V} {u : G → W} {Lg : LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG G A}
theorem cut (cφ : HasCompactSupport φ) (hu : Continuous u) (x0 : G) :
    ∃ (B : G → V →L[ℝ] V') (N : Set G), Continuous B ∧ HasCompactSupport B ∧ N ∈ 𝓝 x0 ∧
      ∀ x ∈ N, ∀ z, x⁻¹ * z ∈ tsupport φ → B z = m.flip (u z) := by
  obtain ⟨N, cN, hN⟩ := exists_compact_mem_nhds x0
  have cK : IsCompact (N * tsupport φ) := cN.mul cφ.isCompact
  obtain ⟨f, f1, f2, -, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen cK isOpen_univ (subset_univ _)
  refine ⟨fun z => f z • m.flip (u z), N, f.continuous.smul (m.flip.continuous.comp hu), ?_, hN, fun x hx z hz => ?_⟩
  · exact HasCompactSupport.intro f2 fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  · have : z ∈ N * tsupport φ := ⟨x, hx, x⁻¹ * z, hz, by simp⟩
    show f z • _ = _
    rw [f1 this]; simp
theorem integral_convolution_congr_of_tsupport {B : G → V →L[ℝ] V'} {x : G} (hB : ∀ z, x⁻¹ * z ∈ tsupport φ → B z = m.flip (u z)) {ψ : G → V}
    (hψ : ∀ w, w ∉ tsupport φ → ψ w = 0) : ∫ z, m (ψ (x⁻¹ * z)) (u z) ∂μ = ∫ z, B z (ψ (x⁻¹ * z)) ∂μ := by
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases hz : x⁻¹ * z ∈ tsupport φ
  · simp [hB z hz]
  · simp [hψ _ hz]
theorem smooth_bilinearRightConvolution (hφ : IsLocallySmoothRestriction Lg φ) (cφ : HasCompactSupport φ) (hu : Continuous u) : IsLocallySmoothRestriction Lg (bilinearRightConvolution μ m φ u) := fun x0 => by
  obtain ⟨B, N, cB, sB, hN, hB⟩ := cut (m := m) cφ hu x0
  obtain ⟨F, a, b, -⟩ := hφ.inv.par_aux μ cB sB (g := fun z => z⁻¹) (g' := fun _ => 1) continuous_inv continuous_const x0
  refine ⟨F, a, ?_⟩
  filter_upwards [hN, b] with x hx e
  rw [← e, bilinearRightConvolution, integral_convolution_congr_of_tsupport μ (hB x hx) (fun w hw => image_eq_zero_of_notMem_tsupport hw)]
  simp
theorem rightDeriv_convolution (hφ : IsLocallySmoothRestriction Lg φ) (cφ : HasCompactSupport φ) (hu : Continuous u) (Z) (x0 : G) :
    rightLieDerivative₂ Lg Z (bilinearRightConvolution μ m φ u) x0 = -bilinearRightConvolution μ m (dL Lg Z φ) u x0 := by
  obtain ⟨B, N, cB, sB, hN, hB⟩ := cut (m := m) cφ hu x0
  have ev : ∀ᶠ x in 𝓝 x0, bilinearRightConvolution μ m φ u x = ∫ z, B z ((fun w => φ w⁻¹) (z⁻¹ * x * 1)) ∂μ := by
    filter_upwards [hN] with x hx
    rw [bilinearRightConvolution, integral_convolution_congr_of_tsupport μ (hB x hx) (fun w hw => image_eq_zero_of_notMem_tsupport hw)]
    simp
  have c : ContinuousAt (fun t => x0 * Lg.ex Z t) 0 := (continuous_const.mul (Lg.ex_cont Z)).continuousAt
  have e1 : rightLieDerivative₂ Lg Z (bilinearRightConvolution μ m φ u) x0 = rightLieDerivative₂ Lg Z (fun x => ∫ z, B z ((fun w => φ w⁻¹) (z⁻¹ * x * 1)) ∂μ) x0 := by
    have c' : Tendsto (fun t => x0 * Lg.ex Z t) (𝓝 0) (𝓝 x0) := by simpa [Lg.ex_zero] using c.tendsto
    exact EventuallyEq.deriv_eq (c'.eventually ev)
  rw [e1, hφ.inv.par_R μ cB sB continuous_inv continuous_const Z x0, bilinearRightConvolution,
    integral_convolution_congr_of_tsupport μ (hB x0 (mem_of_mem_nhds hN)) (fun w hw => dL_eq_zero_of_eventually_eq_zero (notMem_tsupport_iff_eventuallyEq.1 hw) Z), ← integral_neg]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [mul_one]
  rw [← dR_mul_left Z z⁻¹ x0 (φ := fun w => φ w⁻¹), dR_comp_inv]
  simp
end cvs
section sm
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] (S : Sym G A ι κ) (μ : Measure G) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
def mkB {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (f : V →ₗ[ℝ] W →ₗ[ℝ] W) : V →L[ℝ] W →L[ℝ] W :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap : (W →ₗ[ℝ] W) ≃ₗ[ℝ] _).toLinearMap ∘ₗ f)
variable (ι) in
def bil := mkB (V := RealExteriorMatrix ι) (W := Finset ι → ℂ)
  (LinearMap.mk₂ ℝ (fun (M : RealExteriorMatrix ι) v => complexify₂ M *ᵥ v)
        (fun a b v => by ext P; simp [complexify₂, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib])
        (fun r a v => by ext P; simp [complexify₂, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc])
        (fun a v w => by ext P; simp [Matrix.mulVec_add])
        (fun r a v => by ext P; simp [complexify₂, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]))
theorem bil_ap (M : RealExteriorMatrix ι) (v) : bil ι M v = complexify₂ M *ᵥ v := rfl
theorem complexify_mul₄ (M N : RealExteriorMatrix ι) : complexify₂ (M * N) = complexify₂ M * complexify₂ N := by
  ext P Q; simp [complexify₂, Matrix.mul_apply]
theorem bil_mul (M N : RealExteriorMatrix ι) (v) : bil ι (M * N) v = bil ι M (bil ι N v) := by
  simp [bil_ap, complexify_mul₄, Matrix.mulVec_mulVec]
theorem complexify_eps_real (i : ι) : complexify₂ (eps ℝ i) = eps ℂ i := eps_map Complex.ofRealHom i
variable {S μ} {Φ Ψ : G → RealExteriorMatrix ι} {c c' : Frm G Gf ι}
theorem smoothing_eq_convolution (x y) : smoothingOperator μ Φ c (x, y) = bilinearRightConvolution μ (bil ι) Φ (fun z => c (z, y)) x := by
  unfold bilinearRightConvolution
  rw [← integral_mul_left_eq_self (fun z => bil ι (Φ (x⁻¹ * z)) (c (z, y))) x]
  simp [smoothingOperator, bil_ap]
theorem isSmoothForm_smoothingOperator (h : IsLocallySmoothRestriction S.toLG Φ) (cs : HasCompactSupport Φ) (hc : ∀ y, Continuous fun x => c (x, y)) :
    IsSmoothForm₂ S (smoothingOperator μ Φ c) := fun y => by
  simpa only [smoothing_eq_convolution] using smooth_bilinearRightConvolution μ h cs (hc y)
theorem dRight_smoothingOperator (h : IsLocallySmoothRestriction S.toLG Φ) (cs : HasCompactSupport Φ) (hc : ∀ y, Continuous fun x => c (x, y)) (Z x) :
    dRight S Z (smoothingOperator μ Φ c) x = -smoothingOperator μ (dL S.toLG Z Φ) c x := by
  obtain ⟨x, y⟩ := x
  simp only [dRight, smoothing_eq_convolution]
  exact rightDeriv_convolution μ h cs (hc y) Z x
theorem ig (h : Continuous Ψ) (cs : HasCompactSupport Ψ) {u : G → Finset ι → ℂ} (hu : Continuous u) :
    Integrable (fun z => bil ι (Ψ z) (u z)) μ :=
  (((bil ι).continuous.comp h).clm_apply hu).integrable_of_hasCompactSupport
    (HasCompactSupport.intro cs.isCompact fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
theorem cx (hc : ∀ y, Continuous fun x => c (x, y)) (x : G × Gf) : Continuous fun z => c (x.1 * z, x.2) :=
  (hc x.2).comp (continuous_const.mul continuous_id)
theorem integrable_smoothing_integrand (h : Continuous Ψ) (cs : HasCompactSupport Ψ) (hc : ∀ y, Continuous fun x => c (x, y)) (x : G × Gf) :
    Integrable (fun z => complexify₂ (Ψ z) *ᵥ c (x.1 * z, x.2)) μ := ig h cs (cx hc x)
theorem smoothing_mul_left (h : Continuous Ψ) (cs : HasCompactSupport Ψ) (hc : ∀ y, Continuous fun x => c (x, y)) (M : RealExteriorMatrix ι) (x) :
    smoothingOperator μ (fun z => M * Ψ z) c x = bil ι M (smoothingOperator μ Ψ c x) := by
  rw [smoothingOperator, smoothingOperator, ← (bil ι M).integral_comp_comm (integrable_smoothing_integrand h cs hc x)]
  simp only [← bil_ap, bil_mul]
theorem smoothing_finset_sum {I : Type} (s : Finset I) {Ψ : I → G → RealExteriorMatrix ι} (h : ∀ i, Continuous (Ψ i)) (cs : ∀ i, HasCompactSupport (Ψ i))
    (hc : ∀ y, Continuous fun x => c (x, y)) (x) : smoothingOperator μ (fun z => ∑ i ∈ s, Ψ i z) c x = ∑ i ∈ s, smoothingOperator μ (Ψ i) c x := by
  simp only [smoothingOperator]
  rw [← integral_finsetSum _ fun i _ => integrable_smoothing_integrand (h i) (cs i) hc x]
  simp only [← bil_ap, map_sum, sum_apply]
theorem dExt_smoothing (h : IsLocallySmoothRestriction S.toLG Φ) (cs : HasCompactSupport Φ) (hc : ∀ y, Continuous fun x => c (x, y)) (x) :
    dExt S (smoothingOperator μ Φ c) x = -smoothingOperator μ (S.dl Φ) c x := by
  have s1 := fun i => (h.dL (S.Y i)).cont
  have s2 := fun i => cs_L cs (L := S.toLG) (S.Y i)
  have e : smoothingOperator μ (S.dl Φ) c x = ∑ i, bil ι (eps ℝ i) (smoothingOperator μ (dL S.toLG (S.Y i) Φ) c x) := by
    have : S.dl Φ = fun z => ∑ i ∈ Finset.univ, eps ℝ i * dL S.toLG (S.Y i) Φ z := rfl
    rw [this, smoothing_finset_sum (Ψ := fun i z => eps ℝ i * dL S.toLG (S.Y i) Φ z) _ (fun i => continuous_const.mul (s1 i)) (fun i => (s2 i).mul_left) hc]
    exact Finset.sum_congr rfl fun i _ => smoothing_mul_left (s1 i) (s2 i) hc _ x
  rw [e, dExt, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dRight_smoothingOperator h cs hc, bil_ap, complexify_eps_real, Matrix.mulVec_neg]
theorem dR_continuousLinearMap_comp {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {Lg : LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG G A} (T : V →L[ℝ] V') {φ : G → V} (hs : IsLocallySmoothRestriction Lg φ) (Z x) :
    rightLieDerivative₂ Lg Z (fun x => T (φ x)) x = T (rightLieDerivative₂ Lg Z φ x) :=
  (T.hasFDerivAt.comp_hasDerivAt 0 (hs.hR Z x)).deriv
theorem rightDeriv_bil {Lg : LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG G A} {u : G → Finset ι → ℂ} (h : IsLocallySmoothRestriction Lg Ψ) (hu : IsLocallySmoothRestriction Lg u) (Z x) :
    rightLieDerivative₂ Lg Z (fun z => bil ι (Ψ z) (u z)) x = bil ι (rightLieDerivative₂ Lg Z Ψ x) (u x) + bil ι (Ψ x) (rightLieDerivative₂ Lg Z u x) := by
  have a := ((bil ι).hasFDerivAt.comp_hasDerivAt 0 (h.hR Z x))
  have := (HasDerivAt.clm_apply a (hu.hR Z x)).deriv
  simpa [rightLieDerivative₂, Lg.ex_zero] using this
theorem integration_by_parts_compact_support (h : IsLocallySmoothRestriction S.toLG Φ) (cs : HasCompactSupport Φ) {u : G → Finset ι → ℂ} (hu : IsLocallySmoothRestriction S.toLG u) (Z) :
    ∫ z, bil ι (rightLieDerivative₂ S.toLG Z Φ z) (u z) ∂μ = -∫ z, bil ι (Φ z) (rightLieDerivative₂ S.toLG Z u z) ∂μ := by
  have hf : IsLocallySmoothRestriction S.toLG fun z => bil ι (Φ z) (u z) := (h.prod hu).comp (bil ι).isBoundedBilinearMap.contDiff
  have z0 := EulerPoincareKernelHomotopy.int_R S μ Z (f := fun z => bil ι (Φ z) (u z)) (fun z => by
    obtain ⟨F, a, b⟩ := hf z; exact ⟨F, a.contDiffAt, b⟩) cs.isCompact
    (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
  have e : ∀ z, (EulerPoincareKernelHomotopy.RightTranslationFlow S Z).D (fun z => bil ι (Φ z) (u z)) z = bil ι (rightLieDerivative₂ S.toLG Z Φ z) (u z) + bil ι (Φ z) (rightLieDerivative₂ S.toLG Z u z) :=
    fun z => rightDeriv_bil h hu Z z
  simp only [e] at z0
  rw [integral_add (ig (h.smooth_rightLieDerivative Z).cont (cs_R cs Z) hu.cont) (ig h.cont cs (hu.smooth_rightLieDerivative Z).cont)] at z0
  exact eq_neg_of_add_eq_zero_left z0
theorem smoothing_dr (h : IsLocallySmoothRestriction S.toLG Φ) (cs : HasCompactSupport Φ) (hc : IsSmoothForm₂ S c) (x) :
    smoothingOperator μ (S.dr Φ) c x = -smoothingOperator μ Φ (dExt S c) x := by
  have hc' : ∀ y, Continuous fun x => c (x, y) := fun y => (hc y).cont
  have s1 := fun i => (h.smooth_rightLieDerivative (S.Y i)).cont
  have s2 := fun i => cs_R cs (L := S.toLG) (S.Y i)
  have hu : ∀ i, IsLocallySmoothRestriction S.toLG fun z => bil ι (eps ℝ i) (c (x.1 * z, x.2)) := fun i =>
    ((hc x.2).shL x.1).comp (bil ι (eps ℝ i)).contDiff
  have hd : ∀ i z, rightLieDerivative₂ S.toLG (S.Y i) (fun z => bil ι (eps ℝ i) (c (x.1 * z, x.2))) z =
      bil ι (eps ℝ i) (dRight S (S.Y i) c (x.1 * z, x.2)) := fun i z => by
    rw [dR_continuousLinearMap_comp _ ((hc x.2).shL x.1)]; congr 1; simp only [rightLieDerivative₂, dRight, mul_assoc]
  have : S.dr Φ = fun z => ∑ i ∈ Finset.univ, rightLieDerivative₂ S.toLG (S.Y i) Φ z * eps ℝ i := rfl
  rw [this, smoothing_finset_sum (Ψ := fun i z => rightLieDerivative₂ S.toLG (S.Y i) Φ z * eps ℝ i) _ (fun i => (s1 i).mul continuous_const) (fun i => (s2 i).mul_right) hc']
  have e1 : ∀ i, smoothingOperator μ (fun z => rightLieDerivative₂ S.toLG (S.Y i) Φ z * eps ℝ i) c x =
      -∫ z, bil ι (Φ z) (bil ι (eps ℝ i) (dRight S (S.Y i) c (x.1 * z, x.2))) ∂μ := fun i => by
    have := integration_by_parts_compact_support (μ := μ) h cs (hu i) (S.Y i)
    simp only [hd] at this
    rw [← this, smoothingOperator]
    simp only [← bil_ap, bil_mul]
  have e2 : smoothingOperator μ Φ (dExt S c) x = ∑ i, ∫ z, bil ι (Φ z) (bil ι (eps ℝ i) (dRight S (S.Y i) c (x.1 * z, x.2))) ∂μ := by
    have hi : ∀ i, Continuous fun z => bil ι (eps ℝ i) (dRight S (S.Y i) c (x.1 * z, x.2)) := fun i => by
      have : (fun z => bil ι (eps ℝ i) (dRight S (S.Y i) c (x.1 * z, x.2))) = rightLieDerivative₂ S.toLG (S.Y i) (fun z => bil ι (eps ℝ i) (c (x.1 * z, x.2))) :=
        funext fun z => (hd i z).symm
      rw [this]; exact ((hu i).smooth_rightLieDerivative (S.Y i)).cont
    rw [smoothingOperator, ← integral_finsetSum _ fun i _ => ig h.cont cs (hi i)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [dExt, ← map_sum, ← bil_ap, ← complexify_eps_real]
  rw [e2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => e1 i
theorem exists_norm_smoothing_le (h : Continuous Ψ) (cs : HasCompactSupport Ψ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Frm G Gf ι) x B,
    (∀ q ∈ tsupport Ψ, ‖c (x.1 * q, x.2)‖ ≤ B) → 0 ≤ B → ‖smoothingOperator μ Ψ c x‖ ≤ C * B := by
  have I : Integrable (fun z => ‖bil ι (Ψ z)‖) μ := ((bil ι).continuous.comp h).norm.integrable_of_hasCompactSupport
    (HasCompactSupport.intro cs.isCompact fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])
  refine ⟨∫ z, ‖bil ι (Ψ z)‖ ∂μ, integral_nonneg fun _ => norm_nonneg _, fun c x B hB b0 => ?_⟩
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (I.mul_const B) (.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport Ψ
  · exact ((bil ι (Ψ z)).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB z hz) (norm_nonneg _))
  · simp [image_eq_zero_of_notMem_tsupport hz]
end sm
end SmoothingOperatorForms
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise
open MeasureTheory Filter Set
open LocalHarmonicAnalysis UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothingOperatorForms
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] {S : Sym G A ι κ} {μ : Measure G} [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
  {Φ Ψ : G → RealExteriorMatrix ι} {c c' : Frm G Gf ι} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem jc {V : Type} [TopologicalSpace V] {f : G × Gf → V} (hf : ∀ y, Continuous fun x => f (x, y)) {J : Subgroup Gf}
    (hJ : IsOpen (J : Set Gf)) (hi : ∀ x y, ∀ u ∈ J, f (x, y * u) = f (x, y)) : Continuous f :=
  continuous_iff_continuousAt.2 fun p => by
    obtain ⟨x0, y0⟩ := p
    have o : IsOpen {q : G × Gf | y0⁻¹ * q.2 ∈ J} := hJ.preimage (by fun_prop)
    have : (fun q => f q) =ᶠ[𝓝 (x0, y0)] fun q => f (q.1, y0) := by
      filter_upwards [o.mem_nhds (show (x0, y0) ∈ _ by simpa using J.one_mem)] with q hq
      have := hi q.1 y0 _ hq
      simpa using this
    exact (((hf y0).comp continuous_fst).continuousAt).congr this.symm
theorem smoothing_mul_right (hc : ∀ y, Continuous fun x => c (x, y)) (k x y) :
    smoothingOperator μ Φ c (x * k, y) = smoothingOperator μ (fun z => Φ (k⁻¹ * z)) c (x, y) := by
  simp only [smoothingOperator]
  rw [← integral_mul_left_eq_self (fun z => complexify₂ (Φ (k⁻¹ * z)) *ᵥ c (x * z, y)) k]
  simp [mul_assoc]
theorem exteriorPower_adp_mul_inv {k} (hk : k ∈ S.K) : Lam (S.adp k) * Lam (S.adp k⁻¹) = 1 := by
  rw [← Lam_mul, ← S.adjointMatrix_mul₃ hk (S.K.inv_mem hk), mul_inv_cancel, S.adjointMatrix_one₂, Lam_one]
theorem smoothing_equivariant_K (h : EulerPoincareKernel S μ Φ) (hc : ∀ y, Continuous fun x => c (x, y)) {k} (hk : k ∈ S.K) (x : G × Gf) :
    complexify₂ (Lam (S.adp k)) *ᵥ smoothingOperator μ Φ c (x.1 * k, x.2) = smoothingOperator μ Φ c x := by
  rw [smoothing_mul_right hc]
  simp only [h.eqL _ (S.K.inv_mem hk)]
  rw [smoothing_mul_left h.eulerPoincareKernel_smooth.cont h.cs' hc, ← bil_ap, ← bil_mul, exteriorPower_adp_mul_inv hk]
  simp [bil_ap, complexify₂]
theorem smoothingOperator_smul_add (h : Continuous Φ) (cs : HasCompactSupport Φ) (hc : ∀ y, Continuous fun x => c (x, y))
    (hc' : ∀ y, Continuous fun x => c' (x, y)) (s : ℂ) : smoothingOperator μ Φ (s • c + c') = s • smoothingOperator μ Φ c + smoothingOperator μ Φ c' := by
  funext x
  simp only [smoothingOperator, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [integral_add (f := fun z => s • (complexify₂ (Φ z) *ᵥ c (x.1 * z, x.2))) ((integrable_smoothing_integrand h cs hc x).smul s) (integrable_smoothing_integrand h cs hc' x), integral_smul]
theorem smoothing_eq_smul_of_eq_smul (u : ℂ) {y : Gf} {y' : Gf} (e : ∀ x, c (x, y') = u • c (x, y)) (x : G) :
    smoothingOperator μ Φ c (x, y') = u • smoothingOperator μ Φ c (x, y) := by
  simp only [smoothingOperator, e, Matrix.mulVec_smul]
  rw [integral_smul]
theorem ent_int {f : G → Finset ι → ℂ} (hf : Integrable f μ) (P) : (∫ z, f z ∂μ) P = ∫ z, f z P ∂μ :=
  ((ContinuousLinearMap.proj P : (Finset ι → ℂ) →L[ℝ] ℂ).integral_comp_comm hf).symm
theorem smoo_phiModuleDegree (h : EulerPoincareKernel S μ Φ) (hc : ∀ y, Continuous fun x => c (x, y)) {k} (hk : HasDegree₂ k c) : HasDegree₂ k (smoothingOperator μ Φ c) :=
  fun x P hP => by
  rw [smoothingOperator, ent_int (integrable_smoothing_integrand h.eulerPoincareKernel_smooth.cont h.cs' hc x)]
  refine integral_eq_zero_of_ae (.of_forall fun z => Finset.sum_eq_zero fun Q _ => ?_)
  by_cases e : Q.card = k
  · simp [complexify₂, h.deg z P Q (e ▸ hP)]
  · simp [hk _ Q e]
theorem smoothingOperator_compactSupport (cs : HasCompactSupport Φ) (hc : HasCompactSupportMod Γ c) : HasCompactSupportMod Γ (smoothingOperator μ Φ c) := by
  obtain ⟨Q, cQ, hQ⟩ := hc
  refine ⟨(fun p : (G × Gf) × G => (p.1.1 * p.2⁻¹, p.1.2)) '' (Q ×ˢ tsupport Φ),
    (cQ.prod cs.isCompact).image (by fun_prop), fun x hx => ?_⟩
  have : ∃ z, complexify₂ (Φ z) *ᵥ c (x.1 * z, x.2) ≠ 0 := by
    by_contra e
    push Not at e
    exact hx (by simp [smoothingOperator, e])
  obtain ⟨z, hz⟩ := this
  have z1 : z ∈ tsupport Φ := subset_tsupport _ fun e => hz (by ext P; simp [e, complexify₂, Matrix.mulVec, dotProduct])
  have z2 : c (x.1 * z, x.2) ≠ 0 := fun e => hz (by simp [e])
  obtain ⟨γ, hγ, q, hq, e⟩ := hQ _ z2
  refine ⟨γ, hγ, _, ⟨(q, z), ⟨hq, z1⟩, rfl⟩, ?_⟩
  have e1 : x.1 * z = γ.1 * q.1 := congrArg Prod.fst e
  have e2 : x.2 = γ.2 * q.2 := congrArg Prod.snd e
  refine Prod.ext ?_ e2
  show x.1 = γ.1 * (q.1 * z⁻¹)
  rw [← mul_assoc, ← e1]; simp
theorem form_smoothingOperator (h : EulerPoincareKernel S μ Φ) (hc : IsContinuousForm S Γ L c) : Form S Γ L (smoothingOperator μ Φ c) := by
  refine ⟨⟨fun k hk x => smoothing_equivariant_K h hc.2 hk x, fun γ hγ x => ?_, fun u x => ?_⟩, isSmoothForm_smoothingOperator h.eulerPoincareKernel_smooth h.cs' hc.2⟩
  · simp only [smoothingOperator]
    refine congrArg (fun f : G → Finset ι → ℂ => ∫ z, f z ∂μ) (funext fun z => ?_)
    rw [← hc.1.inv γ hγ (x.1 * z, x.2)]
    simp [Prod.mul_def, mul_assoc]
  · exact smoothing_eq_smul_of_eq_smul _ (fun w => hc.1.lev u (w, x.2)) x.1
theorem dExt_smoothingOperator (h : EulerPoincareKernel S μ Φ) (hc : IsSmoothForm₂ S c) : dExt S (smoothingOperator μ Φ c) = smoothingOperator μ Φ (dExt S c) := by
  funext x
  rw [dExt_smoothing h.eulerPoincareKernel_smooth h.cs' fun y => (hc y).cont, show S.dl Φ = S.dr Φ from funext h.ch,
    smoothing_dr h.eulerPoincareKernel_smooth h.cs' hc, neg_neg]
theorem norm_smoothingOperator_le (h : EulerPoincareKernel S μ Φ) : ∃ (Q : Set G) (C : ℝ), IsCompact Q ∧ ∀ (c : Frm G Gf ι), (∀ y, Continuous fun x => c (x, y)) →
    ∀ x B, (∀ q ∈ Q, ‖c (x.1 * q, x.2)‖ ≤ B) → ‖smoothingOperator μ Φ c x‖ ≤ C * B ∧ ‖dExt S (smoothingOperator μ Φ c) x‖ ≤ C * B := by
  have s := h.eulerPoincareKernel_smooth
  have c1 : Continuous (S.dl Φ) := continuous_finsetSum _ fun i _ => continuous_const.mul (s.dL (S.Y i)).cont
  have c2 : HasCompactSupport (S.dl Φ) := HasCompactSupport.intro h.cs'.isCompact fun x hx => by
    simp [Sym.dl, dL_eq_zero_of_eventually_eq_zero (notMem_tsupport_iff_eventuallyEq.1 hx)]
  obtain ⟨C1, p1, b1⟩ := exists_norm_smoothing_le (μ := μ) (Gf := Gf) s.cont h.cs'
  obtain ⟨C2, p2, b2⟩ := exists_norm_smoothing_le (μ := μ) (Gf := Gf) c1 c2
  have ne : ∃ z, Φ z ≠ 0 := by
    by_contra e
    push Not at e
    have := h.one
    simp [e] at this
  obtain ⟨z0, hz0⟩ := ne
  refine ⟨tsupport Φ ∪ tsupport (S.dl Φ), C1 + C2, h.cs'.isCompact.union c2.isCompact, fun c hc x B hB => ?_⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB z0 (Or.inl (subset_tsupport _ hz0)))
  have e1 := b1 c x B (fun q hq => hB q (Or.inl hq)) B0
  have e2 := b2 c x B (fun q hq => hB q (Or.inr hq)) B0
  rw [dExt_smoothing s h.cs' hc, norm_neg]
  constructor <;> nlinarith
end SmoothingOperatorForms
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise
open MeasureTheory Filter Set
open LocalHarmonicAnalysis UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothingOperatorForms
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] {S : Sym G A ι κ} (g : Glob G Gf)
def pin (a a' : G × Gf → ℂ) : ℂ := ∫ x in g.D, a (g.e x) * conj (a' (g.e x)) ∂g.μ
def rightTranslateFst {V : Type} (z : G) (a : G × Gf → V) : G × Gf → V := fun p => a (p.1 * z, p.2)
def dq (S : Sym G A ι κ) (Z : S.g) (a : G × Gf → ℂ) : G × Gf → ℂ := fun p => deriv (fun t => a (p.1 * S.ex Z t, p.2)) 0
def IsLatticeInvariant {V : Type} (a : G × Gf → V) : Prop := ∀ γ ∈ latticeImage g, ∀ x, a (γ * x) = a x
def TranslateProductBounded {V V' : Type} [Norm V] [Norm V'] (f : G × Gf → V) (w : G × Gf → V') : Prop :=
  ∀ N : Set G, IsCompact N → ∃ B : ℝ, ∀ x, ∀ n ∈ N, ‖f (x.1 * n, x.2)‖ * ‖w x‖ ≤ B
theorem tr_int {F : g.H → ℂ} (hF : ∀ γ ∈ g.Γ, ∀ x, F (γ * x) = F x) (h : g.H) :
    ∫ x in g.D, F (x * h) ∂g.μ = ∫ x in g.D, F x ∂g.μ := by
  have m := measurePreserving_mul_right g.μ h
  have fd : IsFundamentalDomain g.Γ ((· * h) ⁻¹' g.D) g.μ :=
    g.hD.preimage_of_equiv m.quasiMeasurePreserving Function.bijective_id fun γ x => by
      show γ.1 * x * h = γ.1 * (x * h)
      rw [mul_assoc]
  calc _ = ∫ x in (· * h) ⁻¹' g.D, F (x * h) ∂g.μ := g.hD.setIntegral_eq fd (fun γ x => by
        show F (γ.1 * x * h) = F (x * h)
        rw [mul_assoc]; exact hF _ γ.2 _)
    _ = _ := m.setIntegral_preimage_emb (MeasurableEquiv.mulRight h).measurableEmbedding F g.D
theorem e_j1 (x : g.H) (z : G) : g.e (x * g.j1 z) = ((g.e x).1 * z, (g.e x).2) := by
  have : g.e (g.j1 z) = (z, 1) := g.e.apply_symm_apply (z, 1)
  rw [map_mul, this]; simp [Prod.mul_def]
theorem e_mem {γ : g.H} (h : γ ∈ g.Γ) : g.e γ ∈ latticeImage g := ⟨γ, h, rfl⟩
variable {g}
theorem IsLatticeInvariant.rightTranslate_latticeInvariant {V : Type} {a : G × Gf → V} (h : IsLatticeInvariant g a) (z : G) : IsLatticeInvariant g (rightTranslateFst z a) := fun γ hγ x => by
  have := h γ hγ (x.1 * z, x.2)
  simpa [SmoothingOperatorForms.rightTranslateFst, Prod.mul_def, mul_assoc] using this
theorem pin_tr {a a' : G × Gf → ℂ} (h : IsLatticeInvariant g a) (h' : IsLatticeInvariant g a') (z : G) : pin g (rightTranslateFst z a) (rightTranslateFst z a') = pin g a a' := by
  have := tr_int g (F := fun x => a (g.e x) * conj (a' (g.e x))) (fun γ hγ x => by
    simp only [map_mul, h _ (e_mem g hγ), h' _ (e_mem g hγ)]) (g.j1 z)
  simp only [e_j1] at this
  exact this
theorem pin_conj (a a' : G × Gf → ℂ) : conj (pin g a a') = pin g a' a := by
  rw [pin, pin, ← integral_conj]
  exact integral_congr_ae (.of_forall fun x => by simp [mul_comm])
instance : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
theorem hdt {Lg : LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG G A} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : G → V} (h : IsLocallySmoothRestriction Lg φ) (Z) (w z : G) (t0 : ℝ) :
    HasDerivAt (fun t => φ (w * (z * Lg.ex Z t))) (rightLieDerivative₂ Lg Z φ (w * (z * Lg.ex Z t0))) t0 := by
  have a := h.hR Z (w * (z * Lg.ex Z t0))
  have b := HasDerivAt.comp_sub_const t0 t0 (by simpa using a)
  refine b.congr_of_eventuallyEq (.of_forall fun t => ?_)
  have : Lg.ex Z t = Lg.ex Z t0 * Lg.ex Z (t - t0) := by rw [← Lg.ex_add]; simp
  simp [this, mul_assoc]
theorem ce : Continuous (g.e : g.H → G × Gf) := g.e.continuous
theorem pairing_continuous_translate_mul_conj {a a' : G × Gf → ℂ} (ca : Continuous a) (ca' : Continuous a') (z : G) :
    Continuous fun x => a ((g.e x).1 * z, (g.e x).2) * conj (a' (g.e x)) :=
  (ca.comp (((continuous_fst.comp ce).mul continuous_const).prodMk (continuous_snd.comp ce))).mul
    (Complex.continuous_conj.comp (ca'.comp ce))
theorem dI {a a' : G × Gf → ℂ} (Z : S.g) (z : G) (hs : ∀ y, IsLocallySmoothRestriction S.toLG fun x => a (x, y)) (ca : Continuous a)
    (cd : Continuous (dq S Z a)) (ca' : Continuous a') {B : ℝ} (b0 : ∀ x : G × Gf, ‖a (x.1 * z, x.2)‖ * ‖a' x‖ ≤ B)
    (b1 : ∀ x : G × Gf, ∀ t : ℝ, |t| ≤ 1 → ‖dq S Z a (x.1 * (z * S.ex Z t), x.2)‖ * ‖a' x‖ ≤ B) :
    HasDerivAt (fun t => pin g (rightTranslateFst (z * S.ex Z t) a) a') (pin g (rightTranslateFst z (dq S Z a)) a') 0 := by
  have e0 : z * S.ex Z 0 = z := by simp [S.toLG.ex_zero]
  have r := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := g.μ.restrict g.D)
    (F := fun t x => a ((g.e x).1 * (z * S.ex Z t), (g.e x).2) * conj (a' (g.e x)))
    (F' := fun t x => dq S Z a ((g.e x).1 * (z * S.ex Z t), (g.e x).2) * conj (a' (g.e x)))
    (bound := fun _ => B) (s := Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
    (.of_forall fun t => (pairing_continuous_translate_mul_conj ca ca' _).aestronglyMeasurable) ?_ (pairing_continuous_translate_mul_conj cd ca' _).aestronglyMeasurable
    (.of_forall fun x t ht => ?_) (integrable_const B) (.of_forall fun x t ht => ?_)).2
  · simp only [e0] at r
    exact r
  · refine Integrable.of_bound (pairing_continuous_translate_mul_conj ca ca' _).aestronglyMeasurable B (.of_forall fun x => ?_)
    simpa [e0] using b0 (g.e x)
  · have : |t| ≤ 1 := (mem_ball_zero_iff.1 ht).le
    simpa using b1 (g.e x) t this
  · exact (hdt (hs (g.e x).2) Z (g.e x).1 z t).mul_const _
theorem dIL {a a' : G × Gf → ℂ} (h : IsLatticeInvariant g a) (h' : IsLatticeInvariant g a') (Z : S.g) (z : G) (hs : ∀ y, IsLocallySmoothRestriction S.toLG fun x => a' (x, y))
    (ca : Continuous a) (ca' : Continuous a') (cd : Continuous (dq S Z a')) {B : ℝ}
    (b0 : ∀ x : G × Gf, ‖a' x‖ * ‖a (x.1 * z, x.2)‖ ≤ B)
    (b1 : ∀ x : G × Gf, ∀ t : ℝ, |t| ≤ 1 → ‖dq S Z a' (x.1 * S.ex Z t, x.2)‖ * ‖a (x.1 * z, x.2)‖ ≤ B) :
    HasDerivAt (fun t => pin g (rightTranslateFst (S.ex Z t * z) a) a') (-pin g (rightTranslateFst z a) (dq S Z a')) 0 := by
  have H := dI (g := g) (a := a') (a' := rightTranslateFst z a) Z 1 hs ca' cd (ca.comp (by fun_prop : Continuous fun p : G × Gf => (p.1 * z, p.2)))
    (B := B) (by simpa [rightTranslateFst] using b0) (by simpa [rightTranslateFst] using b1)
  have H2 : HasDerivAt (fun t => pin g (rightTranslateFst (1 * S.ex Z (-t)) a') (rightTranslateFst z a)) ((-1 : ℝ) • pin g (rightTranslateFst 1 (dq S Z a')) (rightTranslateFst z a)) 0 :=
    HasDerivAt.scomp (h := fun t : ℝ => -t) (g₁ := fun t => pin g (rightTranslateFst (1 * S.ex Z t) a') (rightTranslateFst z a)) 0 (by simpa using H) (hasDerivAt_neg 0)
  have H3 := H2.star
  have e : (fun t => pin g (rightTranslateFst (S.ex Z t * z) a) a') = fun t => star (pin g (rightTranslateFst (1 * S.ex Z (-t)) a') (rightTranslateFst z a)) := by
    funext t
    have : star (pin g (rightTranslateFst (1 * S.ex Z (-t)) a') (rightTranslateFst z a)) = pin g (rightTranslateFst z a) (rightTranslateFst (S.ex Z (-t)) a') := by
      simpa using pin_conj (g := g) (rightTranslateFst (1 * S.ex Z (-t)) a') (rightTranslateFst z a)
    rw [this, ← pin_tr (h.rightTranslate_latticeInvariant _) h' (S.ex Z (-t))]
    congr 1
    funext p
    simp only [rightTranslateFst, mul_assoc]
    rw [← mul_assoc (S.ex Z (-t)), ← S.toLG.ex_add]
    simp [S.toLG.ex_zero]
  have : pin g (rightTranslateFst 1 (dq S Z a')) (rightTranslateFst z a) = conj (pin g (rightTranslateFst z a) (dq S Z a')) := by
    rw [pin_conj]; congr 1; funext p; simp [rightTranslateFst]
  have E : -pin g (rightTranslateFst z a) (dq S Z a') = star ((-1 : ℝ) • pin g (rightTranslateFst 1 (dq S Z a')) (rightTranslateFst z a)) := by
    rw [this, neg_smul, one_smul, star_neg]
    congr 1
    exact (Complex.conj_conj _).symm
  rw [e, E]
  exact H3
end SmoothingOperatorForms
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise
open MeasureTheory Filter Set
open LocalHarmonicAnalysis UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothingOperatorForms
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}
  {L : ArithmeticGroupCohomology.Level ℂ Gf} {Γ : Subgroup (G × Gf)} {c c' : Frm G Gf ι}
theorem ol (hL : OpenLev L) : ∃ J : Subgroup Gf, IsOpen (J : Set Gf) ∧ ∀ c : Frm G Gf ι, IsEquivariantForm₃ S Γ L c →
    ∀ x y, ∀ u ∈ J, c (x, y * u) = c (x, y) := by
  obtain ⟨-, J, o, -, h, e⟩ := hL
  refine ⟨J, o, fun c hc x y u hu => ?_⟩
  have := hc.lev ⟨u, h hu⟩ (x, y)
  simpa [e u hu] using this
theorem continuous_of_form₂ (hL : OpenLev L) (hc : Form S Γ L c) : Continuous c := by
  obtain ⟨J, o, h⟩ := ol (S := S) (Γ := Γ) hL
  exact jc (fun y => (hc.2 y).cont) o (h c hc.1)
theorem continuous_of_form0 (hL : OpenLev L) (hc : IsContinuousForm S Γ L c) : Continuous c := by
  obtain ⟨J, o, h⟩ := ol (S := S) (Γ := Γ) hL
  exact jc hc.2 o (h c hc.1)
theorem continuous_dRight_of_form (hL : OpenLev L) (hc : Form S Γ L c) (Z) : Continuous (dRight S Z c) := by
  obtain ⟨J, o, h⟩ := ol (S := S) (Γ := Γ) hL
  refine jc (fun y => ((hc.2 y).smooth_rightLieDerivative Z).cont) o fun x y u hu => ?_
  simp only [dRight, h c hc.1 _ y u hu]
theorem dq_entry_eq_dRight (hc : IsSmoothForm₂ S c) (Z Q) : dq S Z (fun p => c p Q) = fun p => dRight S Z c p Q :=
  funext fun p => ((hasDerivAt_pi.1 ((hc p.2).hR Z p.1)) Q).deriv
theorem isLatticeInvariant_dRight (hc : IsLatticeInvariant g c) (Z) : IsLatticeInvariant g (dRight S Z c) := fun γ hγ x => by
  simp only [dRight]
  congr 1
  funext t
  have := hc γ hγ (x.1 * S.ex Z t, x.2)
  simpa [Prod.mul_def, mul_assoc] using this
theorem dominated_of_compactSupport₂ {f w : Frm G Gf ι} (cf : Continuous f) (cw : Continuous w) (If : IsLatticeInvariant g f) (Iw : IsLatticeInvariant g w)
    (h : HasCompactSupportMod (latticeImage g) f ∨ HasCompactSupportMod (latticeImage g) w) : TranslateProductBounded f w := fun N cN => by
  rcases h with ⟨Q, cQ, hQ⟩ | ⟨Q, cQ, hQ⟩
  · have c1 : IsCompact ((fun p : (G × Gf) × G => (p.1.1 * p.2⁻¹, p.1.2)) '' (Q ×ˢ N)) :=
      (cQ.prod cN).image (by fun_prop)
    obtain ⟨B1, b1⟩ := cQ.exists_bound_of_continuousOn cf.continuousOn
    obtain ⟨B2, b2⟩ := c1.exists_bound_of_continuousOn cw.continuousOn
    refine ⟨|B1| * |B2|, fun x n hn => ?_⟩
    by_cases e : f (x.1 * n, x.2) = 0
    · simp [e]; positivity
    obtain ⟨γ, hγ, q, hq, E⟩ := hQ _ e
    have E1 : x.1 * n = γ.1 * q.1 := congrArg Prod.fst E
    have E2 : x.2 = γ.2 * q.2 := congrArg Prod.snd E
    have e3 : x = γ * (q.1 * n⁻¹, q.2) := Prod.ext (by
      show x.1 = γ.1 * (q.1 * n⁻¹)
      rw [← mul_assoc, ← E1]; simp) E2
    rw [E, If γ hγ q, e3, Iw γ hγ]
    exact mul_le_mul ((b1 q hq).trans (le_abs_self _)) ((b2 _ ⟨(q, n), ⟨hq, hn⟩, rfl⟩).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
  · have c1 : IsCompact ((fun p : (G × Gf) × G => (p.1.1 * p.2, p.1.2)) '' (Q ×ˢ N)) :=
      (cQ.prod cN).image (by fun_prop)
    obtain ⟨B1, b1⟩ := c1.exists_bound_of_continuousOn cf.continuousOn
    obtain ⟨B2, b2⟩ := cQ.exists_bound_of_continuousOn cw.continuousOn
    refine ⟨|B1| * |B2|, fun x n hn => ?_⟩
    by_cases e : w x = 0
    · simp [e]; positivity
    obtain ⟨γ, hγ, q, hq, rfl⟩ := hQ _ e
    have e3 : ((γ * q).1 * n, (γ * q).2) = γ * (q.1 * n, q.2) := Prod.ext (by simp [mul_assoc]) (by simp)
    rw [e3, If γ hγ, Iw γ hγ]
    exact mul_le_mul ((b1 _ ⟨(q, n), ⟨hq, hn⟩, rfl⟩).trans (le_abs_self _)) ((b2 q hq).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
theorem cpt_d (h : HasCompactSupportMod Γ c) (Z : S.g) : HasCompactSupportMod Γ (dRight S Z c) := by
  obtain ⟨Q, cQ, hQ⟩ := h
  have ce : Continuous (S.ex Z) := S.toLG.ex_cont Z
  refine ⟨(fun p : (G × Gf) × ℝ => (p.1.1 * (S.ex Z p.2)⁻¹, p.1.2)) '' (Q ×ˢ Icc (-1) 1),
    (cQ.prod isCompact_Icc).image (by fun_prop), fun x hx => ?_⟩
  have : ∃ t ∈ Icc (-1 : ℝ) 1, c (x.1 * S.ex Z t, x.2) ≠ 0 := by
    by_contra e
    push Not at e
    refine hx ?_
    have : (fun t => c (x.1 * S.ex Z t, x.2)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with t ht using e t ht
    simpa [dRight] using this.deriv_eq
  obtain ⟨t, ht, e⟩ := this
  obtain ⟨γ, hγ, q, hq, E⟩ := hQ _ e
  have E1 : x.1 * S.ex Z t = γ.1 * q.1 := congrArg Prod.fst E
  have E2 : x.2 = γ.2 * q.2 := congrArg Prod.snd E
  refine ⟨γ, hγ, _, ⟨(q, t), ⟨hq, ht⟩, rfl⟩, Prod.ext ?_ E2⟩
  show x.1 = γ.1 * (q.1 * (S.ex Z t)⁻¹)
  rw [← mul_assoc, ← E1]; simp
theorem dominated_of_isBoundedForm₂ {f w : Frm G Gf ι} (hf : IsBoundedForm₂ f) (hw : IsBoundedForm₂ w) : TranslateProductBounded f w := fun N _ => by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hw
  exact ⟨C * C', fun x n _ => mul_le_mul (hC _) (hC' x) (norm_nonneg _) ((norm_nonneg (f x)).trans (hC x))⟩
theorem TranslateProductBounded.ent {f w : Frm G Gf ι} (h : TranslateProductBounded f w) (Q P) : TranslateProductBounded (fun p => f p Q) (fun p => w p P) := fun N cN => by
  obtain ⟨B, hB⟩ := h N cN
  exact ⟨B, fun x n hn => (mul_le_mul (norm_le_pi_norm _ Q) (norm_le_pi_norm _ P) (norm_nonneg _) (norm_nonneg _)).trans (hB x n hn)⟩
theorem dI' {a a' : G × Gf → ℂ} (Z : S.g) (z : G) (hs : ∀ y, IsLocallySmoothRestriction S.toLG fun x => a (x, y)) (ca : Continuous a)
    (cd : Continuous (dq S Z a)) (ca' : Continuous a') (h : TranslateProductBounded a a') (h' : TranslateProductBounded (dq S Z a) a') :
    HasDerivAt (fun t => pin g (rightTranslateFst (z * S.ex Z t) a) a') (pin g (rightTranslateFst z (dq S Z a)) a') 0 := by
  have cN : IsCompact ((fun t => z * S.ex Z t) '' Icc (-1 : ℝ) 1) :=
    isCompact_Icc.image (continuous_const.mul (S.toLG.ex_cont Z))
  obtain ⟨B, hB⟩ := h {z} isCompact_singleton
  obtain ⟨B', hB'⟩ := h' _ cN
  exact dI Z z hs ca cd ca' (B := max B B') (fun x => (hB x z rfl).trans (le_max_left _ _)) fun x t ht =>
    (hB' x _ ⟨t, abs_le.1 ht, rfl⟩).trans (le_max_right _ _)
theorem hasDerivAt_pairingIntegral_left_translate {a a' : G × Gf → ℂ} (h : IsLatticeInvariant g a) (h' : IsLatticeInvariant g a') (Z : S.g) (z : G) (hs : ∀ y, IsLocallySmoothRestriction S.toLG fun x => a' (x, y))
    (ca : Continuous a) (ca' : Continuous a') (cd : Continuous (dq S Z a')) (d : TranslateProductBounded a a') (d' : TranslateProductBounded a (dq S Z a')) :
    HasDerivAt (fun t => pin g (rightTranslateFst (S.ex Z t * z) a) a') (-pin g (rightTranslateFst z a) (dq S Z a')) 0 := by
  have cN : IsCompact ((fun t => (S.ex Z t)⁻¹ * z) '' Icc (-1 : ℝ) 1) :=
    isCompact_Icc.image ((S.toLG.ex_cont Z).inv.mul continuous_const)
  obtain ⟨B, hB⟩ := d {z} isCompact_singleton
  obtain ⟨B', hB'⟩ := d' _ cN
  refine dIL h h' Z z hs ca ca' cd (B := max B B') (fun x => ?_) fun x t ht => ?_
  · rw [mul_comm]; exact (hB x z rfl).trans (le_max_left _ _)
  · have := hB' (x.1 * S.ex Z t, x.2) _ ⟨t, abs_le.1 ht, rfl⟩
    rw [mul_comm]
    simpa [mul_assoc] using this.trans (le_max_right _ _)
end SmoothingOperatorForms
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise
open MeasureTheory Filter Set
open LocalHarmonicAnalysis UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothingOperatorForms
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}
  {L : ArithmeticGroupCohomology.Level ℂ Gf} {c c' : Frm G Gf ι}
def ent (c : Frm G Gf ι) (P : Finset ι) : G × Gf → ℂ := fun p => c p P
variable (g) in
def PI (a a' : G × Gf → ℂ) : Prop := Integrable (fun x => a (g.e x) * conj (a' (g.e x))) (g.μ.restrict g.D)
theorem pi_of {a a' : G × Gf → ℂ} (ca : Continuous a) (ca' : Continuous a') (d : TranslateProductBounded a a') (z : G) : PI g (rightTranslateFst z a) a' := by
  obtain ⟨B, hB⟩ := d {z} isCompact_singleton
  exact Integrable.of_bound (pairing_continuous_translate_mul_conj ca ca' z).aestronglyMeasurable B (.of_forall fun x => by simpa [rightTranslateFst] using hB (g.e x) z rfl)
theorem pairingIntegrable_of_dominated {a a' : G × Gf → ℂ} (ca : Continuous a) (ca' : Continuous a') (d : TranslateProductBounded a a') : PI g a a' := by
  simpa [rightTranslateFst, PI] using pi_of (g := g) ca ca' d 1
theorem pairingIntegrable_sum_left {R : Type} {s : Finset R} {m : R → ℂ} {a : R → G × Gf → ℂ} {a' : G × Gf → ℂ} (h : ∀ r ∈ s, PI g (a r) a') :
    PI g (fun p => ∑ r ∈ s, m r * a r p) a' := by
  have := integrable_finsetSum s fun r hr => (h r hr).const_mul (m r)
  refine this.congr (.of_forall fun x => ?_)
  simp [Finset.sum_mul, mul_assoc]
theorem pairingIntegral_sum_left {R : Type} {s : Finset R} {m : R → ℂ} {a : R → G × Gf → ℂ} {a' : G × Gf → ℂ} (h : ∀ r ∈ s, PI g (a r) a') :
    pin g (fun p => ∑ r ∈ s, m r * a r p) a' = ∑ r ∈ s, m r * pin g (a r) a' := by
  simp only [pin]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun r hr => (h r hr).const_mul (m r)]
  exact integral_congr_ae (.of_forall fun x => by simp [Finset.sum_mul, mul_assoc])
theorem pairingIntegral_sum_right {R : Type} {s : Finset R} {m : R → ℂ} {a' : R → G × Gf → ℂ} {a : G × Gf → ℂ} (h : ∀ r ∈ s, PI g a (a' r)) :
    pin g a (fun p => ∑ r ∈ s, m r * a' r p) = ∑ r ∈ s, conj (m r) * pin g a (a' r) := by
  simp only [pin]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun r hr => (h r hr).const_mul (conj (m r))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [Finset.mul_sum, mul_left_comm]
theorem eps_conj (i : ι) (P Q) : conj (eps ℂ i P Q) = eps ℂ i P Q := by
  rw [← eps_map Complex.ofRealHom i]; simp
theorem dExt_ent (c : Frm G Gf ι) (p Q) : dExt S c p Q = ∑ r : ι × Finset ι, eps ℂ r.1 Q r.2 * dRight S (S.Y r.1) c p r.2 := by
  simp [dExt, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
theorem dCod_ent (c : Frm G Gf ι) (p Q) : -dCod S c p Q = ∑ r : ι × Finset ι, eps ℂ r.1 r.2 Q * dRight S (S.Y r.1) c p r.2 := by
  simp [dCod, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
structure DifferentiablePairingData (S : Sym G A ι κ) (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) (c c' : Frm G Gf ι) : Prop where
  hL : OpenLev L
  f1 : Form S (latticeImage g) L c
  f2 : Form S (latticeImage g) L c'
  d0 : TranslateProductBounded c c'
  d1 : ∀ Z, TranslateProductBounded (dRight S Z c) c'
  d2 : ∀ Z, TranslateProductBounded c (dRight S Z c')
namespace DifferentiablePairingData
variable (h : DifferentiablePairingData S g L c c')
include h
theorem c1 (Q) : Continuous (ent c Q) := (continuous_apply Q).comp (continuous_of_form₂ h.hL h.f1)
theorem c2 (Q) : Continuous (ent c' Q) := (continuous_apply Q).comp (continuous_of_form₂ h.hL h.f2)
theorem c1' (Z Q) : Continuous (ent (dRight S Z c) Q) := (continuous_apply Q).comp (continuous_dRight_of_form h.hL h.f1 Z)
theorem c2' (Z Q) : Continuous (ent (dRight S Z c') Q) := (continuous_apply Q).comp (continuous_dRight_of_form h.hL h.f2 Z)
theorem i1 (Q) : IsLatticeInvariant g (ent c Q) := fun γ hγ x => congrFun (h.f1.1.inv γ hγ x) Q
theorem i2 (Q) : IsLatticeInvariant g (ent c' Q) := fun γ hγ x => congrFun (h.f2.1.inv γ hγ x) Q
theorem s1 (Q y) : IsLocallySmoothRestriction S.toLG fun x => ent c Q (x, y) := (h.f1.2 y).app Q
theorem s2 (Q y) : IsLocallySmoothRestriction S.toLG fun x => ent c' Q (x, y) := (h.f2.2 y).app Q
theorem e1 (Z Q) : dq S Z (ent c Q) = ent (dRight S Z c) Q := dq_entry_eq_dRight h.f1.2 Z Q
theorem e2 (Z Q) : dq S Z (ent c' Q) = ent (dRight S Z c') Q := dq_entry_eq_dRight h.f2.2 Z Q
theorem bR (Z z Q P) : HasDerivAt (fun t => pin g (rightTranslateFst (z * S.ex Z t) (ent c Q)) (ent c' P))
    (pin g (rightTranslateFst z (ent (dRight S Z c) Q)) (ent c' P)) 0 := by
  have := dI' (g := g) (a := ent c Q) (a' := ent c' P) Z z (h.s1 Q) (h.c1 Q) (by rw [h.e1]; exact h.c1' Z Q) (h.c2 P)
    (h.d0.ent Q P) (by rw [h.e1]; exact (h.d1 Z).ent Q P)
  rwa [h.e1] at this
theorem bL (Z z Q P) : HasDerivAt (fun t => pin g (rightTranslateFst (S.ex Z t * z) (ent c Q)) (ent c' P))
    (-pin g (rightTranslateFst z (ent c Q)) (ent (dRight S Z c') P)) 0 := by
  have := hasDerivAt_pairingIntegral_left_translate (g := g) (a := ent c Q) (a' := ent c' P) (h.i1 Q) (h.i2 P) Z z (h.s2 P) (h.c1 Q) (h.c2 P)
    (by rw [h.e2]; exact h.c2' Z P) (h.d0.ent Q P) (by rw [h.e2]; exact (h.d2 Z).ent Q P)
  rwa [h.e2] at this
theorem gaf (Z Q P) : pin g (ent (dRight S Z c) Q) (ent c' P) = -pin g (ent c Q) (ent (dRight S Z c') P) := by
  have a := h.bR Z 1 Q P
  have b := h.bL Z 1 Q P
  have r1 : ∀ {V : Type} (f : G × Gf → V), rightTranslateFst 1 f = f := fun f => by funext p; simp [rightTranslateFst]
  simp only [one_mul, mul_one, r1] at a b
  exact a.unique b
theorem p1 (z Q P) : PI g (rightTranslateFst z (ent c Q)) (ent c' P) := pi_of (h.c1 Q) (h.c2 P) (h.d0.ent Q P) z
theorem p1' (Z z Q P) : PI g (rightTranslateFst z (ent (dRight S Z c) Q)) (ent c' P) := pi_of (h.c1' Z Q) (h.c2 P) ((h.d1 Z).ent Q P) z
theorem p2' (Z z Q P) : PI g (rightTranslateFst z (ent c Q)) (ent (dRight S Z c') P) := pi_of (h.c1 Q) (h.c2' Z P) ((h.d2 Z).ent Q P) z
theorem clL (e : dExt S c = 0) (z Q P) : ∑ r : ι × Finset ι, eps ℂ r.1 Q r.2 * pin g (rightTranslateFst z (ent (dRight S (S.Y r.1) c) r.2)) (ent c' P) = 0 := by
  rw [← pairingIntegral_sum_left fun r _ => h.p1' _ z _ P]
  have : (fun p => ∑ r : ι × Finset ι, eps ℂ r.1 Q r.2 * rightTranslateFst z (ent (dRight S (S.Y r.1) c) r.2) p) = fun _ => 0 := by
    funext p
    have := dExt_ent (S := S) c (p.1 * z, p.2) Q
    rw [e] at this
    simpa [rightTranslateFst, ent] using this.symm
  rw [this]; simp [pin]
theorem clR (e : dCod S c' = 0) (z Q P) : ∑ r : ι × Finset ι, eps ℂ r.1 r.2 P * pin g (rightTranslateFst z (ent c Q)) (ent (dRight S (S.Y r.1) c') r.2) = 0 := by
  have a := pairingIntegral_sum_right (g := g) (s := Finset.univ) (m := fun r : ι × Finset ι => eps ℂ r.1 r.2 P)
    (a' := fun r => ent (dRight S (S.Y r.1) c') r.2) (a := rightTranslateFst z (ent c Q)) fun r _ => h.p2' _ z Q _
  simp only [eps_conj] at a
  rw [← a]
  have : (fun p => ∑ r : ι × Finset ι, eps ℂ r.1 r.2 P * ent (dRight S (S.Y r.1) c') r.2 p) = fun _ => 0 := by
    funext p
    have := dCod_ent (S := S) c' p P
    rw [e] at this
    simpa [ent] using this.symm
  rw [this]; simp [pin]
theorem formInnerProduct_dExt_eq_zero (e : dCod S c' = 0) : formInnerProduct₂ g (dExt S c) c' = 0 := by
  have d : ∀ P, ent (dExt S c) P = fun p => ∑ r : ι × Finset ι, eps ℂ r.1 P r.2 * ent (dRight S (S.Y r.1) c) r.2 p :=
    fun P => funext fun p => dExt_ent c p P
  have q : ∀ Z Q P, PI g (ent (dRight S Z c) Q) (ent c' P) := fun Z Q P => pairingIntegrable_of_dominated (h.c1' Z Q) (h.c2 P) ((h.d1 Z).ent Q P)
  have i : ∀ P, PI g (ent (dExt S c) P) (ent c' P) := fun P => by
    rw [d]; exact pairingIntegrable_sum_left fun r _ => q _ _ _
  have e1 : formInnerProduct₂ g (dExt S c) c' = ∑ P, pin g (ent (dExt S c) P) (ent c' P) := by
    simp only [formInnerProduct₂, pin]
    rw [← integral_finsetSum _ fun P _ => i P]
    rfl
  have r1 : ∀ {V : Type} (f : G × Gf → V), rightTranslateFst 1 f = f := fun f => by funext p; simp [rightTranslateFst]
  have c0 : ∀ R, ∑ i, ∑ P, eps ℂ i P R * pin g (ent c R) (ent (dRight S (S.Y i) c') P) = 0 := fun R => by
    have := h.clR e 1 R R
    simpa only [r1, Fintype.sum_prod_type] using this
  have e2 : ∀ P, pin g (ent (dExt S c) P) (ent c' P) =
      ∑ i, ∑ R, eps ℂ i P R * -pin g (ent c R) (ent (dRight S (S.Y i) c') P) := fun P => by
    rw [d, pairingIntegral_sum_left fun r _ => q _ _ _, Fintype.sum_prod_type]
    simp only [h.gaf]
  rw [e1]
  simp only [e2]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun R _ => ?_
  have := c0 R
  simp only [mul_neg, Finset.sum_neg_distrib, this, neg_zero]
end DifferentiablePairingData
theorem eq_tr {Γ : Subgroup (G × Gf)} (hc : IsEquivariantForm₃ S Γ L c) {k} (hk : k ∈ S.K) (x : G × Gf) :
    c (x.1 * k, x.2) = complexify₂ (Lam (S.adp k⁻¹)) *ᵥ c x := by
  have := hc.eqK k hk x
  have l : Lam (S.adp k⁻¹) * Lam (S.adp k) = 1 := by simpa using exteriorPower_adp_mul_inv (S := S) (S.K.inv_mem hk)
  have o : complexify₂ (1 : RealExteriorMatrix ι) = 1 := by ext P Q; simp [complexify₂, Matrix.one_apply]; split_ifs <;> simp
  rw [← this, Matrix.mulVec_mulVec, ← complexify_mul₄, l, o, Matrix.one_mulVec]
variable (g c c') in
def bq (z : G) : Matrix (Finset ι) (Finset ι) ℂ := Matrix.of fun Q P => pin g (rightTranslateFst z (ent c Q)) (ent c' P)
theorem pairingMatrix_mul_right (h : DifferentiablePairingData S g L c c') {k} (hk : k ∈ S.K) (z : G) : bq g c c' (z * k) = complexify₂ (Lam (S.adp k⁻¹)) * bq g c c' z := by
  ext Q P
  simp only [bq, Matrix.of_apply, Matrix.mul_apply]
  have e : rightTranslateFst (z * k) (ent c Q) = fun p => ∑ R, complexify₂ (Lam (S.adp k⁻¹)) Q R * rightTranslateFst z (ent c R) p := funext fun p => by
    have := congrFun (eq_tr h.f1.1 hk (p.1 * z, p.2)) Q
    simpa [rightTranslateFst, ent, mul_assoc, Matrix.mulVec, dotProduct] using this
  rw [e, pairingIntegral_sum_left fun r _ => h.p1 z r P]
theorem pairingMatrix_mul_left (h : DifferentiablePairingData S g L c c') {k} (hk : k ∈ S.K) (z : G) : bq g c c' (k * z) = bq g c c' z * complexify₂ (Lam (S.adp k⁻¹)) := by
  ext Q P
  simp only [bq, Matrix.of_apply, Matrix.mul_apply]
  rw [← pin_tr ((h.i1 Q).rightTranslate_latticeInvariant (k * z)) (h.i2 P) k⁻¹]
  have e1 : rightTranslateFst k⁻¹ (rightTranslateFst (k * z) (ent c Q)) = rightTranslateFst z (ent c Q) := funext fun p => by simp [rightTranslateFst, mul_assoc]
  have e2 : rightTranslateFst k⁻¹ (ent c' P) = fun p => ∑ R, complexify₂ (Lam (S.adp k)) P R * ent c' R p := funext fun p => by
    have := congrFun (eq_tr h.f2.1 (S.K.inv_mem hk) p) P
    simpa [rightTranslateFst, ent, Matrix.mulVec, dotProduct] using this
  rw [e1, e2, pairingIntegral_sum_right fun r _ => h.p1 z Q r]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [mul_comm, S.adp_inv_eq_transpose hk, Lam_transpose]
  simp [complexify₂]
theorem fubini_inner_smoothing_eq_integral_trace (h : DifferentiablePairingData S g L c c') {Φ : G → RealExteriorMatrix ι} (hΦ : EulerPoincareKernel S g.μG Φ) :
    formInnerProduct₂ g (smoothingOperator g.μG Φ c) c' = ∫ z, ((Φ z).map Complex.ofReal * bq g c c' z).trace ∂g.μG := by
  have := g.hG
  have s := hΦ.eulerPoincareKernel_smooth
  have cs := hΦ.cs'
  have cc := continuous_of_form₂ h.hL h.f1
  have cc' := continuous_of_form₂ h.hL h.f2
  let W : Finset ι → Finset ι → g.H × G → ℂ := fun P Q p =>
    (Φ p.2 P Q : ℂ) * (c ((g.e p.1).1 * p.2, (g.e p.1).2) Q * conj (c' (g.e p.1) P))
  have cW : ∀ P Q, Continuous (W P Q) := fun P Q =>
    (Complex.continuous_ofReal.comp ((hΦ.cont P Q).comp continuous_snd)).mul
      (((continuous_apply Q).comp (cc.comp (((continuous_fst.comp (ce.comp continuous_fst)).mul continuous_snd).prodMk
        (continuous_snd.comp (ce.comp continuous_fst))))).mul
        (Complex.continuous_conj.comp ((continuous_apply P).comp (cc'.comp (ce.comp continuous_fst)))))
  obtain ⟨B, hB⟩ := h.d0 (tsupport Φ) cs.isCompact
  have iW : ∀ P Q, Integrable (W P Q) ((g.μ.restrict g.D).prod g.μG) := fun P Q => by
    have i0 : Integrable (fun z => ‖Φ z P Q‖ * B) g.μG :=
      ((hΦ.cont P Q).norm.integrable_of_hasCompactSupport (hΦ.cs P Q).norm).mul_const B
    refine (i0.comp_snd _).mono' (cW P Q).aestronglyMeasurable (.of_forall fun p => ?_)
    by_cases hz : p.2 ∈ tsupport Φ
    · have hb := hB (g.e p.1) p.2 hz
      have hb' : ‖c ((g.e p.1).1 * p.2, (g.e p.1).2) Q‖ * ‖c' (g.e p.1) P‖ ≤ B :=
        (mul_le_mul (norm_le_pi_norm _ Q) (norm_le_pi_norm _ P) (norm_nonneg _) (norm_nonneg _)).trans hb
      simp only [W, norm_mul, Complex.norm_real, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left hb' (norm_nonneg _)
    · have : Φ p.2 = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [W, this]
  have iz : ∀ x P Q, Integrable (fun z => W P Q (x, z)) g.μG := fun x P Q =>
    ((cW P Q).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro cs.isCompact fun z hz => by simp [W, image_eq_zero_of_notMem_tsupport hz])
  have eP : ∀ x P, smoothingOperator g.μG Φ c (g.e x) P * conj (c' (g.e x) P) = ∑ Q, ∫ z, W P Q (x, z) ∂g.μG := fun x P => by
    rw [smoothingOperator, ent_int (integrable_smoothing_integrand s.cont cs (fun y => cc.comp (by fun_prop)) (g.e x)), ← integral_mul_const,
      ← integral_finsetSum _ fun Q _ => iz x P Q]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp [W, Matrix.mulVec, dotProduct, complexify₂, Finset.sum_mul, mul_assoc]
  have r : ∀ P Q z, ∫ x in g.D, W P Q (x, z) ∂g.μ = (Φ z P Q : ℂ) * bq g c c' z Q P := fun P Q z =>
    integral_const_mul (μ := g.μ.restrict g.D) (Φ z P Q : ℂ) fun x => c ((g.e x).1 * z, (g.e x).2) Q * conj (c' (g.e x) P)
  have iR : ∀ P Q, Integrable (fun z => (Φ z P Q : ℂ) * bq g c c' z Q P) g.μG := fun P Q => by
    simpa only [r] using (iW P Q).integral_prod_right
  calc formInnerProduct₂ g (smoothingOperator g.μG Φ c) c' = ∫ x in g.D, ∑ P, ∑ Q, ∫ z, W P Q (x, z) ∂g.μG ∂g.μ :=
        integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun P _ => eP x P)
    _ = ∑ P, ∑ Q, ∫ x in g.D, ∫ z, W P Q (x, z) ∂g.μG ∂g.μ := by
        rw [integral_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ => (iW P Q).integral_prod_left]
        exact Finset.sum_congr rfl fun P _ => integral_finsetSum _ fun Q _ => (iW P Q).integral_prod_left
    _ = ∑ P, ∑ Q, ∫ z, (Φ z P Q : ℂ) * bq g c c' z Q P ∂g.μG := by
        refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
        rw [integral_integral_swap (f := fun x z => W P Q (x, z)) (iW P Q)]
        simp only [r]
    _ = _ := by
        simp only [← integral_finsetSum _ fun Q _ => iR _ Q]
        rw [← integral_finsetSum _ fun P _ => integrable_finsetSum _ fun Q _ => iR P Q]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp [Matrix.trace, Matrix.mul_apply]
end SmoothingOperatorForms
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ComplexConjugate ContDiff Matrix.Norms.Operator Pointwise
open MeasureTheory Filter Set
open LocalHarmonicAnalysis UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace SmoothingOperatorForms
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] {S : Sym G A ι κ} {g : Glob G Gf}
  {L : ArithmeticGroupCohomology.Level ℂ Gf} {c c' : Frm G Gf ι}
theorem fold {K0 : Set g.H} (cK : IsCompact K0) : ∃ ν : Measure g.H, IsFiniteMeasure ν ∧ (∀ᵐ y ∂ν, y ∈ K0) ∧
    ∀ F : g.H → ℂ, Continuous F → (∀ γ ∈ g.Γ, ∀ x, F (γ * x) = F x) → (∀ x, (∀ γ ∈ g.Γ, γ * x ∉ K0) → F x = 0) →
      ∫ x in g.D, F x ∂g.μ = ∫ y, F y ∂ν := by
  obtain ⟨en, hen⟩ := exists_surjective_nat g.Γ
  have mK := cK.isClosed.measurableSet
  let B : ℕ → Set g.H := fun n => {x | (en n : g.H) * x ∈ K0}
  have mB : ∀ n, MeasurableSet (B n) := fun n => mK.preimage (measurable_const_mul _)
  let U := ⋃ n, B n
  have mU : MeasurableSet U := MeasurableSet.iUnion mB
  let p : ℕ → g.H → Prop := fun n x => x ∈ B n ∨ x ∉ U
  have hm : ∀ x, ∃ n, p n x := fun x => by
    by_cases hx : x ∈ U
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr hx⟩
  have hT : Measurable fun x => (en (Nat.find (hm x)) : g.H) * x :=
    Measurable.find (f := fun n x => (en n : g.H) * x) (p := p) (fun n => measurable_const_mul _)
      (fun n => (mB n).union mU.compl) hm
  set T : g.H → g.H := fun x => (en (Nat.find (hm x)) : g.H) * x with hTd
  have tK : ∀ x ∈ U, T x ∈ K0 := fun x hx => (Nat.find_spec (hm x)).resolve_right (not_not.2 hx)
  refine ⟨Measure.map T ((g.μ.restrict g.D).restrict U), inferInstance, ?_, fun F cF iF zF => ?_⟩
  · exact (ae_map_iff hT.aemeasurable mK).2 ((ae_restrict_iff' mU).2 (.of_forall tK))
  · rw [integral_map hT.aemeasurable cF.aestronglyMeasurable,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (f := F) fun x hx => zF x fun γ hγ h => hx ?_]
    · refine integral_congr_ae (.of_forall fun x => ?_)
      exact (iF _ (en _).2 x).symm
    · obtain ⟨n, hn⟩ := hen ⟨γ, hγ⟩
      exact mem_iUnion.2 ⟨n, by simpa [B, hn] using h⟩
theorem smooth_pairingIntegral_translate {a a' : G × Gf → ℂ} (ia : IsLatticeInvariant g a) (ia' : IsLatticeInvariant g a') (ca : Continuous a) (ca' : Continuous a')
    (hs : ∀ y, IsLocallySmoothRestriction S.toLG fun x => a (x, y)) {J : Subgroup Gf} (oJ : IsOpen (J : Set Gf))
    (ra : ∀ x y, ∀ u ∈ J, a (x, y * u) = a (x, y)) {Q0 : Set (G × Gf)} (cQ : IsCompact Q0)
    (sa : ∀ p, a' p ≠ 0 → ∃ γ ∈ latticeImage g, ∃ q ∈ Q0, p = γ * q) : IsLocallySmoothRestriction S.toLG fun z => pin g (rightTranslateFst z a) a' := by
  have cK : IsCompact ((g.e.symm : G × Gf → g.H) '' Q0) := cQ.image g.e.symm.continuous
  obtain ⟨ν, fν, aν, hν⟩ := fold cK
  obtain ⟨ψ, ψ1, ψ2, -, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen cK isOpen_univ (subset_univ _)
  have := QuotientGroup.discreteTopology oJ
  have cq : Continuous fun x : g.H => (QuotientGroup.mk (g.e x).2 : Gf ⧸ J) :=
    QuotientGroup.continuous_mk.comp (continuous_snd.comp ce)
  have fin := (cK.image cq).finite_of_discrete
  have cg : Continuous fun x : g.H => (g.e x).1 := continuous_fst.comp ce
  let w : Gf ⧸ J → g.H → ℂ := fun τ x => (ψ x : ℂ) * ((if (QuotientGroup.mk (g.e x).2 : Gf ⧸ J) = τ then 1 else 0) * conj (a' (g.e x)))
  have cw : ∀ τ, Continuous (w τ) := fun τ => (Complex.continuous_ofReal.comp ψ.continuous).mul
    (((continuous_of_discreteTopology (f := fun t : Gf ⧸ J => if t = τ then (1 : ℂ) else 0)).comp cq).mul
      (Complex.continuous_conj.comp (ca'.comp ce)))
  have sw : ∀ τ, HasCompactSupport (w τ) := fun τ => HasCompactSupport.intro ψ2 fun x hx => by
    simp [w, image_eq_zero_of_notMem_tsupport hx]
  let Bm : Gf ⧸ J → g.H → ℂ →L[ℝ] ℂ := fun τ x => ContinuousLinearMap.mul ℝ ℂ (w τ x)
  have cB : ∀ τ, Continuous (Bm τ) := fun τ => (ContinuousLinearMap.mul ℝ ℂ).continuous.comp (cw τ)
  have sB : ∀ τ, HasCompactSupport (Bm τ) := fun τ => HasCompactSupport.intro ψ2 fun x hx => by
    ext; simp [Bm, w, image_eq_zero_of_notMem_tsupport hx]
  have e : ∀ z, pin g (rightTranslateFst z a) a' = ∑ τ ∈ fin.toFinset, ∫ x, Bm τ x ((fun w => a (w, τ.out)) ((g.e x).1 * z * 1)) ∂ν := fun z => by
    have i1 : ∀ τ, Integrable (fun x => Bm τ x ((fun w => a (w, τ.out)) ((g.e x).1 * z * 1))) ν := fun τ =>
      ((cB τ).clm_apply ((hs τ.out).cont.comp ((cg.mul continuous_const).mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro ψ2 fun x hx => by simp [Bm, w, image_eq_zero_of_notMem_tsupport hx])
    rw [← integral_finsetSum _ fun τ _ => i1 τ]
    refine (hν _ (pairing_continuous_translate_mul_conj ca ca' z) ?_ ?_).trans (integral_congr_ae ?_)
    · intro γ hγ x
      have := ia _ (e_mem g hγ) ((g.e x).1 * z, (g.e x).2)
      have h2 := ia' _ (e_mem g hγ) (g.e x)
      simp only [map_mul, h2]
      congr 1
      simpa [Prod.mul_def, mul_assoc] using this
    · intro x hx
      by_cases h0 : a' (g.e x) = 0
      · simp [h0]
      obtain ⟨γ, ⟨γ0, h0', rfl⟩, q, hq, E⟩ := sa _ h0
      exfalso
      refine hx γ0⁻¹ (g.Γ.inv_mem h0') ⟨q, hq, ?_⟩
      apply g.e.injective
      have E' : g.e x = g.e γ0 * q := E
      simp [E']
    · filter_upwards [aν] with y hy
      have p1 : ψ y = 1 := ψ1 hy
      have t0 : (QuotientGroup.mk (g.e y).2 : Gf ⧸ J) ∈ fin.toFinset := fin.mem_toFinset.2 ⟨y, hy, rfl⟩
      rw [Finset.sum_eq_single_of_mem _ t0 fun τ _ hτ => by simp [Bm, w, Ne.symm hτ]]
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul J (g.e y).2
      simp only [Bm, w, p1, if_true, ContinuousLinearMap.mul_apply', hu, ra _ _ u.1 u.2]
      simp [mul_comm]
  simp only [e]
  exact IsLocallySmoothRestriction.sum _ fun τ => (hs τ.out).par ν (cB τ) (sB τ) (g' := fun _ => 1) cg continuous_const
end SmoothingOperatorForms
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ContDiff Pointwise
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace RightConvolutionHeight
section cvs
variable {G A Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Group Gf]
  (μ : Measure G)

def rightConvolutionFirstVariable (φ : G → ℝ) (u : G × Gf → ℝ) (x : G × Gf) : ℝ := ∫ z, φ (x.1⁻¹ * z) * u (z, x.2) ∂μ

theorem smooth_cvol [IsLocallyFiniteMeasure μ] {Lg : LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG G A} {φ : G → ℝ} {u : G × Gf → ℝ} (hφ : IsLocallySmoothRestriction Lg φ)
    (cφ : HasCompactSupport φ) (y : Gf) (hu : Continuous fun z => u (z, y)) :
    IsLocallySmoothRestriction Lg fun x => rightConvolutionFirstVariable μ φ u (x, y) := fun x0 => by
  obtain ⟨B, N, cB, sB, hN, hB⟩ := SmoothingOperatorForms.cut (m := ContinuousLinearMap.mul ℝ ℝ) cφ hu x0
  obtain ⟨F, a, b, -⟩ := hφ.inv.par_aux μ cB sB (g := fun z => z⁻¹) (g' := fun _ => 1) continuous_inv continuous_const x0
  refine ⟨F, a, ?_⟩
  filter_upwards [hN, b] with x hx e
  rw [← e]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases hz : x⁻¹ * z ∈ tsupport φ
  · simp [hB x hx z hz, mul_comm]
  · simp [image_eq_zero_of_notMem_tsupport hz]

theorem rightConvolutionFirstVariable_right_invariant {φ : G → ℝ} {u : G × Gf → ℝ} {k : G} {v : Gf} (hk : ∀ z, φ (k⁻¹ * z) = φ z)
    (hv : ∀ z y, u (z, y * v) = u (z, y)) (x : G × Gf) : rightConvolutionFirstVariable μ φ u (x.1 * k, x.2 * v) = rightConvolutionFirstVariable μ φ u x := by
  unfold rightConvolutionFirstVariable
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [mul_inv_rev, mul_assoc, hk, hv]

theorem rightConvolutionFirstVariable_left_invariant [μ.IsMulLeftInvariant] {φ : G → ℝ} {u : G × Gf → ℝ} {γ : G × Gf} (h : ∀ w, u (γ * w) = u w) (x : G × Gf) :
    rightConvolutionFirstVariable μ φ u (γ * x) = rightConvolutionFirstVariable μ φ u x := by
  unfold rightConvolutionFirstVariable
  rw [← integral_mul_left_eq_self (fun z => φ ((γ * x).1⁻¹ * z) * u (z, (γ * x).2)) γ.1]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have e : (γ.1 * z, (γ * x).2) = γ * (z, x.2) := rfl
  simp only [e, h]
  simp [mul_assoc]

theorem exists_ne_zero_of_rightConvolution_ne_zero {φ : G → ℝ} {u : G × Gf → ℝ} {x : G × Gf} (h : rightConvolutionFirstVariable μ φ u x ≠ 0) :
    ∃ q ∈ tsupport φ, u (x.1 * q, x.2) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold rightConvolutionFirstVariable
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans (integral_zero G ℝ)
  by_cases hz : x.1⁻¹ * z ∈ tsupport φ
  · have := hc _ hz
    rw [mul_inv_cancel_left] at this
    show _ * _ = (0 : ℝ)
    rw [this, mul_zero]
  · show _ * _ = (0 : ℝ)
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

theorem rightConvolutionFirstVariable_eq_one [μ.IsMulLeftInvariant] {φ : G → ℝ} {u : G × Gf → ℝ} {x : G × Gf} (h1 : ∫ z, φ z ∂μ = 1)
    (h : ∀ q ∈ tsupport φ, u (x.1 * q, x.2) = 1) : rightConvolutionFirstVariable μ φ u x = 1 := by
  unfold rightConvolutionFirstVariable
  rw [← h1, ← integral_mul_left_eq_self φ x.1⁻¹]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases hz : x.1⁻¹ * z ∈ tsupport φ
  · have := h _ hz
    rw [mul_inv_cancel_left] at this
    show _ * _ = _
    rw [this, mul_one]
  · have h0 : φ (x.1⁻¹ * z) = 0 := image_eq_zero_of_notMem_tsupport hz
    show φ _ * _ = φ _
    rw [h0, zero_mul]

theorem continuous_rightConvolutionFirstVariable [IsFiniteMeasureOnCompacts μ] {φ : G → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {u : G × Gf → ℝ} (y : Gf) (hf : Measurable fun z => u (z, y)) (M : ℝ) (hM : ∀ w, |u (w, y)| ≤ M) :
    Continuous fun x => rightConvolutionFirstVariable μ φ u (x, y) := by
  show Continuous fun x => ∫ z, φ (x⁻¹ * z) * u (z, y) ∂μ
  obtain ⟨Mφ, hMφ⟩ := hφ.bounded_above_of_compact_support hs
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 1)
  have hMφ0 : 0 ≤ Mφ := le_trans (norm_nonneg _) (hMφ 1)
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨K₀, hK₀, hK₀n⟩ := exists_compact_mem_nhds x₀
  have hK' : IsCompact (K₀ * tsupport φ) := hK₀.mul hs
  have hc : ∀ w, Continuous fun x : G => φ (x⁻¹ * w) * u (w, y) := fun w =>
    (hφ.comp (continuous_inv.mul continuous_const)).mul continuous_const
  refine continuousAt_of_dominated (bound := (K₀ * tsupport φ).indicator fun _ => Mφ * M) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      ((hφ.comp (continuous_const.mul continuous_id)).measurable.mul hf).aestronglyMeasurable
  · filter_upwards [hK₀n] with x hx
    refine ae_of_all _ fun w => ?_
    by_cases hw : x⁻¹ * w ∈ tsupport φ
    · have hmem : w ∈ K₀ * tsupport φ := ⟨x, hx, x⁻¹ * w, hw, by group⟩
      rw [Set.indicator_of_mem hmem, norm_mul]
      exact mul_le_mul (hMφ _) (by rw [Real.norm_eq_abs]; exact hM w) (norm_nonneg _) hMφ0
    · rw [image_eq_zero_of_notMem_tsupport hw, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg hMφ0 hM0) _
  · exact (integrable_indicator_iff hK'.measurableSet).2 (integrableOn_const hK'.measure_lt_top.ne)
  · exact ae_of_all _ fun w => (hc w).continuousAt

theorem abs_rightConvolutionFirstVariable_le [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] {φ : G → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {u : G × Gf → ℝ} {M : ℝ} (hM : ∀ w, |u w| ≤ M) (x : G × Gf) : |rightConvolutionFirstVariable μ φ u x| ≤ (∫ z, |φ z| ∂μ) * M := by
  have hint : Integrable (fun z => |φ z|) μ := (hφ.integrable_of_hasCompactSupport hs).abs
  have e : ∫ z, |φ (x.1⁻¹ * z)| ∂μ = ∫ z, |φ z| ∂μ := integral_mul_left_eq_self (fun z => |φ z|) x.1⁻¹
  rw [← e, ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hint.comp_mul_left x.1⁻¹).mul_const M) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
end cvs
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ}

theorem bump (S : Sym G A ι κ) (μ : Measure G) [μ.IsHaarMeasure] : ∃ φ : G → ℝ, IsLocallySmoothRestriction S.toLG φ ∧ HasCompactSupport φ ∧
    (∀ k ∈ S.K, ∀ z, φ (k * z) = φ z) ∧ ∫ z, φ z ∂μ = 1 := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤) (S.U_open.mem_nhds S.U_zero)
  have sm : IsLocallySmoothRestriction S.toLG fun z => ψ (S.pt z⁻¹) := S.smooth_pt₂.inv.comp h3
  have cs : HasCompactSupport fun z => ψ (S.pt z⁻¹) := by
    refine HasCompactSupport.intro ((S.proper _ h1 h2).inv) fun z hz => ?_
    exact image_eq_zero_of_notMem_tsupport (f := ψ) (by simpa [Sym.pt] using hz)
  have pos : 0 < ∫ z, ψ (S.pt z⁻¹) ∂μ :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : G)) sm.cont cs
      (fun z => (h4 ⟨_, rfl⟩).1) (by simp [S.pt_one, h5])
  refine ⟨fun z => (∫ z, ψ (S.pt z⁻¹) ∂μ)⁻¹ * ψ (S.pt z⁻¹), IsLocallySmoothRestriction.mul (smooth_const_lieGroup _) sm, cs.mul_left, fun k hk z => ?_, ?_⟩
  · simp only [mul_inv_rev, S.pt_R (S.K.inv_mem hk)]
  · rw [integral_const_mul, inv_mul_cancel₀ pos.ne']

theorem smooth_cut (C : Cusps S Γ Kf m) (j : Fin m) : ∃ c : ℝ, 0 ≤ c ∧ ∀ T : ℝ, ∃ χ : G × Gf → ℝ,
    (∀ y, IsLocallySmoothRestriction S.toLG fun x => χ (x, y)) ∧
    (∀ k ∈ S.K, ∀ v ∈ Kf, ∀ w : G × Gf, χ (w.1 * k, w.2 * v) = χ w) ∧
    (∀ γ ∈ Γ, γ.1 ∈ (C.par j).P → ∀ w, χ (γ * w) = χ w) ∧
    (∀ w, χ w ≠ 0 → T - c < C.b j w) ∧ ∀ w, T + c < C.b j w → χ w = 1 := by
  let μ : Measure G := Measure.haar
  obtain ⟨φ, sm, cs, hK, h1⟩ := bump S μ
  obtain ⟨c, hc0, hc⟩ := CuspCutoffLimit.lipschitz_exists_height_bound_mul_compact C _ cs.isCompact
  refine ⟨c + c, by linarith, fun T => ?_⟩
  let u₀ : G × Gf → ℝ := fun w => if T < C.b j w then 1 else 0
  have hy : ∀ (v) (hv : v ∈ Kf) (a : G) (y : Gf), C.b j (a, y * v) = C.b j (a, y) := fun v hv a y => by
    simpa using C.right j 1 S.K.one_mem v hv (a, y)
  have hcutoffAbsLeOne : ∀ w, |u₀ w| ≤ 1 := fun w => by simp only [u₀]; split_ifs <;> simp
  have u1c : ∀ y, Continuous fun x => rightConvolutionFirstVariable μ φ u₀ (x, y) := fun y =>
    continuous_rightConvolutionFirstVariable μ sm.cont cs y (Measurable.ite (measurableSet_lt measurable_const (C.meas j y)) measurable_const measurable_const)
      1 (fun w => hcutoffAbsLeOne _)
  have kinv : ∀ k ∈ S.K, ∀ z, φ (k⁻¹ * z) = φ z := fun k hk z => hK _ (S.K.inv_mem hk) z
  have u1v : ∀ v ∈ Kf, ∀ z y, rightConvolutionFirstVariable μ φ u₀ (z, y * v) = rightConvolutionFirstVariable μ φ u₀ (z, y) := fun v hv z y => by
    have := rightConvolutionFirstVariable_right_invariant (Gf := Gf) μ (φ := φ) (u := u₀) (k := 1) (v := v) (by simp) (fun z y => by simp only [u₀, hy v hv]) (z, y)
    simpa using this
  refine ⟨rightConvolutionFirstVariable μ φ (rightConvolutionFirstVariable μ φ u₀), fun y => smooth_cvol μ sm cs y (u1c y), fun k hk v hv w => ?_, fun γ hγ hP w => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · exact rightConvolutionFirstVariable_right_invariant μ (kinv k hk) (u1v v hv) w
  · refine rightConvolutionFirstVariable_left_invariant μ (fun w => rightConvolutionFirstVariable_left_invariant μ (fun w => ?_) w) w
    simp only [u₀, C.inv j γ hγ hP]
  · obtain ⟨q, hq, h⟩ := exists_ne_zero_of_rightConvolution_ne_zero μ hw
    obtain ⟨q', hq', h'⟩ := exists_ne_zero_of_rightConvolution_ne_zero μ h
    have e : u₀ ((w.1 * q) * q', w.2) ≠ 0 := h'
    have hb : T < C.b j ((w.1 * q) * q', w.2) := by
      by_contra hn
      exact e (if_neg hn)
    have a1 := hc j (w.1 * q, w.2) q' hq'
    have a2 := hc j w q hq
    simp only at a1
    linarith [(abs_le.1 a1).2, (abs_le.1 a2).2]
  · refine rightConvolutionFirstVariable_eq_one μ h1 fun q hq => rightConvolutionFirstVariable_eq_one μ h1 fun q' hq' => ?_
    have a1 := hc j (w.1 * q, w.2) q' hq'
    have a2 := hc j w q hq
    simp only at a1
    exact if_pos (by linarith [(abs_le.1 a1).1, (abs_le.1 a2).1])

end RightConvolutionHeight
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical ContDiff
open MeasureTheory Filter Set
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace RightConvolutionHeight
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ} {L : ArithmeticGroupCohomology.Level ℂ Gf}

theorem dExt_loc {f g : Frm G Gf ι} (γ x : G × Gf) (h : ∀ᶠ w in 𝓝 x.1, f (w, x.2) = g (γ * (w, x.2))) :
    dExt S f x = dExt S g (γ * x) := by
  unfold dExt
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have c : Tendsto (fun t => x.1 * S.ex (S.Y i) t) (𝓝 0) (𝓝 x.1) := by
    have cc : Continuous fun t => x.1 * S.ex (S.Y i) t := continuous_const.mul (S.toLG.ex_cont _)
    simpa [S.toLG.ex_zero] using cc.tendsto 0
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [c.eventually h] with t e
  rw [e]
  congr 1
  ext <;> simp [mul_assoc]

theorem isSmoothForm_glue (C : Cusps S Γ Kf m) (j₀ : Fin m) {Q : Set G} {Cl T₃ : ℝ} (hQ : Q ∈ 𝓝 (1 : G))
    (hl : ∀ j (w : G × Gf), ∀ q ∈ Q, |C.b j (w.1 * q, w.2) - C.b j w| ≤ Cl) (h0 : 0 ≤ Cl) (hT : 2 * Cl ≤ T₃)
    {v : Frm G Gf ι} (hinv : ∀ γ ∈ CuspCutoffLimit.stab Γ (C.par j₀).P, ∀ x, v (γ * x) = v x) (hv : IsSmoothForm₂ S v)
    (hs : ∀ y, v y ≠ 0 → T₃ < C.b j₀ y) : IsSmoothForm₂ S (CuspCutoffLimit.glue C j₀ v) := fun y x₀ => by
  have hN := CuspCutoffLimit.nhd_of Q hQ x₀
  by_cases hA : ∃ γ ∈ Γ, Cl < C.b j₀ (γ * (x₀, y))
  · obtain ⟨γ, hγ, hb⟩ := hA
    have hc' : IsLocallySmoothRestriction S.toLG fun x : G => v (γ * (x, y)) := (hv (γ.2 * y)).shL γ.1
    obtain ⟨F, hF, ev⟩ := hc' x₀
    refine ⟨F, hF, ?_⟩
    filter_upwards [hN, ev] with x hx e
    have := CuspCutoffLimit.near C Q Cl hl x₀ x y hx γ j₀
    rw [← e]
    exact CuspCutoffLimit.glue_eq C j₀ v hinv hγ (by linarith [(abs_le.1 this).1])
  · push Not at hA
    refine ⟨fun _ => 0, contDiff_const, ?_⟩
    filter_upwards [hN] with x hx
    by_cases hp : ∃ γ ∈ Γ, 0 < C.b j₀ (γ * (x, y))
    · obtain ⟨γ, hγ, hb⟩ := hp
      rw [CuspCutoffLimit.glue_eq C j₀ v hinv hγ hb]
      by_contra hne
      have h1 := hs _ hne
      have h2 := CuspCutoffLimit.near C Q Cl hl x₀ x y hx γ j₀
      linarith [(abs_le.1 h2).2, hA γ hγ]
    · exact CuspCutoffLimit.glue_zero C j₀ v hp

theorem cut_main (C : Cusps S Γ Kf 1) (hK : L.K ≤ Kf) {c γ₀ : Frm G Gf ι} {T : ℝ}
    (hγ₀ : Form S (CuspCutoffLimit.stab Γ (C.par 0).P) L γ₀) (hc : Form S Γ L c)
    (hT : ∀ x, T < C.b 0 x → c x = dExt S γ₀ x) : ∃ γ, Form S Γ L γ ∧ HasCompactSupportMod Γ (c - dExt S γ) := by
  obtain ⟨T₀, hT₀, hg⟩ := CuspCutoffLimit.glue_form (ι := ι) C 0 L hK
  obtain ⟨cc, hcc, hcut⟩ := smooth_cut C 0
  obtain ⟨Q, Cl, hQ, h0, hl⟩ := CuspCutoffLimit.lipschitz_exists_compact_nhds_height_bound C
  set T₃ := max T₀ (2 * Cl) with hT₃
  obtain ⟨χ, sm, rt, lf, sup, one⟩ := hcut (T₃ + cc)
  let v : Frm G Gf ι := fun x => χ x • γ₀ x
  have hrt : ∀ x : G × Gf, ∀ u ∈ Kf, χ (x.1, x.2 * u) = χ x := fun x u hu => by
    simpa using rt 1 S.K.one_mem u hu x
  have he : IsEquivariantForm₃ S (CuspCutoffLimit.stab Γ (C.par 0).P) L v := by
    refine ⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩
    · have : χ (x.1 * k, x.2) = χ x := by simpa using rt k hk 1 Kf.one_mem x
      simp only [v, this, Matrix.mulVec_smul, hγ₀.1.eqK k hk x]
    · simp only [v, hγ₀.1.inv γ hγ x, lf γ (Subgroup.mem_inf.1 hγ).1 (Subgroup.mem_comap.1 (Subgroup.mem_inf.1 hγ).2) x]
    · simp only [v, hγ₀.1.lev u x, hrt x u (hK u.2)]
      exact smul_comm _ _ _
  have hsm : IsSmoothForm₂ S v := fun y => (sm y).smul (hγ₀.2 y)
  have hsup : ∀ y, v y ≠ 0 → T₃ < C.b 0 y := fun y hy => by
    have : χ y ≠ 0 := fun h => hy (by simp [v, h])
    have := sup y this
    linarith
  have hF0 := hg v T₃ (le_max_left _ _) ⟨he, fun y => (hsm y).cont⟩ hsup
  have hF : Form S Γ L (CuspCutoffLimit.glue C 0 v) :=
    ⟨hF0.1, isSmoothForm_glue C 0 hQ hl h0 (le_max_right _ _) he.inv hsm hsup⟩
  refine ⟨_, hF, ?_⟩
  obtain ⟨Q', cQ, hQ'⟩ := C.cpt (max T (T₃ + cc + cc) + Cl + Cl + 1)
  refine ⟨Q', cQ, fun x hx => hQ' x ?_⟩
  intro j γ hγ
  obtain rfl : j = 0 := Subsingleton.elim _ _
  by_contra hb
  push Not at hb
  apply hx
  have hm := le_max_left T (T₃ + cc + cc)
  have hm' := le_max_right T (T₃ + cc + cc)
  have hT0 : 0 ≤ T₃ := le_trans hT₀ (le_max_left _ _)
  have ev : ∀ᶠ w in 𝓝 x.1, CuspCutoffLimit.glue C 0 v (w, x.2) = γ₀ (γ * (w, x.2)) := by
    filter_upwards [CuspCutoffLimit.nhd_of Q hQ x.1] with w hw
    have h2 := (abs_le.1 (CuspCutoffLimit.near C Q Cl hl x.1 w x.2 hw γ 0)).1
    have e : γ * (x.1, x.2) = γ * x := rfl
    rw [e] at h2
    rw [CuspCutoffLimit.glue_eq C 0 v he.inv hγ (by linarith)]
    simp only [v]
    rw [one _ (by linarith), one_smul]
  have e1 := dExt_loc (S := S) γ x ev
  have e2 : dExt S γ₀ (γ * x) = c x := by
    rw [← hT _ (by linarith), hc.1.inv γ hγ x]
  show c x - dExt S (CuspCutoffLimit.glue C 0 v) x = 0
  rw [e1, e2, sub_self]

end RightConvolutionHeight
end LocallySymmetricDeRham
end
end
