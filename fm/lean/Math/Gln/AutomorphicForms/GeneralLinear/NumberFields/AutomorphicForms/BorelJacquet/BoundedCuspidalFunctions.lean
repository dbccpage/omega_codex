import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Basic
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

namespace BorelJacquetSmoothVectors
section
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
theorem der_mem {F : Submodule ℂ V} (hF : IsClosed (F : Set V)) {c : ℝ → V} {c' : V} (m : ∀ t, c t ∈ F) (h : HasDerivAt c c' 0) : c' ∈ F :=
  hF.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h) (.of_forall fun t => F.smul_of_tower_mem _ (F.sub_mem (m t) (m 0)))
theorem der_map {F : Submodule ℂ V} (j : V →ₗ[ℂ] V') (hj : ∀ w ∈ F, ‖j w‖ ≤ ‖w‖) {c : ℝ → V} {c' : V} (m : ∀ t, c t ∈ F) (m' : c' ∈ F)
    (h : HasDerivAt c c' 0) : HasDerivAt (fun t => j (c t)) (j c') 0 := by
  rw [hasDerivAt_iff_isLittleO] at h ⊢
  refine (Asymptotics.IsBigO.of_bound 1 (.of_forall fun t => ?_)).trans_isLittleO h
  rw [one_mul, ← j.map_smul_of_tower, ← map_sub, ← map_sub]
  exact hj _ (F.sub_mem (F.sub_mem (m t) (m 0)) (F.smul_of_tower_mem _ m'))
theorem cont_map {F : Submodule ℂ V} (j : V →ₗ[ℂ] V') (hj : ∀ w ∈ F, ‖j w‖ ≤ ‖w‖) : ContinuousOn j F :=
  (LipschitzOnWith.of_dist_le_mul (K := 1) fun x hx y hy => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]; exact hj _ (F.sub_mem hx hy)).continuousOn
end

theorem l1_le {X : Type} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m] {f : X → ℝ} (a : Integrable f m)
    (b : Integrable (fun x => f x ^ 2) m) : (∫ x, f x ∂m) ^ 2 ≤ ∫ x, f x ^ 2 ∂m := by
  have := integral_mono ((a.const_mul (2 * ∫ x, f x ∂m)).sub (integrable_const ((∫ x, f x ∂m) ^ 2))) b fun x => by
    simp only [Pi.sub_apply]; nlinarith [sq_nonneg (f x - ∫ x, f x ∂m)]
  simp only [Pi.sub_apply] at this
  rw [integral_sub (a.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul] at this
  linarith

def co : AdelicBoundedContinuous k n →ₗ[ℂ] (G k n → ℂ) where
  toFun w := w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace in
variable (n η) in
theorem lin : Lin fun w : AdelicBoundedContinuous k n => IsCuspidalFunction₂ w ∧ Central η w := by
  unfold IsCuspidalFunction₂ RankinSelbergDefinitions.IsInvariantRationalUnipotentFromRow
  refine lin_and (lin_and ?_ ?_) ?_
  · exact lin_all fun γ => lin_all fun g => lin_all fun _ => lin_eq (e (RankinSelbergDefinitions.rat γ * g)) (e g)
  · refine lin_all fun i => lin_all fun _ => lin_all fun _ => lin_all fun g => ?_
    obtain ⟨L, hL⟩ := av (n := n) (adelicAnalysis_average_holds k (Blk n i)) (fun x => uni x * g) (cont_uni.mul continuous_const)
    exact lin_congr (fun φ => by rw [← hL]; rfl) (lin_eq L 0)
  · exact lin_all fun z => lin_all fun g => lin_eq (e (blockScalarDiagonal n z * g)) (η z • e g)

theorem ll (b : Base η μ U J) {w : AdelicBoundedContinuous k n} (c : IsCuspidalFunction₂ w) (z : Central η w) : Spectrum.LL η w :=
  have := b.ms.1
  ⟨⟨w.continuous.measurable, c.1, z, .of_bound w.continuous.aestronglyMeasurable ‖w‖ (.of_forall w.norm_coe_le_norm)⟩,
    fun i h h' => .of_forall (c.2 i h h')⟩
theorem form {w : AdelicBoundedContinuous k n} (c : IsCuspidalFunction₂ w) (z : Central η w) (h : ⇑w ≠ 0) : IsCuspForm w :=
  (adelicAnalysis_cusp_holds k n w).2 w.continuous c (fun x => ⟨_, z x⟩) ⟨_, w.norm_coe_le_norm⟩ h
theorem nsq (b : Base η μ U J) {f : G k n → ℂ} (h : Spectrum.LL η f) : ‖J f‖ ^ 2 = ∫ g, ‖f g‖ ^ 2 ∂m1 k n := by
  have := b.inn h h
  simp only [sc, inner_self_eq_norm_sq_to_K, Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal] at this
  exact Complex.ofReal_injective (Eq.trans (by simp) this)
theorem int2 {f : G k n → ℂ} (h : Spectrum.LL η f) : Integrable (fun g => ‖f g‖ ^ 2) (m1 k n) :=
  (memLp_two_iff_integrable_sq_norm h.1.1.aestronglyMeasurable).1 h.1.2.2.2
theorem int1 (b : Base η μ U J) {f : G k n → ℂ} (h : Spectrum.LL η f) : Integrable f (m1 k n) :=
  have := b.ms.1
  h.1.2.2.2.integrable one_le_two
theorem le1 (b : Base η μ U J) {f : G k n → ℂ} (h : Spectrum.LL η f) : ∫ g, ‖f g‖ ∂m1 k n ≤ ‖J f‖ :=
  have := b.ms.1
  (pow_le_pow_iff_left₀ (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ((l1_le _ (int1 b h).norm (int2 h)).trans_eq (nsq b h).symm)
theorem le2 (b : Base η μ U J) {w : AdelicBoundedContinuous k n} (c : IsCuspidalFunction₂ w) (z : Central η w) : ‖J w‖ ≤ ‖w‖ := by
  have := b.ms.1
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [nsq b (ll b c z)]
  exact (integral_mono (int2 (ll b c z)) (integrable_const (‖w‖ ^ 2)) fun g =>
    pow_le_pow_left₀ (norm_nonneg _) (w.norm_coe_le_norm g) 2).trans_eq (by simp)
theorem godement_good_kernel_convolution_bound (b : Base η μ U J) {β : G k n → ℂ} (h : Good η β) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : AdelicBoundedContinuous k n, IsCuspidalFunction₂ w → Central η w → ∀ g,
    ‖rightConvolution₆ β w g‖ ≤ C * ∫ x, ‖w x‖ ∂m1 k n ∧ ‖rightConvolution₆ β w g‖ ≤ C * ‖J w‖ := by
  obtain ⟨C, hC⟩ := h.godementBound₄
  refine ⟨|C|, abs_nonneg _, fun w c z g => ?_⟩
  have := ((hC w c z).1 g).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (integral_nonneg fun _ => norm_nonneg _))
  exact ⟨this, this.trans (mul_le_mul_of_nonneg_left (le1 b (ll b c z)) (abs_nonneg _))⟩
theorem smoothVector_convolution_of_good {β : G k n → ℂ} (h : Good η β) {w : AdelicBoundedContinuous k n} (c : IsCuspidalFunction₂ w) (z : Central η w) : IsSmoothBoundedCuspidalVector η (rightConvolution₆ β w) :=
  let ⟨a, b, d⟩ := h.smooth w w.continuous; let ⟨w', e, s, _⟩ := h.bc w
  ⟨a.2, b c, d z, w', e, s⟩
end BorelJacquetSmoothVectors
end GeneralLinearForms.BorelJacquet
