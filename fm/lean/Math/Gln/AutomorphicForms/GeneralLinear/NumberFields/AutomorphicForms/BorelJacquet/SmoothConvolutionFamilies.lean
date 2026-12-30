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

namespace SmoothConvolutionFamilies
section
variable {X A : Type} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup A] [NormedSpace ℝ A]
def ap (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] : C(X, A →L[ℝ] F) →L[ℝ] C(X, A) →L[ℝ] C(X, F) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun L h => (⟨fun x => L x (h x), L.continuous.clm_apply h.continuous⟩ : C(X, F)))
    (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp) fun _ _ _ => by ext; simp) 1 fun L h =>
    (ContinuousMap.norm_le _ (by positivity)).2 fun x => by
      rw [one_mul]; exact (L x).le_of_opNorm_le_of_le (L.norm_coe_le_norm x) (h.norm_coe_le_norm x)
theorem contDiff_continuousMap_comp (m : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (b : C(A, F)), ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b →
    ContDiff ℝ m fun f : C(X, A) => b.comp f := by
  induction m with
  | zero => exact fun F _ _ b _ _ => contDiff_zero.2 b.continuous_postcomp
  | succ m ih =>
    intro F _ _ b hb cb
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ b) := hb.fderiv_right (by simp)
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨_, (ap F).contDiff.comp (ih _ ⟨_, hd.continuous⟩ hd (cb.fderiv ℝ)), fun f => ?_⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c c0
    obtain ⟨δ, d0, h⟩ := Metric.uniformContinuous_iff.1 ((cb.fderiv ℝ).uniformContinuous_of_continuous hd.continuous) c c0
    filter_upwards [Metric.ball_mem_nhds 0 d0] with g hg
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    have := (convex_ball (f x) δ).norm_image_sub_le_of_norm_fderiv_le' (f := b) (φ := fderiv ℝ b (f x)) (C := c) (y := f x + g x)
      (fun y _ => hb.differentiable (by simp) y) (fun y hy => by rw [← dist_eq_norm]; exact (h hy).le) (Metric.mem_ball_self d0)
      (by simpa using (g.norm_coe_le_norm x).trans_lt (mem_ball_zero_iff.1 hg))
    rw [add_sub_cancel_left] at this
    exact this.trans (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) c0.le)
end
theorem rm {X A : Type} [TopologicalSpace X] [CompactSpace X] [NormedRing A] [NormedAlgebra ℝ A] (p : C(X, A)) :
    ∃ L : A →L[ℝ] C(X, A), ∀ z x, L z x = z * p x :=
  ⟨((ContinuousLinearMap.mul ℝ C(X, A)).flip p).comp (ContinuousLinearMap.const ℝ X), fun _ _ => rfl⟩

open GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC in
theorem lam {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (m : Measure X) {a : X → ℂ} (ha : Integrable a m)
    {j : X → G k n} (hj : Measurable j) (w : AdelicBoundedContinuous k n) : ∃ L : C(X, ℝ) →L[ℝ] AdelicBoundedContinuous k n, ∀ c g, L c g = ∫ x, a x * c x * w (g * j x) ∂m := by
  have i : ∀ c : C(X, ℝ), Integrable (fun x => a x * c x) m := fun c => ha.mul_bdd (c := ‖c‖)
    (Complex.continuous_ofReal.comp c.continuous).aestronglyMeasurable (.of_forall fun x => by rw [Complex.norm_real]; exact c.norm_coe_le_norm x)
  refine ⟨LinearMap.mkContinuous ⟨⟨fun c => cb (i c) hj w, fun c c' => ?_⟩, fun t c => ?_⟩ ((∫ x, ‖a x‖ ∂m) * ‖w‖) fun c => ?_, fun _ _ => rfl⟩
  · ext g
    simp only [BoundedContinuousFunction.add_apply, cb_apply_eq_integral, ContinuousMap.add_apply, Complex.ofReal_add, mul_add, add_mul]
    exact integral_add (itg (i c) hj w g) (itg (i c') hj w g)
  · ext g
    simp only [BoundedContinuousFunction.smul_apply, cb_apply_eq_integral, ContinuousMap.smul_apply, RingHom.id_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
      ← integral_const_mul]
    congr 1; ext; ring
  · refine (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))).2 fun g => ?_
    change ‖∫ x, a x * c x * w (g * j x) ∂m‖ ≤ _
    simp only [mul_assoc]
    refine bd ha _ _ fun x _ => ?_
    rw [norm_mul, Complex.norm_real, mul_comm]
    exact mul_le_mul (w.norm_coe_le_norm _) (c.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)
end SmoothConvolutionFamilies

theorem smooth_convolution_families (hn : 0 < n) :
    St_par k n := by
  intro w a b ha hb cb
  have : CompactSpace (tsupport a) := isCompact_iff_compactSpace.1 ha.2
  have ms : MeasurableSet (tsupport a) := (isClosed_tsupport a).measurableSet
  obtain ⟨L, hL⟩ := SmoothConvolutionFamilies.rm (X := tsupport a) (A := Lie k n)
    ⟨fun y => (infPart y.1).val, Units.continuous_val.comp ((adelicAnalysis_aux_three_holds k n).cont.1.comp continuous_subtype_val)⟩
  obtain ⟨Λ, hΛ⟩ := SmoothConvolutionFamilies.lam (X := tsupport a) (Measure.comap Subtype.val Measure.haar) (a := fun y => a y.1)
    ((integrableOn_iff_comap_subtypeVal ms).1 (ha.1.integrable_of_hasCompactSupport ha.2).integrableOn) measurable_subtype_coe w
  refine ⟨fun z => Λ ((⟨b, hb.continuous⟩ : C(Lie k n, ℝ)).comp (L z)), Λ.contDiff.comp
    ((contDiff_infty.2 fun m => SmoothConvolutionFamilies.contDiff_continuousMap_comp m ℝ _ hb cb).comp L.contDiff), fun z => funext fun g => ?_⟩
  rw [hΛ, rightConvolution₆, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport a) fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul], ← integral_subtype_comap ms]
  exact congrArg _ (funext fun x => congrArg (fun t => a x.1 * b t * w (g * x.1)) (hL z x))
end GeneralLinearForms.BorelJacquet
