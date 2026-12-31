import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Classes.SmoothingKernel
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.OperatorRules

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaClassNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.KernelConvolutionRules GeneralLinearForms.Proofs₂.MirabolicTowerConvergence

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {M : (Ad k)ˣ} {α : G k m → ℝ} {F : G k m → ℂ}

theorem p_lev (hK : IsSmoothingKernel₂ M α) : Lev Set.univ M (cv α F) := by
  intro z g hz
  unfold cv
  have e : (fun y => (α y : ℂ) * F (g * z * y)) = fun y => (fun w => (α w : ℂ) * F (g * w)) (z * y) :=
    funext fun y => by simp only [hK.lev z y hz, mul_assoc]
  rw [e]; exact integral_mul_left_eq_self (μ := (Measure.haar : Measure (G k m))) (fun w => (α w : ℂ) * F (g * w)) z

theorem cuspidal_convolution₂ (hb : St_base) (hK : IsSmoothingKernel₂ M α) (hF : Continuous F) (hC : IsCuspidalFunction₂ F) : IsCuspidalFunction₂ (cv α F) := by
  refine ⟨fun γ g hγ => ?_, fun i hi hi' g => ?_⟩
  · unfold cv; congr 1; funext y; rw [mul_assoc, hC.1 γ _ hγ]
  · have e : (fun x : Blk m i → Ad k => cv α F (uni x * g)) =
        fun x => ∫ y, (fun (x : Blk m i → Ad k) (y : G k m) => (α y : ℂ) * F (uni x * g * y)) x y ∂Measure.haar := rfl
    rw [e, fubini_average_integral_swap₂ hb _ ((continuous_ofReal.comp (hK.cont.comp continuous_snd)).mul
      (hF.comp (((cont_uni.comp continuous_fst).mul continuous_const).mul continuous_snd))) (tsupport α) hK.cpt
      (fun x y hy => by simp [image_eq_zero_of_notMem_tsupport hy])]
    have h0 : ∀ y, avg (fun x : Blk m i → Ad k => (α y : ℂ) * F (uni x * g * y)) = 0 := fun y => by
      rw [avg_const_mul]; simp_rw [mul_assoc]; rw [hC.2 i hi hi' (g * y), mul_zero]
    simp [h0]

theorem convolution_integralGL_invariant (hb : St_base) (hK : IsSmoothingKernel₂ M α) (u : Pl k) (hF : ∀ x ∈ KO u m, ∀ g, F (g * finitePlaceEmbedding u x) = F g) :
    ∀ x ∈ KO u m, ∀ g, cv α F (g * finitePlaceEmbedding u x) = cv α F g := by
  intro κ hκ g
  unfold cv
  have := (hb.unimodular₂ k m).1
  obtain ⟨o, ho⟩ : ∃ o : G k m, o = finitePlaceEmbedding u κ := ⟨_, rfl⟩
  rw [← ho]
  obtain ⟨f, hf⟩ : ∃ f : G k m → ℂ, f = fun y => (α y : ℂ) * F (g * o * y) := ⟨_, rfl⟩
  have e1 : ∫ y, f (o⁻¹ * y) ∂Measure.haar = ∫ y, f y ∂Measure.haar :=
    integral_mul_left_eq_self (μ := (Measure.haar : Measure (G k m))) f o⁻¹
  have e2 : ∫ y, f (o⁻¹ * (y * o)) ∂Measure.haar = ∫ y, f (o⁻¹ * y) ∂Measure.haar :=
    integral_mul_right_eq_self (μ := (Measure.haar : Measure (G k m))) (fun w => f (o⁻¹ * w)) o
  have e3 : ∀ y, (α y : ℂ) * F (g * y) = f (o⁻¹ * (y * o)) := by
    intro y
    rw [hf]
    show (α y : ℂ) * F (g * y) = (α (o⁻¹ * (y * o)) : ℂ) * F (g * o * (o⁻¹ * (y * o)))
    rw [← mul_assoc o⁻¹, ho, hK.cj u κ hκ y, mul_assoc (finitePlaceEmbedding u κ)⁻¹, mul_assoc g (finitePlaceEmbedding u κ), mul_inv_cancel_left, ← mul_assoc, hF κ hκ]
  simp_rw [e3]
  rw [e2, e1, hf]

theorem p_hecke (hb : St_base) (hh : SphericalHeckeGeneratorsCommute) (hK : IsSmoothingKernel₂ M α) (hF : Continuous F) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ)
    (i : ℕ) (hi : i ≤ m) (hFK : ∀ x ∈ KO v m, ∀ g, F (g * finitePlaceEmbedding v x) = F g) :
    cv α (hecke v (blockScalarDiagonal i ϖ) F) = hecke v (blockScalarDiagonal i ϖ) (cv α F) := by
  funext g
  have Cm := hb.cmp k m
  have hO := orbit_finite (k := k) hb.cos hi hϖ
  have h1 := (hh k m v ϖ i F hϖ hi hFK).1
  have e : ∀ y, (α y : ℂ) * hecke v (blockScalarDiagonal i ϖ) F (g * y) = ∑ h ∈ hO.toFinset, (α y : ℂ) * F (g * finitePlaceEmbedding v h.out * y) := by
    intro y
    by_cases h0 : α y = 0
    · simp [h0]
    · rw [hecke_pt Cm v _ F h1 hFK y (hK.fin y h0 v) g, finsum_mem_eq_finite_toFinset_sum _ hO, Finset.mul_sum]
  show ∫ y, (α y : ℂ) * hecke v (blockScalarDiagonal i ϖ) F (g * y) ∂Measure.haar = hecke v (blockScalarDiagonal i ϖ) (cv α F) g
  simp_rw [e]
  rw [integral_finsetSum _ fun h _ => integrable_kernel_mul_translate₂ hK.cont hK.cpt hF _]
  unfold hecke
  rw [finsum_mem_eq_finite_toFinset_sum _ hO]
  rfl

theorem p_sat (hb : St_base) (hh : SphericalHeckeGeneratorsCommute) (hK : IsSmoothingKernel₂ M α) (hF : Continuous F) (v : Pl k) (a : Multiset ℂ) (h : Sat v F a) : Sat v (cv α F) a := by
  refine ⟨h.1, convolution_integralGL_invariant hb hK v h.2.1, fun ϖ hϖ i hi g => ?_⟩
  rw [← p_hecke hb hh hK hF v ϖ hϖ i hi h.2.1]
  unfold cv
  simp_rw [h.2.2 ϖ hϖ i hi]
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

theorem p_cen (z : G k m) (c : ℂ) (h : ∀ g, F (z * g) = c * F g) (g : G k m) : cv α F (z * g) = c * cv α F g := by
  unfold cv
  rw [← integral_const_mul]
  congr 1
  funext y
  rw [mul_assoc, h]
  ring

theorem integrable_of_isSmoothingKernel (hK : IsSmoothingKernel₂ M α) : Integrable α (Measure.haar : Measure (G k m)) := hK.cont.integrable_of_hasCompactSupport hK.cpt

theorem p_bd (hK : IsSmoothingKernel₂ M α) (C : ℝ) (h : ∀ g, ‖F g‖ ≤ C) (g : G k m) : ‖cv α F g‖ ≤ (∫ y, α y ∂Measure.haar) * C := by
  unfold cv
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_of_isSmoothingKernel hK).mul_const C) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK.nn y)]
  exact mul_le_mul_of_nonneg_left (h _) (hK.nn y)

theorem p_nz (hK : IsSmoothingKernel₂ M α) (hF : Continuous F) (g : G k m) (hg : F g ≠ 0) (h : ∀ y, α y ≠ 0 → ‖F (g * y) - F g‖ ≤ ‖F g‖ / 2) : cv α F g ≠ 0 := by
  intro h0
  have hI : 0 < ∫ y, α y ∂(Measure.haar : Measure (G k m)) :=
    hK.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero hK.cpt hK.nn hK.pos.ne'
  have i2 : Integrable (fun y => (α y : ℂ) * F g) (Measure.haar : Measure (G k m)) := (integrable_of_isSmoothingKernel hK).ofReal.mul_const _
  have e : ∫ y, (α y : ℂ) * (F (g * y) - F g) ∂(Measure.haar : Measure (G k m)) = - (((∫ y, α y ∂(Measure.haar : Measure (G k m)) : ℝ) : ℂ) * F g) := by
    simp_rw [mul_sub]
    rw [integral_sub (integrable_kernel_mul_translate₂ hK.cont hK.cpt hF g) i2, integral_mul_const, integral_complex_ofReal]
    have : ∫ y, (α y : ℂ) * F (g * y) ∂(Measure.haar : Measure (G k m)) = 0 := h0
    rw [this, zero_sub]
  have b : ‖∫ y, (α y : ℂ) * (F (g * y) - F g) ∂(Measure.haar : Measure (G k m))‖ ≤ ∫ y, α y * (‖F g‖ / 2) ∂(Measure.haar : Measure (G k m)) := by
    refine norm_integral_le_of_norm_le ((integrable_of_isSmoothingKernel hK).mul_const _) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK.nn y)]
    by_cases hy : α y = 0
    · simp [hy]
    · exact mul_le_mul_of_nonneg_left (h y hy) (hK.nn y)
  rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hI.le, integral_mul_const] at b
  have : 0 < ‖F g‖ := norm_pos_iff.2 hg
  nlinarith

end GeneralLinearForms.Proofs₂.LocalZetaClassNonvanishing
