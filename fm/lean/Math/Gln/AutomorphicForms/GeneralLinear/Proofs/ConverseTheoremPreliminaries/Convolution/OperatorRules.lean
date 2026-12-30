import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.KernelIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelConvolutionRules
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

open GeneralLinearForms.Proofs₂.MirabolicTowerConvergence

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {M : (Ad k)ˣ} {α : G k m → ℝ} {F : G k m → ℂ}

theorem p_lev (hK : Ker M α) : Lev Set.univ M (cv α F) := by
  intro z g hz
  unfold cv
  have e : (fun y => (α y : ℂ) * F (g * z * y)) = fun y => (fun w => (α w : ℂ) * F (g * w)) (z * y) :=
    funext fun y => by simp only [hK.lev z y hz, mul_assoc]
  rw [e]; exact integral_mul_left_eq_self (μ := (Measure.haar : Measure (G k m))) (fun w => (α w : ℂ) * F (g * w)) z

theorem cuspidal_convolution (hb : St_base) (hK : Ker M α) (hF : Continuous F) (hC : IsCuspidalFunction₂ F) : IsCuspidalFunction₂ (cv α F) := by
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

theorem convolution_translate_orthogonal (hb : St_base) (hK : Ker M α) (o : GL (Fin m) (EE k)) (g : G k m) (ho : transposeInverse₃ o = o) :
    cv α (fun x => F (x * jE o)) g = cv α F (g * jE o) := by
  unfold cv
  have := (hb.unimodular₂ k m).1
  obtain ⟨f, hf⟩ : ∃ f : G k m → ℂ, f = fun y => (α y : ℂ) * F (g * jE o * y) := ⟨_, rfl⟩
  have e1 : ∫ y, f ((jE o)⁻¹ * y) ∂Measure.haar = ∫ y, f y ∂Measure.haar :=
    integral_mul_left_eq_self (μ := (Measure.haar : Measure (G k m))) f (jE o)⁻¹
  have e2 : ∫ y, f ((jE o)⁻¹ * (y * jE o)) ∂Measure.haar = ∫ y, f ((jE o)⁻¹ * y) ∂Measure.haar :=
    integral_mul_right_eq_self (μ := (Measure.haar : Measure (G k m))) (fun w => f ((jE o)⁻¹ * w)) (jE o)
  have e3 : ∀ y, (α y : ℂ) * F (g * y * jE o) = f ((jE o)⁻¹ * (y * jE o)) := by
    intro y
    rw [hf]
    show (α y : ℂ) * F (g * y * jE o) = (α ((jE o)⁻¹ * (y * jE o)) : ℂ) * F (g * jE o * ((jE o)⁻¹ * (y * jE o)))
    rw [← mul_assoc (jE o)⁻¹, hK.cj o y ho, mul_assoc (jE o)⁻¹, mul_assoc g (jE o), mul_inv_cancel_left, ← mul_assoc]
  simp_rw [e3]
  rw [e2, e1, hf]

theorem p_hecke (hb : St_base) (hh : SphericalHeckeGeneratorsCommute) (hK : Ker M α) (hF : Continuous F) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ)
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
    · have hy := ((hK.fin y h0).2.2 v).1
      rw [map_mul, map_inv, (Cm.jE _).2 v, inv_one, one_mul] at hy
      rw [hecke_pt Cm v _ F h1 hFK y hy g, finsum_mem_eq_finite_toFinset_sum _ hO, Finset.mul_sum]
  show ∫ y, (α y : ℂ) * hecke v (blockScalarDiagonal i ϖ) F (g * y) ∂Measure.haar = hecke v (blockScalarDiagonal i ϖ) (cv α F) g
  simp_rw [e]
  rw [integral_finsetSum _ fun h _ => integrable_kernel_mul_translate₂ hK.cont hK.cpt hF _]
  unfold hecke
  rw [finsum_mem_eq_finite_toFinset_sum _ hO]
  rfl

theorem main : St_base → SphericalHeckeGeneratorsCommute → ConvolutionLevelProperties := by
  intro hb hh k _ _ _ m M α F hK hF
  refine ⟨continuous_convolution_kernel hK.cont hK.cpt hF, p_lev hK, cuspidal_convolution hb hK hF, ?_, fun o g ho => convolution_translate_orthogonal hb hK o g ho,
    fun v ϖ hϖ i hi hFK => p_hecke hb hh hK hF v ϖ hϖ i hi hFK⟩
  intro hZ x g
  unfold cv; congr 1; funext y; rw [mul_assoc, hZ]

end GeneralLinearForms.Proofs₂.KernelConvolutionRules
