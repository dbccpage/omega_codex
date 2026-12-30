import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.KernelIntegrals
import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.SmoothingKernels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelConvolutionRules₂
open GeneralLinearForms.Proofs₂.KernelConvolutionRules
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

open GeneralLinearForms.Proofs₂.MirabolicTowerConvergence

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {M : (Ad k)ˣ} {α : G k m → ℝ} {F : G k m → ℂ}

theorem p_lev (hK : KernelsHeckeCharacters.Ker M α) : Lev Set.univ M (cv α F) := by
  intro z g hz
  unfold cv
  have e : (fun y => (α y : ℂ) * F (g * z * y)) = fun y => (fun w => (α w : ℂ) * F (g * w)) (z * y) :=
    funext fun y => by simp only [hK.lev z y hz, mul_assoc]
  rw [e]; exact integral_mul_left_eq_self (μ := (Measure.haar : Measure (G k m))) (fun w => (α w : ℂ) * F (g * w)) z

theorem cuspidal_kernel_convolution (hb : St_base) (hK : KernelsHeckeCharacters.Ker M α) (hF : Continuous F) (hC : IsCuspidalFunction₂ F) : IsCuspidalFunction₂ (cv α F) := by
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

theorem p_hecke (hb : St_base) (hh : SphericalHeckeGeneratorsCommute) (hK : KernelsHeckeCharacters.Ker M α) (hF : Continuous F) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ)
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

theorem main : St_base → SphericalHeckeGeneratorsCommute → KernelsHeckeCharacters.KernelConvolutionProperties := by
  intro hb hh k _ _ _ m M α F hK hF
  refine ⟨continuous_convolution_kernel hK.cont hK.cpt hF, p_lev hK, cuspidal_kernel_convolution hb hK hF, ?_, trivial,
    fun v ϖ hϖ i hi hFK => p_hecke hb hh hK hF v ϖ hϖ i hi hFK⟩
  intro hZ x g
  unfold cv; congr 1; funext y; rw [mul_assoc, hZ]

end GeneralLinearForms.Proofs₂.KernelConvolutionRules₂
