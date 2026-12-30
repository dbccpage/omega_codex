import Gln.AutomorphicForms.GeneralLinear.PoincareParseval.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.ConvolutionEigenfunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_par
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions
open GeneralLinearForms.Proofs₂.ConvolutionEigenfunction (integrable_kernel_mul_translate)

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k] {M : (Ad k)ˣ} {α : G k m → ℝ}

theorem exists_kernel_support_subset_integral_eq_one (hker : KernelsHeckeCharacters.St_ker) (U : Set (G k m)) (hU : U ∈ 𝓝 (1 : G k m)) :
    ∃ M α, IsModulus₂ Set.univ M ∧ KernelsHeckeCharacters.Ker M α ∧ Function.support α ⊆ U ∧ ∫ y, α y ∂(Measure.haar : Measure (G k m)) = 1 := by
  obtain ⟨M, α, hM, K, hs⟩ := hker k m U hU
  have ha : 0 < ∫ y, α y ∂(Measure.haar : Measure (G k m)) := K.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero K.cpt K.pos.2 K.pos.1.ne'
  set a := (∫ y, α y ∂(Measure.haar : Measure (G k m)))⁻¹ with ea
  have h0 : 0 < a := inv_pos.2 ha
  refine ⟨M, fun y => a * α y, hM, ⟨continuous_const.mul K.cont, K.cpt.mul_left, ⟨mul_pos h0 K.pos.1, fun y => mul_nonneg h0.le (K.pos.2 y)⟩,
    fun y => by rw [K.inv], fun z y hz => by rw [K.lev z y hz], fun y hy => K.fin y (right_ne_zero_of_mul hy), fun N => ?_⟩,
    fun y hy => hs (right_ne_zero_of_mul hy), by rw [integral_const_mul, ea, inv_mul_cancel₀ ha.ne']⟩
  obtain ⟨C, δ, hδ, h⟩ := K.dif N
  refine ⟨a * C, δ, hδ, fun u y hu => ?_⟩
  have e : ∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j : ℝ) * (a * α ((jE u ^ j)⁻¹ * y)) =
      a * ∑ j ∈ Finset.range (N + 1), (-1) ^ j * (N.choose j : ℝ) * α ((jE u ^ j)⁻¹ * y) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, abs_mul, abs_of_pos h0, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h u y hu) h0.le

theorem norm_cv_sub_le_of_norm_sub_le_on_support (K : KernelsHeckeCharacters.Ker M α) (h1 : ∫ y, α y ∂(Measure.haar : Measure (G k m)) = 1) {F : G k m → ℂ} (hF : Continuous F) (g : G k m) (z : ℂ) (ε : ℝ)
    (h : ∀ y, α y ≠ 0 → ‖F (g * y) - z‖ ≤ ε) : ‖cv α F g - z‖ ≤ ε := by
  have ia : Integrable α (Measure.haar : Measure (G k m)) := K.cont.integrable_of_hasCompactSupport K.cpt
  have e : cv α F g - z = ∫ y, (α y : ℂ) * (F (g * y) - z) ∂Measure.haar := by
    simp only [mul_sub]
    rw [integral_sub (integrable_kernel_mul_translate K hF g) (show Integrable (fun y => (α y : ℂ) * z) _ from ia.ofReal.mul_const z), integral_mul_const, integral_complex_ofReal, h1]
    simp [cv]
  rw [e]
  refine (norm_integral_le_of_norm_le (ia.mul_const ε) (.of_forall fun y => ?_)).trans (by rw [integral_mul_const, h1, one_mul])
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (K.pos.2 y)]
  by_cases hy : α y = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_left (h y hy) (K.pos.2 y)

theorem cv4 (h1 : KernelsHeckeCharacters.KernelConvolutionProperties) (K : KernelsHeckeCharacters.Ker M α) (hi : ∫ y, α y ∂(Measure.haar : Measure (G k m)) = 1) {F : G k m → ℂ} (hF : Continuous F) (g : G k m) (z : ℂ) (ε : ℝ)
    (h : ∀ a b c d, α a ≠ 0 → α b ≠ 0 → α c ≠ 0 → α d ≠ 0 → ‖F (g * a * b * c * d) - z‖ ≤ ε) : ‖cv α (cv α (cv α (cv α F))) g - z‖ ≤ ε := by
  have c1 := (h1 k m M α F K hF).1
  have c2 := (h1 k m M α _ K c1).1
  have c3 := (h1 k m M α _ K c2).1
  exact norm_cv_sub_le_of_norm_sub_le_on_support K hi c3 _ _ _ fun a ha => norm_cv_sub_le_of_norm_sub_le_on_support K hi c2 _ _ _ fun b hb => norm_cv_sub_le_of_norm_sub_le_on_support K hi c1 _ _ _ fun c hc => norm_cv_sub_le_of_norm_sub_le_on_support K hi hF _ _ _ fun d hd =>
    h a b c d ha hb hc hd

end GeneralLinearForms.Proofs₂.PoincareParseval_par
