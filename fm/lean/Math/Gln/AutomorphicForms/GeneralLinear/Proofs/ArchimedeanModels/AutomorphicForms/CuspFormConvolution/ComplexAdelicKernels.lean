import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GodementBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.GodementBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.KernelsHeckeCharacters.KernelConvolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementComplexKernels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.SiegelSetDecayProof GeneralLinearForms.Proofs₂.RoundPart1 GeneralLinearForms.Proofs₂.GodementConvolutionBound GeneralLinearForms.Proofs₂.KernelConvolutionRules

open GeneralLinearForms.Proofs₂.MirabolicTowerConvergence GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem cpt {α : G k m → ℂ} {Kc : Set (G k m)} (cKc : IsCompact Kc) (sa : ∀ y, α y ≠ 0 → y ∈ Kc) : HasCompactSupport α :=
  HasCompactSupport.intro cKc fun y hy => by_contra fun e => hy (sa y e)

theorem complexConvolution_apply_mul (α : G k m → ℂ) (F : G k m → ℂ) (h z : G k m) :
    cvC α F (h * z) = ∫ y, α (z⁻¹ * y) * F (h * y) ∂Measure.haar := by
  rw [← integral_mul_left_eq_self (fun y => α (z⁻¹ * y) * F (h * y)) z]
  simp only [cvC, inv_mul_cancel_left, mul_assoc]

theorem int_term {α : G k m → ℂ} (ca : Continuous α) (sa : HasCompactSupport α) {F : G k m → ℂ} (cF : Continuous F) (h z : G k m) :
    Integrable (fun y => α (z⁻¹ * y) * F (h * y)) Measure.haar := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (ca.comp' (continuous_const_mul _)).mul (cF.comp' (continuous_const_mul _))
  · exact (sa.comp_homeomorph (Homeomorph.mulLeft z⁻¹)).mul_right

theorem sum_eq {α : G k m → ℂ} (ca : Continuous α) (sa : HasCompactSupport α) {F : G k m → ℂ} (cF : Continuous F) (h z : G k m) (P : ℕ) :
    ∑ j ∈ Finset.range (P + 1), (-1) ^ j * (P.choose j : ℂ) * cvC α F (h * z ^ j) =
      ∫ y, (∑ j ∈ Finset.range (P + 1), (-1) ^ j * (P.choose j : ℂ) * α ((z ^ j)⁻¹ * y)) * F (h * y) ∂Measure.haar := by
  simp only [complexConvolution_apply_mul, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (int_term ca sa cF h (z ^ j)).const_mul _]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem core {α : G k m → ℂ} (ca : Continuous α) {Kc : Set (G k m)} (cKc : IsCompact Kc) (sa : ∀ y, α y ≠ 0 → y ∈ Kc)
    {F : G k m → ℂ} (cF : Continuous F) {K W : Set (G k m)}
    (cK : IsCompact K) (cW : IsCompact W) (t κ z : G k m) (hκ : κ ∈ K) (P : ℕ) (hz : ∀ j ≤ P, z ^ j ∈ W) {c : ℝ}
    (hc : ∀ y, ‖∑ j ∈ Finset.range (P + 1), (-1) ^ j * (P.choose j : ℂ) * α ((z ^ j)⁻¹ * y)‖ ≤ c) :
    ‖∑ j ∈ Finset.range (P + 1), (-1) ^ j * (P.choose j : ℂ) * cvC α F (t * κ * z ^ j)‖ₑ ≤
      ENNReal.ofReal c * ∫⁻ y in K * (W * Kc), ‖F (t * y)‖ₑ ∂Measure.haar := by
  rw [sum_eq ca (cpt cKc sa) cF]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have mK : MeasurableSet (K * (W * Kc)) := (cK.mul (cW.mul cKc)).isClosed.measurableSet
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator mK,
    ← lintegral_mul_left_eq_self ((K * (W * Kc)).indicator fun a => ENNReal.ofReal c * ‖F (t * a)‖ₑ) κ]
  refine lintegral_mono fun y => ?_
  dsimp only
  by_cases hy : y ∈ W * Kc
  · rw [Set.indicator_of_mem (Set.mul_mem_mul hκ hy), enorm_mul, mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hc y)
  · have : ∀ j ∈ Finset.range (P + 1), (-1) ^ j * (P.choose j : ℂ) * α ((z ^ j)⁻¹ * y) = 0 := fun j hj => by
      rw [mul_eq_zero]; right
      by_contra e
      exact hy ⟨z ^ j, hz j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), _, sa _ e, mul_inv_cancel_left _ _⟩
    rw [Finset.sum_eq_zero this]; simp

theorem continuous_complexConvolution {α : G k m → ℂ} {F : G k m → ℂ} (hα : Continuous α) (hc : HasCompactSupport α) (hF : Continuous F) :
    Continuous (cvC α F) := by
  have e : cvC α F = fun g => ∫ y in tsupport α, α y * F (g * y) ∂Measure.haar := funext fun g =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy]; simp).symm
  rw [e]
  exact continuous_parametric_integral_of_continuous
    ((hα.comp continuous_snd).mul (hF.comp (continuous_fst.mul continuous_snd))) hc

theorem cuspidal_complexConvolution (hb : St_base) {α : G k m → ℂ} {F : G k m → ℂ} (ca : Continuous α) (hc : HasCompactSupport α) (hF : Continuous F) (hC : IsCuspidalFunction₂ F) :
    IsCuspidalFunction₂ (cvC α F) := by
  refine ⟨fun γ g hγ => ?_, fun i hi hi' g => ?_⟩
  · unfold cvC; congr 1; funext y; rw [mul_assoc, hC.1 γ _ hγ]
  · have e : (fun x : Blk m i → Ad k => cvC α F (uni x * g)) =
        fun x => ∫ y, (fun (x : Blk m i → Ad k) (y : G k m) => α y * F (uni x * g * y)) x y ∂Measure.haar := rfl
    rw [e, fubini_average_integral_swap₂ hb _ ((ca.comp continuous_snd).mul
      (hF.comp (((RoundPart1.cont_uni.comp continuous_fst).mul continuous_const).mul continuous_snd))) (tsupport α) hc
      (fun x y hy => by simp [image_eq_zero_of_notMem_tsupport hy])]
    have h0 : ∀ y, avg (fun x : Blk m i → Ad k => α y * F (uni x * g * y)) = 0 := fun y => by
      rw [avg_const_mul]; simp_rw [mul_assoc]; rw [hC.2 i hi hi' (g * y), mul_zero]
    simp [h0]

theorem p_lev (Cm : AdelicGLComponentProperties k m) {M : (Ad k)ˣ} {α : G k m → ℂ} {F : G k m → ℂ}
    (fin : ∀ y, α y ≠ 0 → Near Set.univ 0 M ((jE (glInfiniteComponent y))⁻¹ * y)) (lF : Lev Set.univ M F) : Lev Set.univ M (cvC α F) := by
  intro z g hz
  unfold cvC
  congr 1; funext y
  by_cases h0 : α y = 0
  · simp [h0]
  congr 1
  have hf := fin y h0
  generalize hf' : (jE (glInfiniteComponent y))⁻¹ * y = f at hf
  have ey : y = jE (glInfiniteComponent y) * f := by rw [← hf', mul_inv_cancel_left]
  have z1 : glInfiniteComponent z = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hz.1))
  have comm : z * jE (glInfiniteComponent y) = jE (glInfiniteComponent y) * z := by
    refine Cm.ext _ _ ?_ fun w => ?_
    · rw [map_mul, map_mul, z1, mul_one, one_mul]
    · rw [map_mul, map_mul, (Cm.jE _).2 w, mul_one, one_mul]
  have e : g * z * y = g * y * (f⁻¹ * (z * f)) := by
    conv_lhs => rw [ey]
    conv_rhs => rw [ey]
    rw [mul_assoc g z, ← mul_assoc z, comm]; group
  rw [e]
  exact lF _ _ (near_mul Cm (near_inv Cm hf) (near_mul Cm hz hf))

end GeneralLinearForms.Proofs₂.GodementComplexKernels
