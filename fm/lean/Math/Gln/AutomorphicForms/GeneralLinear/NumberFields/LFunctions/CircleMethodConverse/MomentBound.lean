import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps
import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.Moments

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E]

theorem momentBound_holds : HilbertSpaceMomentBound := by
  intro H _ _ _ D ε Y Y' hε hY' h w hw
  have hs : 0 < √ε := Real.sqrt_pos.2 hε
  set A : H →L[ℂ] H := ((√ε : ℝ) : ℂ)⁻¹ • D with hA
  have e : star A * A = (ε : ℂ)⁻¹ • (star D * D) := by
    rw [hA, star_smul, smul_mul_smul_comm]
    congr 1
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hε.le]
  have key : ∀ y ∈ Y, Spectral.excess (star A * A) y = 0 := by
    intro y hy
    have : Spectral.excess (star A * A) y ∈ (Submodule.span ℂ Y')ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem y' hy' =>
        obtain ⟨C, hC⟩ := h y hy y' hy'
        refine Spectral.slow_excess (star_mul_self_nonneg A) ((innerSL ℂ y').comp (ContinuousLinearMap.apply ℂ H y)) ?_
        have b : ∀ m : ℕ, ‖⟪y', ((star A * A) ^ m) y⟫_ℂ‖ ≤ C := by
          intro m
          rw [e, smul_pow, _root_.smul_apply, inner_smul_right, norm_mul, norm_pow, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hε.le, inv_pow, inv_mul_le_iff₀ (pow_pos hε m), mul_comm]
          exact hC m
        refine fun ρ hρ => ⟨C.toNNReal, fun m => le_trans ?_ (le_mul_of_one_le_right' (one_le_pow₀ (by exact_mod_cast hρ.le)))⟩
        exact (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal (b m))
      | zero => simp
      | add x y _ _ a b => rw [inner_add_left, a, b, add_zero]
      | smul c x _ a => rw [inner_smul_left, a, mul_zero]
    rwa [hY', Submodule.mem_bot] at this
  have hk : (Submodule.span ℂ Y).topologicalClosure ≤ LinearMap.ker (Spectral.excess (star A * A) : H →L[ℂ] H).toLinearMap :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun y hy => key y hy) (ContinuousLinearMap.isClosed_ker _)
  have := Spectral.norm_le_of_excess (hk hw)
  rw [hA, _root_.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs] at this
  exact this

end GeneralLinearForms.Arcs
