import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DeterminantSquareRoot.NormBound
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DeterminantSquareRoot.SquareRootNearOne
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem norm_det_sub_one_le_norm_ell_pow_three {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) (hW : IsUnramifiedOneModCube l W) (g : HE.GK C) :
    ‖j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E)) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3 := by
  set c := ‖(l : EllAdicAlgClosure l)‖ ^ 3 with hc
  have h0 := norm_prime_Om_pos l
  have h1 := norm_prime_Om_lt_one l
  have hc1 : c ≤ 1 := pow_le_one₀ h0.le h1.le
  have hc0 : 0 ≤ c := by positivity
  have hb : ∀ i k, ‖j ((W g : Matrix (Fin 2) (Fin 2) E) i k) - j ((1 : Matrix (Fin 2) (Fin 2) E) i k)‖ ≤ c :=
    fun i k => by rw [← map_sub]; exact norm_le_pow_of_mem_prime_pow_integral 3 j _ (hW.2 g i k)
  have h00 := hb 0 0
  have h01 := hb 0 1
  have h10 := hb 1 0
  have h11 := hb 1 1
  simp only [Matrix.one_apply_eq, map_one] at h00 h11
  simp only [Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), map_zero, sub_zero] at h01 h10
  set A := j ((W g : Matrix (Fin 2) (Fin 2) E) 0 0)
  set B := j ((W g : Matrix (Fin 2) (Fin 2) E) 0 1)
  set Cc := j ((W g : Matrix (Fin 2) (Fin 2) E) 1 0)
  set D := j ((W g : Matrix (Fin 2) (Fin 2) E) 1 1)
  have e : j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E)) - 1 =
      ((A - 1) + (D - 1)) + ((A - 1) * (D - 1) - B * Cc) := by
    rw [Matrix.det_fin_two, map_sub, map_mul, map_mul]; ring
  rw [e]
  have hp : ∀ x y : EllAdicAlgClosure l, ‖x‖ ≤ c → ‖y‖ ≤ c → ‖x * y‖ ≤ c := fun x y hx hy => by
    rw [norm_mul]
    calc ‖x‖ * ‖y‖ ≤ c * c := mul_le_mul hx hy (norm_nonneg _) hc0
      _ ≤ c * 1 := by gcongr
      _ = c := mul_one c
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h00 h11)) ?_)
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hp _ _ h00 h11) ?_)
  rw [norm_neg]; exact hp _ _ h01 h10

theorem continuous_algHom_det_rep {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) (hW : IsUnramifiedOneModCube l W) :
    Continuous fun g => j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E)) := by
  have hj : Continuous j := IsModuleTopology.continuous_of_linearMap (R := ℚ_[l]) j.toLinearMap
  have he : ∀ i k, Continuous fun g => j ((W g : Matrix (Fin 2) (Fin 2) E) i k) :=
    fun i k => hj.comp (hW.1.1 i k)
  simp only [Matrix.det_fin_two, map_sub, map_mul]
  exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
end FunctionFieldLFunctionRoots
end G
end PadicSections
