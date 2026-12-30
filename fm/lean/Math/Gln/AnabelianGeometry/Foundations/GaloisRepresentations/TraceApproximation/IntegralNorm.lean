import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem norm_le_one_of_root_monic_padicInt {l : ℕ} [Fact l.Prime] (f : Polynomial ℤ_[l]) (hf : f.Monic) (z : EllAdicAlgClosure l)
    (hz : (f.map ((algebraMap ℚ_[l] (EllAdicAlgClosure l)).comp PadicInt.Coe.ringHom)).eval z = 0) : ‖z‖ ≤ 1 := by
  set ψ := (algebraMap ℚ_[l] (EllAdicAlgClosure l)).comp PadicInt.Coe.ringHom
  have hm : (f.map ψ).Monic := hf.map ψ
  by_contra hlt
  push Not at hlt
  set n := (f.map ψ).natDegree
  have hc : ∀ i, ‖(f.map ψ).coeff i‖ ≤ 1 := by
    intro i
    rw [Polynomial.coeff_map]
    simp only [ψ, RingHom.comp_apply, norm_algebraMap']
    exact PadicInt.norm_le_one _
  rw [hm.as_sum, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum] at hz
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hz
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have h0' : (Polynomial.map ψ f).natDegree = 0 := h0
    rw [h0'] at hz; simp at hz
  have hsum : ‖∑ i ∈ Finset.range n, (f.map ψ).coeff i * z ^ i‖ ≤ ‖z‖ ^ (n - 1) := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    rw [norm_mul, norm_pow]
    calc ‖(f.map ψ).coeff i‖ * ‖z‖ ^ i ≤ 1 * ‖z‖ ^ (n - 1) := by
          apply mul_le_mul (hc i) _ (by positivity) zero_le_one
          exact pow_le_pow_right₀ hlt.le (by have := Finset.mem_range.1 hi; omega)
      _ = ‖z‖ ^ (n - 1) := one_mul _
  have heq : z ^ n = -∑ i ∈ Finset.range n, (f.map ψ).coeff i * z ^ i := eq_neg_of_add_eq_zero_left hz
  have h1 : ‖z‖ ^ n ≤ ‖z‖ ^ (n - 1) := by rw [← norm_pow, heq, norm_neg]; exact hsum
  have h2 : ‖z‖ ^ (n - 1) < ‖z‖ ^ n := pow_lt_pow_right₀ hlt (by omega)
  linarith

theorem norm_algHom_le_pow_of_inPowMulIntegralClosure {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) {m : ℕ} {x : E} (h : InPowMulIntegralClosure l m x) : ‖j x‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ m := by
  obtain ⟨f, hf, hx⟩ := h
  have hz : (f.map ((algebraMap ℚ_[l] (EllAdicAlgClosure l)).comp PadicInt.Coe.ringHom)).eval
      (j (x / (l : E) ^ m)) = 0 := by
    have := congrArg j.toRingHom hx
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.eval_map]
    convert this using 2
    · ext c
      simp
  have h1 := norm_le_one_of_root_monic_padicInt f hf _ hz
  have hl : (l : EllAdicAlgClosure l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  rw [map_div₀, map_pow, map_natCast, norm_div, norm_pow] at h1
  have hpos : 0 < ‖(l : EllAdicAlgClosure l)‖ ^ m := by positivity
  rwa [div_le_one hpos] at h1

end FunctionFieldLFunctionRoots
end G
end PadicSections
