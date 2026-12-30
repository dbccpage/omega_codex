import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.TraceNearTwo

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem norm_normalisedTrace_pow_prime_pow_sub_two_le {l : ℕ} [Fact l.Prime] (p : ℕ) {C E : Type} [Field C] [Field E]
    [Algebra ℚ_[l] E] [TopologicalSpace E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK C →* (EllAdicAlgClosure l)ˣ)
    (hC : GaloisRepHypotheses p j W s) (g : HE.GK C) (i : ℕ) :
    ‖y0 j W s (g ^ (l ^ i)) - 2‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ (2 * i + 2) := by
  have hl1 := PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l
  have hs := hC.2.2.2.1
  induction i with
  | zero => simpa using y0near p j W s hC g
  | succ i ih =>
    let t : ℕ → PadicAlgCl l := fun n => y0 j W s ((g ^ (l ^ i)) ^ n)
    have h0 : t 0 = 2 := by simp only [t, pow_zero]; simp [y0, Matrix.trace_one]; exact map_ofNat j 2
    have hrec : ∀ n, t (n + 2) = t 1 * t (n + 1) - t n := fun n => by
      simp only [t, pow_one]; exact y0rec j W s hs _ n
    have ht1 : t 1 = y0 j W s (g ^ (l ^ i)) := by simp [t]
    have htl : t l = y0 j W s (g ^ (l ^ (i + 1))) := by simp only [t]; rw [← pow_mul, ← pow_succ]
    have hδ : ‖t 1 - 2‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2 := by
      rw [ht1]; exact ih.trans (pow_le_pow_of_le_one (norm_nonneg _) hl1.le (by omega))
    have := cheb_norm t h0 hrec hδ
    rw [htl, ht1] at this
    refine this.trans ?_
    rw [show 2 * (i + 1) + 2 = (2 * i + 2) + 2 by ring, pow_add]
    exact mul_le_mul_of_nonneg_right ih (pow_nonneg (norm_nonneg _) _)

theorem tracePrimePowerNearTwo_holds : TracePrimePowerNearTwo := by
  intro l p _ K _ E _ _ _ _ _ j W s hC t i
  have hl1 := PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l
  exact (norm_normalisedTrace_pow_prime_pow_sub_two_le p j W s hC t i).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hl1.le (by omega))

end FunctionFieldLFunctionRoots
end G
end PadicSections
