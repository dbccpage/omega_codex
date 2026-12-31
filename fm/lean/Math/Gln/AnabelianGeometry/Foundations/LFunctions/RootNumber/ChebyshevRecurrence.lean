import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.ProductOfRoots
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.Defs
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceApproximation.IntegralNorm
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Convergence

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem chebyshev_recurrence_sub_two_eq {l : ℕ} [Fact l.Prime] (t : ℕ → PadicAlgCl l) (h0 : t 0 = 2)
    (hrec : ∀ n, t (n + 2) = t 1 * t (n + 1) - t n) (hδ : ‖t 1 - 2‖ ≤ 1) :
    ∀ n, ∃ gn : PadicAlgCl l, ‖gn‖ ≤ 1 ∧
      t n - 2 = (t 1 - 2) * ((n : PadicAlgCl l) ^ 2 + (t 1 - 2) * gn) := by
  have key : ∀ n, (∃ gn : PadicAlgCl l, ‖gn‖ ≤ 1 ∧
      t n - 2 = (t 1 - 2) * ((n : PadicAlgCl l) ^ 2 + (t 1 - 2) * gn)) ∧
      (∃ gn : PadicAlgCl l, ‖gn‖ ≤ 1 ∧
      t (n + 1) - 2 = (t 1 - 2) * (((n + 1 : ℕ) : PadicAlgCl l) ^ 2 + (t 1 - 2) * gn)) := by
    intro n
    induction n with
    | zero => exact ⟨⟨0, by simp, by simp [h0]⟩, ⟨0, by simp, by simp⟩⟩
    | succ n ih =>
      obtain ⟨⟨g0, hg0, e0⟩, ⟨g1, hg1, e1⟩⟩ := ih
      refine ⟨⟨g1, hg1, e1⟩, ?_⟩
      set δ := t 1 - 2
      refine ⟨2 * g1 - g0 + (((n + 1 : ℕ) : PadicAlgCl l) ^ 2 + δ * g1), ?_, ?_⟩
      · have hn1 : ‖(((n + 1 : ℕ) : PadicAlgCl l) ^ 2)‖ ≤ 1 := by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
        have h2 : ‖(2 : PadicAlgCl l) * g1‖ ≤ 1 := by
          rw [norm_mul]
          exact mul_le_one₀ (by exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl l) 2)
            (norm_nonneg _) hg1
        have hdg : ‖δ * g1‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hδ (norm_nonneg _) hg1
        have hsub : ‖2 * g1 - g0‖ ≤ 1 := by
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 (by rw [norm_neg]; exact hg0))
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsub
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hn1 hdg)))
      · have hr := hrec n
        have ht1 : t 1 = δ + 2 := by simp [δ]
        rw [show n + 1 + 1 = n + 2 by ring, hr, ht1]
        push_cast at e1 ⊢
        linear_combination (δ + 2) * e1 - e0
  exact fun n => (key n).1

theorem cheb_norm {l : ℕ} [Fact l.Prime] (t : ℕ → PadicAlgCl l) (h0 : t 0 = 2)
    (hrec : ∀ n, t (n + 2) = t 1 * t (n + 1) - t n) (hδ : ‖t 1 - 2‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2) :
    ‖t l - 2‖ ≤ ‖t 1 - 2‖ * ‖(l : PadicAlgCl l)‖ ^ 2 := by
  have hl1 := PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l
  have hL2 : ‖(l : PadicAlgCl l)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hl1.le
  obtain ⟨gn, hg, he⟩ := chebyshev_recurrence_sub_two_eq t h0 hrec (hδ.trans hL2) l
  rw [he, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_pow]) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans hδ

end FunctionFieldLFunctionRoots
end G
end PadicSections
