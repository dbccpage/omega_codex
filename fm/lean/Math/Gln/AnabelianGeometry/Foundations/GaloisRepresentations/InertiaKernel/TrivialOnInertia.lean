import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.InertiaKernel.Statement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualInvariants.RootsOfUnityNearOne

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

open FunctionFieldLFunctionRoots

theorem normalizedRepTrivialOnInertia_two {l : ℕ} [Fact l.Prime] : ‖(l : EllAdicAlgClosure l)‖ ≤ ‖(2 : EllAdicAlgClosure l)‖ := by
  have hp : l.Prime := Fact.out
  by_cases h2 : l = 2
  · have hc : ((l : ℕ) : EllAdicAlgClosure l) = ((2 : ℕ) : EllAdicAlgClosure l) := congrArg (Nat.cast : ℕ → EllAdicAlgClosure l) h2
    rw [hc]; norm_num
  · have hnd : ¬ l ∣ 2 := by
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
      exact h2 this
    have := norm_natCast_eq_one_of_not_dvd_prime (l := l) 2 hnd
    rw [show ((2 : ℕ) : EllAdicAlgClosure l) = (2 : EllAdicAlgClosure l) by norm_num] at this
    rw [this]; exact (ellAdicAlgClosure_norm_prime_lt_one l).le

theorem normalizedRepTrivialOnInertia_holds : NormalizedRepTrivialOnInertia := by
  intro l _ K _ E _ _ _ _ _ j W hW s hsc hs2 hs1 w hw g hg
  have hWg : W g = 1 := hW.1.2 w hw g hg
  have hsq : (s g : EllAdicAlgClosure l) ^ 2 = 1 := by rw [hs2, hWg]; simp
  have hs1' : (s g : EllAdicAlgClosure l) = 1 := by
    by_contra hne
    have hneg : (s g : EllAdicAlgClosure l) = -1 := by
      have hm : ((s g : EllAdicAlgClosure l) - 1) * ((s g : EllAdicAlgClosure l) + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hm with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · exact eq_neg_of_add_eq_zero_left h
    have h1 := hs1 g
    rw [hneg, show (-1 : EllAdicAlgClosure l) - 1 = -2 by ring, norm_neg] at h1
    have h2 := normalizedRepTrivialOnInertia_two (l := l)
    have hlt : ‖(l : EllAdicAlgClosure l)‖ ^ 2 < ‖(l : EllAdicAlgClosure l)‖ := by
      have := ellAdicAlgClosure_norm_prime_lt_one l
      have := ellAdicAlgClosure_norm_prime_pos l
      nlinarith
    linarith
  ext i k
  simp [normalizedRepMatrix, hWg, hs1', Matrix.one_apply]

end G
end PadicSections
