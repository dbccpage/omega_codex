import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {l : ℕ} [Fact l.Prime]

theorem eq_one_of_pow_prime_pow_eq_one_of_norm_sub_one_lt (e : ℕ) : ∀ a : PadicAlgCl l, ‖a - 1‖ < ‖(l : PadicAlgCl l)‖ →
    a ^ (l ^ e) = 1 → a = 1 := by
  induction e with
  | zero => intro a _ h; simpa using h
  | succ e ih =>
    intro a h1 h
    have ha : ‖a‖ = 1 := FunctionFieldLFunctionRoots.padicAlgCl_norm_eq_one_of_norm_sub_one_lt₂ l (h1.trans (FunctionFieldLFunctionRoots.ellAdicAlgClosure_norm_prime_lt_one l))
    rw [pow_succ', pow_mul] at h
    have hal := ih (a ^ l) (lt_of_le_of_lt (norm_pow_sub_one_le_of_norm_eq_one₃ a ha l) h1) h
    exact eq_one_of_pow_prime_of_norm_lt a hal h1

theorem rootOfUnity_eq_one_of_norm_lt (a : PadicAlgCl l) (N : ℕ) (hN : 0 < N) (ha : a ^ N = 1)
    (h1 : ‖a - 1‖ < ‖(l : PadicAlgCl l)‖) : a = 1 := by
  obtain ⟨e, n, hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' l (Fact.out : l.Prime).one_lt.ne'
  have han : ‖a‖ = 1 := FunctionFieldLFunctionRoots.padicAlgCl_norm_eq_one_of_norm_sub_one_lt₂ l (h1.trans (FunctionFieldLFunctionRoots.ellAdicAlgClosure_norm_prime_lt_one l))
  have hb : (a ^ (l ^ e)) ^ n = 1 := by rw [← pow_mul]; exact ha
  have hb1 : ‖a ^ (l ^ e) - 1‖ < 1 :=
    lt_of_le_of_lt (norm_pow_sub_one_le_of_norm_eq_one₃ a han _) (h1.trans (FunctionFieldLFunctionRoots.ellAdicAlgClosure_norm_prime_lt_one l))
  exact eq_one_of_pow_prime_pow_eq_one_of_norm_sub_one_lt e a h1 (eq_one_of_pow_eq_one_of_norm_sub_one_lt₆ _ n hn hb hb1)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
