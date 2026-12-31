import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem norm_prime_Om_eq_inv (l : ℕ) [Fact l.Prime] : ‖(l : EllAdicAlgClosure l)‖ = (l : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends l (l : ℚ_[l])
  rw [Padic.norm_p] at h
  rw [← h]
  simp

theorem norm_prime_Om_lt_one (l : ℕ) [Fact l.Prime] : ‖(l : EllAdicAlgClosure l)‖ < 1 := by
  rw [norm_prime_Om_eq_inv]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)

theorem norm_prime_Om_pos (l : ℕ) [Fact l.Prime] : 0 < ‖(l : EllAdicAlgClosure l)‖ := by
  rw [norm_prime_Om_eq_inv]
  have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  positivity

theorem norm_prime_le_norm_two (l : ℕ) [Fact l.Prime] : ‖(l : EllAdicAlgClosure l)‖ ≤ ‖(2 : EllAdicAlgClosure l)‖ := by
  have h2 := PadicAlgCl.norm_extends l ((2 : ℕ) : ℚ_[l])
  have e : ((((2 : ℕ) : ℚ_[l])) : PadicAlgCl l) = (2 : EllAdicAlgClosure l) := by simp [PadicAlgCl.coe_eq, map_ofNat]
  rw [e] at h2
  rw [h2]
  by_cases hl : l = 2
  · subst hl
    rw [norm_prime_Om_eq_inv, Padic.norm_p]
  · have hc : l.Coprime 2 := (Nat.coprime_primes (Fact.out) Nat.prime_two).2 hl
    rw [(Padic.norm_natCast_eq_one_iff).2 hc]
    exact (norm_prime_Om_lt_one l).le
end FunctionFieldLFunctionRoots
end G
end PadicSections
