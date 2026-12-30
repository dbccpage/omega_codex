import Mathlib

namespace PadicSections.G

theorem exists_padicInt_sq_add_eq_zero_of_hensel (p : ℕ) [Fact p.Prime] (a c : ℤ)
    (h : ‖((a ^ 2 + c : ℤ) : ℤ_[p])‖ < ‖((2 * a : ℤ) : ℤ_[p])‖ ^ 2) :
    ∃ z : ℤ_[p], z ^ 2 + (c : ℤ_[p]) = 0 := by
  have hn : ‖(Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℤ).aeval (a : ℤ_[p])‖ <
      ‖(Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℤ).derivative.aeval (a : ℤ_[p])‖ ^ 2 := by
    simpa [Polynomial.derivative_X_pow, mul_comm, map_ofNat] using h
  obtain ⟨z, hz, -⟩ := hensels_lemma hn
  exact ⟨z, by simpa using hz⟩

end PadicSections.G
