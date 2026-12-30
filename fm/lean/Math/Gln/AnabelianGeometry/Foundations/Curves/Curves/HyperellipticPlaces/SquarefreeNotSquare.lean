import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace K

theorem sq_mul_ne_sq_of_squarefree₂ {k : Type*} [Field k] [IsAlgClosed k] {f p q : k[X]}
    (hf : Squarefree f) (hd : f.degree ≠ 0) (hq : q ≠ 0) (h : q ^ 2 * f = p ^ 2) : False := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f hd
  have hf0 : f ≠ 0 := hf.ne_zero
  have h1 : rootMultiplicity r f = 1 := by
    have hpos : 0 < rootMultiplicity r f := (rootMultiplicity_pos hf0).2 hr
    have hle : rootMultiplicity r f ≤ 1 := by
      by_contra hc
      have h2 : (X - C r) ^ 2 ∣ f := (le_rootMultiplicity_iff hf0).1 (by omega)
      exact (not_isUnit_X_sub_C r) (hf (X - C r) (by simpa [pow_two] using h2))
    omega
  have hL : q ^ 2 * f ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) hf0
  have hp : p ≠ 0 := by
    rintro rfl
    exact hL (by rw [h]; simp)
  have e1 := rootMultiplicity_mul (x := r) hL
  have e2 : rootMultiplicity r (q ^ 2) = 2 * rootMultiplicity r q := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero hq hq)]; ring
  have e3 : rootMultiplicity r (p ^ 2) = 2 * rootMultiplicity r p := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero hp hp)]; ring
  rw [h, e3, e2, h1] at e1
  omega

end K
end PadicSections

end
