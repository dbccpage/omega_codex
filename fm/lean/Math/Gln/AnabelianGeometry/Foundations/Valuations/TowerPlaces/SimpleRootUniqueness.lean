import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem root_eq_of_congr_of_derivative_unit {E : Type} [Field E] (R : ValuationSubring E) (p : E[X])
    (hp : ∀ i, p.coeff i ∈ R) {r₁ r₂ : E} (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R)
    (e₁ : p.eval r₁ = 0) (e₂ : p.eval r₂ = 0) (hd : R.valuation (r₂ - r₁) < 1)
    (hu : R.valuation (p.derivative.eval r₁) = 1) : r₁ = r₂ := by
  have hl : p ∈ Polynomial.lifts (R.subtype : R →+* E) :=
    (Polynomial.lifts_iff_coeff_lifts p).2 fun i => ⟨⟨p.coeff i, hp i⟩, rfl⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1 hl
  set a : R := ⟨r₁, h₁⟩
  set d : R := ⟨r₂ - r₁, R.sub_mem h₂ h₁⟩
  obtain ⟨c, hc⟩ := Polynomial.binomExpansion q a d
  have hev : ∀ z : R, ((q.eval z : R) : E) = p.eval (z : E) := fun z => by
    rw [← hq, Polynomial.eval_map]; exact (Polynomial.eval₂_at_apply (p := q) R.subtype z).symm
  have hevd : ∀ z : R, ((q.derivative.eval z : R) : E) = p.derivative.eval (z : E) := fun z => by
    rw [← hq, Polynomial.derivative_map, Polynomial.eval_map]; exact (Polynomial.eval₂_at_apply (p := Polynomial.derivative q) R.subtype z).symm
  have had : a + d = ⟨r₂, h₂⟩ := Subtype.ext (by simp [a, d])
  have h0 : q.eval (a + d) = 0 := Subtype.ext (by rw [hev, had]; simpa using e₂)
  have h0a : q.eval a = 0 := Subtype.ext (by rw [hev]; simpa using e₁)
  rw [h0, h0a, zero_add] at hc
  have hfac : d * (q.derivative.eval a + c * d) = 0 := by linear_combination -hc
  rcases mul_eq_zero.1 hfac with h | h
  · have : ((d : R) : E) = 0 := by rw [h]; rfl
    simp only [d] at this
    exact (sub_eq_zero.1 this).symm
  · exfalso
    have hmem : q.derivative.eval a = -(c * d) := eq_neg_of_add_eq_zero_left h
    have hv : R.valuation (((q.derivative.eval a : R) : E)) < 1 := by
      rw [hmem]
      push_cast
      rw [Valuation.map_neg, Valuation.map_mul]
      calc R.valuation (c : E) * R.valuation (d : E) ≤ 1 * R.valuation (d : E) := by
            gcongr; exact (R.valuation_le_one c)
        _ = R.valuation (r₂ - r₁) := by simp [d]
        _ < 1 := hd
    rw [hevd] at hv
    simp only [a] at hv
    rw [hu] at hv
    exact lt_irrefl _ hv

end G
end PadicSections
