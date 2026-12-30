import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.PlacesAndDivisors
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.CyclicCoverAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.FunctionDegrees
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.MobiusTransformation

namespace PadicSections
namespace G

open B Polynomial

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ} {f : F} (C : KummerCover k F n f)

theorem aut_pow_apply_of_eq_const_mul {ta : C.E ≃ₐ[F] C.E} {x : C.E} {c : k} (h : ta x = algebraMap k C.E c * x)
    (i : ℕ) : (ta ^ i) x = algebraMap k C.E (c ^ i) * x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, AlgEquiv.mul_apply, h, map_mul, cyclicCover_aut_const, ih, ← mul_assoc, ← map_mul,
      ← pow_succ']

theorem aut_pow_apply_of_eq_add_const {ta : C.E ≃ₐ[F] C.E} {x : C.E} {b : k} (h : ta x = x + algebraMap k C.E b)
    (i : ℕ) : (ta ^ i) x = x + algebraMap k C.E (i * b) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, AlgEquiv.mul_apply, h, map_add, cyclicCover_aut_const, ih, add_assoc, ← map_add]
    push_cast; ring_nf

theorem valuation_const_add_eq_one (W : HPlace k C.E) {c : k} (hc : c ≠ 0) {u : C.E}
    (hu : W.1.valuation u < 1) : W.1.valuation (algebraMap k C.E c + u) = 1 := by
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [place_valuation_const_eq_one₁₀ W hc]; exact hu), place_valuation_const_eq_one₁₀ W hc]

theorem valuation_ne_one_of_eigenvector (W : HPlace k C.E) (hW : W.deg = 1) (ta : C.E ≃ₐ[F] C.E)
    (hlt : ∀ x, W.1.valuation x < 1 ↔ W.1.valuation (ta x) < 1) {z : C.E} {a : k}
    (ha1 : a ≠ 1) (ha0 : a ≠ 0) (hta : ta z = algebraMap k C.E a * z) :
    W.1.valuation z ≠ 1 := by
  intro h1
  have hzW : z ∈ W.1 := (W.1.valuation_le_one_iff z).1 h1.le
  obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one_of_deg_one₂ W hW hzW
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    rw [h1] at hc
    exact lt_irrefl _ hc
  have h2 : W.1.valuation (algebraMap k C.E a * z - algebraMap k C.E c) < 1 := by
    have := (hlt _).1 hc
    rwa [map_sub, hta, cyclicCover_aut_const] at this
  have h3 : W.1.valuation (algebraMap k C.E a * (z - algebraMap k C.E c)) < 1 := by
    rw [Valuation.map_mul, place_valuation_const_eq_one₁₀ W ha0, one_mul]; exact hc
  have h4 := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 h3)
  have h5 : algebraMap k C.E a * z - algebraMap k C.E c - algebraMap k C.E a * (z - algebraMap k C.E c)
      = algebraMap k C.E ((a - 1) * c) := by
    rw [map_mul, map_sub, map_one]; ring
  rw [h5, place_valuation_const_eq_one₁₀ W (mul_ne_zero (sub_ne_zero.2 ha1) hc0)] at h4
  exact lt_irrefl _ h4

end

end G
end PadicSections
