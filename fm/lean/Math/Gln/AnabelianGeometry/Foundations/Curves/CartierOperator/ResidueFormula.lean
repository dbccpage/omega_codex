import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.FrobeniusExpansion
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.CoordinateIndependence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
variable (p : ℕ) [hp : Fact p.Prime] [CharP C.F p]

theorem laurentCoeff_pow_char (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (b : C.F) (m : ℤ) :
    C.cf V t m (b ^ p) = if (p : ℤ) ∣ m then C.cf V t (m / p) b ^ p else 0 := by
  obtain ⟨a, ha, -⟩ := (hc V t ht).1 b
  rw [Cv.laurentCoeff_eq_of_isExp hc ht (isExp_pow_char p ht ha) m, Cv.laurentCoeff_eq_of_isExp hc ht ha]

theorem laurentCoeff_uniformizer_pow_mul (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (i : ℕ) :
    ∀ (j : ℤ) (g : C.F), C.cf V t j (t ^ i * g) = C.cf V t (j + i) g := by
  induction i with
  | zero => intro j g; simp
  | succ i ih =>
    intro j g
    rw [pow_succ, mul_comm (t ^ i) t, mul_assoc, Cv.laurentCoeff_uniformizer_mul hc ht, ih]
    congr 1; push_cast; ring

def LaurentCoeffAddHom (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (j : ℤ) : C.F →+ Ω :=
  AddMonoidHom.mk' (C.cf V t j) (Cv.laurentCoeff_add hc ht · · j)

theorem laurentCoeff_finset_sum (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (j : ℤ)
    {ι : Type} (s : Finset ι) (g : ι → C.F) :
    C.cf V t j (∑ i ∈ s, g i) = ∑ i ∈ s, C.cf V t j (g i) :=
  map_sum (LaurentCoeffAddHom hc ht j) g s

variable {Δ : CoordinateDerivation₂ C}
variable (hA : ∀ f : C.F, Δ.dr f = 0 ↔ ∃ e : C.F, f = e ^ p)
variable (hB : ∀ τ : C.F, Δ.dr τ ≠ 0 → ∀ f : C.F, ∃! a : Fin p → C.F, f = ∑ i, a i ^ p * τ ^ (i : ℕ))

include hA hB in
theorem residue_cartier_pow_eq_residue (hc : C.HasLaurentCoefficients) {V : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif V t) (hdr : Δ.dr t ≠ 0)
    (h : C.F) : C.cf V t 1 (Δ.CartierOperator p h / Δ.dr t) ^ p = C.cf V t 1 (h / Δ.dr t) := by
  obtain ⟨b, hb, -⟩ := hB t hdr (h / Δ.dr t)
  have hh' : h = (∑ i, b i ^ p * t ^ (i : ℕ)) * Δ.dr t := by rw [← hb]; field_simp
  have e1 : Δ.CartierOperator p h / Δ.dr t = b (LastIndexPrime p) := by
    rw [hh', cartier_sum_pow_mul_deriv Δ p hA hB t hdr b]; field_simp
  rw [e1, hb, laurentCoeff_finset_sum hc ht]
  simp only [mul_comm (b _ ^ p), laurentCoeff_uniformizer_pow_mul hc ht, laurentCoeff_pow_char p hc ht]
  rw [Finset.sum_eq_single (LastIndexPrime p)]
  · have e2 : (1 : ℤ) + (((LastIndexPrime p : Fin p) : ℕ) : ℤ) = p := by
      have := hp.out.one_lt
      change (1 : ℤ) + ((p - 1 : ℕ) : ℤ) = p
      push_cast [Nat.cast_sub this.le]; ring
    rw [e2, if_pos dvd_rfl, Int.ediv_self (by exact_mod_cast hp.out.ne_zero)]
  · intro i _ hi
    rw [if_neg]
    rintro ⟨q, hq⟩
    have h1 := i.2
    have h2 : (i : ℕ) ≠ p - 1 := fun h => hi (Fin.ext h)
    have hi' : ((i : ℕ) : ℤ) < p - 1 := by omega
    have hi0 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
    have hq1 : (1 : ℤ) ≤ (p : ℤ) * q := by rw [← hq]; linarith
    have hq2 : (p : ℤ) * q < p := by rw [← hq]; linarith
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    rcases le_or_gt q 0 with hq0 | hq0 <;> nlinarith
  · intro h; exact absurd (Finset.mem_univ _) h

end PadicSections.G.Mv
