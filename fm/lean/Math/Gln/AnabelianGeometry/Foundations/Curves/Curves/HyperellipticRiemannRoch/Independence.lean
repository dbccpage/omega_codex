import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPolynomialBound

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem val_aeval_le (V : PadicSections.B.HPlace K F) (x : F) {R : V.1.ValueGroup} (hR : 1 ≤ R)
    (hx : V.1.valuation x ≤ R) (p : K[X]) (n : ℕ) (hn : p.natDegree ≤ n) :
    V.1.valuation (aeval x p) ≤ R ^ n := by
  rw [aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Algebra.smul_def, map_mul, map_pow]
  have hc : V.1.valuation (algebraMap K F (p.coeff i)) ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  calc V.1.valuation (algebraMap K F (p.coeff i)) * V.1.valuation x ^ i ≤ 1 * R ^ i :=
        mul_le_mul' hc (pow_le_pow_left₀ zero_le hx i)
    _ ≤ R ^ n := by rw [one_mul]; exact pow_le_pow_right₀ hR (by omega)

theorem tr_inj {f : K[X]} (C : KCurve K F f) {p : K[X]} (h : aeval C.x p = 0) : p = 0 :=
  (transcendental_iff.1 C.tr) p h

theorem no_sq [IsAlgClosed K] {f : K[X]} (hsq : Squarefree f) (hdeg : 0 < f.natDegree)
    (a b : K[X]) (hb : b ≠ 0) : f * b ^ 2 ≠ a ^ 2 := by
  intro e
  have hf0 : f ≠ 0 := hsq.ne_zero
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f
    (by rw [degree_eq_natDegree hf0]; exact_mod_cast hdeg.ne')
  set q := f /ₘ (X - C r) with hqdef
  have hfq : (X - C r) * q = f := mul_divByMonic_eq_iff_isRoot.2 hr
  have hq : ¬ IsRoot q r := by
    intro hq'
    have hq2 := mul_divByMonic_eq_iff_isRoot.2 hq'
    apply not_isUnit_X_sub_C r
    apply hsq (X - C r)
    refine ⟨q /ₘ (X - C r), ?_⟩
    calc f = (X - C r) * q := hfq.symm
      _ = (X - C r) * ((X - C r) * (q /ₘ (X - C r))) := by rw [hq2]
      _ = (X - C r) * (X - C r) * (q /ₘ (X - C r)) := by ring
  have hfm : rootMultiplicity r f = 1 := by
    rw [← hfq, rootMultiplicity_mul (by rw [hfq]; exact hf0), rootMultiplicity_X_sub_C_self,
      rootMultiplicity_eq_zero hq]
  have hfb0 : f * b ^ 2 ≠ 0 := mul_ne_zero hf0 (pow_ne_zero 2 hb)
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hfb0
    rw [e]
    ring
  have h1 := rootMultiplicity_mul (x := r) hfb0
  have h2 : rootMultiplicity r (b ^ 2) = 2 * rootMultiplicity r b := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero hb hb)]
    ring
  have h3 : rootMultiplicity r (a ^ 2) = 2 * rootMultiplicity r a := by
    rw [pow_two, rootMultiplicity_mul (mul_ne_zero ha0 ha0)]
    ring
  rw [e, h3, h2, hfm] at h1
  omega

theorem indep [IsAlgClosed K] {f : K[X]} (C : KCurve K F f) (hsq : Squarefree f)
    (hdeg : 0 < f.natDegree) (a b : K[X]) (h : aeval C.x a + aeval C.x b * C.y = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, zero_mul, add_zero] at h
    exact ⟨tr_inj C h, rfl⟩
  · exfalso
    apply no_sq hsq hdeg a b hb
    apply sub_eq_zero.1
    apply tr_inj C
    have hy : aeval C.x a = -(aeval C.x b * C.y) := eq_neg_of_add_eq_zero_left h
    rw [map_sub, map_mul, map_pow, map_pow, ← C.eq, hy]
    ring

end HyperellipticPolynomialBound
end K
end PadicSections

end
