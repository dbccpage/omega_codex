import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem tr_eq_zero (C : KCurve K F f) {p : K[X]} (h : aeval C.x p = 0) : p = 0 := by
  by_contra hp; exact C.tr ⟨p, hp, h⟩

theorem norm_eq (C : KCurve K F f) (p q : K[X]) :
    (aeval C.x p + aeval C.x q * C.y) * (aeval C.x p - aeval C.x q * C.y) =
      aeval C.x (p ^ 2 - q ^ 2 * f) := by
  simp only [map_sub, map_mul, map_pow, ← C.eq]; ring

theorem rootMult_sq {p : K[X]} (hp : p ≠ 0) (a : K) :
    rootMultiplicity a (p ^ 2) = 2 * rootMultiplicity a p := by
  rw [pow_two, rootMultiplicity_mul (mul_ne_zero hp hp)]; ring

theorem not_sq_mul [IsAlgClosed K] (hf : Squarefree f) (hd : 1 ≤ f.natDegree) {p q : K[X]}
    (h : p ^ 2 = q ^ 2 * f) : q = 0 := by
  by_contra hq
  have hf0 : f ≠ 0 := hf.ne_zero
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root f (by
    rw [degree_eq_natDegree hf0]; exact_mod_cast (by omega : f.natDegree ≠ 0))
  have hq2 : q ^ 2 * f ≠ 0 := mul_ne_zero (pow_ne_zero 2 hq) hf0
  have hp : p ≠ 0 := by rintro rfl; exact hq2 (by rw [← h]; ring)
  have h1 : rootMultiplicity a f = 1 := by
    have hpos : 0 < rootMultiplicity a f := (rootMultiplicity_pos hf0).2 ha
    have hle : rootMultiplicity a f ≤ 1 := by
      by_contra hlt
      have hd2 : (X - C a) ^ 2 ∣ f := (le_rootMultiplicity_iff hf0).1 (by omega)
      have hu := hf (X - C a) (by rw [← pow_two]; exact hd2)
      have := natDegree_eq_zero_of_isUnit hu
      simp at this
    omega
  have e := congrArg (rootMultiplicity a) h
  rw [rootMult_sq hp, rootMultiplicity_mul hq2, rootMult_sq hq, h1] at e
  omega

theorem conj_ne_zero [IsAlgClosed K] (C : KCurve K F f) (hf : Squarefree f)
    (hd : 1 ≤ f.natDegree) {p q : K[X]} (hs : aeval C.x p + aeval C.x q * C.y ≠ 0) :
    aeval C.x p - aeval C.x q * C.y ≠ 0 := by
  intro h0
  have e : aeval C.x (p ^ 2 - q ^ 2 * f) = 0 := by rw [← norm_eq, h0, mul_zero]
  have e2 : p ^ 2 = q ^ 2 * f := sub_eq_zero.1 (tr_eq_zero C e)
  have hq := not_sq_mul hf hd e2
  subst hq
  have hp : p = 0 := by
    have : p ^ 2 = 0 := by rw [e2]; ring
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  subst hp
  exact hs (by simp)

theorem norm_ne_zero [IsAlgClosed K] (C : KCurve K F f) (hf : Squarefree f)
    (hd : 1 ≤ f.natDegree) {p q : K[X]} (hs : aeval C.x p + aeval C.x q * C.y ≠ 0) :
    aeval C.x (p ^ 2 - q ^ 2 * f) ≠ 0 := by
  rw [← norm_eq]; exact mul_ne_zero hs (conj_ne_zero C hf hd hs)

end HyperellipticPrincipalDivisors
end K
end PadicSections
