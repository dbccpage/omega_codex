import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.PlaceReductionStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.Independence

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem squarefree_not_sq_ratio {K : Type u} [Field K] {f a b : K[X]} (hsq : Squarefree f)
    (hdeg : 0 < f.natDegree) (hb : b ≠ 0) (h : a ^ 2 = b ^ 2 * f) : False := by
  have hf0 : f ≠ 0 := hsq.ne_zero
  have hfu : ¬IsUnit f := fun hu => by
    rw [Polynomial.natDegree_eq_zero_of_isUnit hu] at hdeg; exact lt_irrefl 0 hdeg
  obtain ⟨p, hp, hpf⟩ := WfDvdMonoid.exists_irreducible_factor hfu hf0
  have hpp : Prime p := hp.prime
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h
    exact mul_ne_zero (pow_ne_zero 2 hb) hf0 h.symm
  have h1 : emultiplicity p f = 1 := by
    rw [← Nat.cast_one, emultiplicity_eq_coe]
    refine ⟨by rwa [pow_one], fun h2 => hp.not_isUnit (hsq p ?_)⟩
    rw [← pow_two]; exact h2
  have fa := FiniteMultiplicity.of_prime_left hpp ha0
  have fb := FiniteMultiplicity.of_prime_left hpp hb
  have e := congrArg (emultiplicity p) h
  rw [emultiplicity_mul hpp, emultiplicity_pow hpp, emultiplicity_pow hpp, h1,
    fa.emultiplicity_eq_multiplicity, fb.emultiplicity_eq_multiplicity] at e
  norm_cast at e
  omega

theorem oneAndYLinearIndependent_holds : OneAndYLinearIndependent.{u} := by
  intro K F _ _ _ f g C hS a b h
  obtain ⟨-, -, hsq, hdeg⟩ := hS
  have hd : 0 < f.natDegree := by rcases hdeg with h | h <;> omega
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, zero_mul, add_zero] at h
    exact ⟨HyperellipticPolynomialBound.tr_inj C h, rfl⟩
  · exfalso
    apply squarefree_not_sq_ratio (a := a) hsq hd hb
    apply sub_eq_zero.1
    apply HyperellipticPolynomialBound.tr_inj C
    have hy : aeval C.x a = -(aeval C.x b * C.y) := eq_neg_of_add_eq_zero_left h
    rw [map_sub, map_mul, map_pow, map_pow, ← C.eq, hy]
    ring

end K
end PadicSections

end
