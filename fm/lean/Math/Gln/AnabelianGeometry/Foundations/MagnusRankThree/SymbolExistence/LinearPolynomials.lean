import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeDefs
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration
namespace WordLiftLinearPart

open MvPolynomial

theorem prod_X {E R : Type} [DecidableEq E] [CommRing R] (l : List E) :
    (l.map (fun a => (X a : MvPolynomial E R))).prod =
      monomial (Multiset.toFinsupp (l : Multiset E)) 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, X, monomial_mul, one_mul]

theorem lift_freeAlgebraWord {E R : Type} [DecidableEq E] [CommRing R] (c : R) (l : List E) :
    FreeAlgebra.lift ℤ (fun a => C c * (X a : MvPolynomial E R)) (freeAlgebraWord l) =
      C (c ^ l.length) * monomial (Multiset.toFinsupp (l : Multiset E)) 1 := by
  rw [freeAlgebraWord, map_list_prod, List.map_map]
  have e : (FreeAlgebra.lift ℤ (fun a => C c * (X a : MvPolynomial E R)) ∘ FreeAlgebra.ι ℤ) =
      fun a => C c * X a := funext fun a => FreeAlgebra.lift_ι_apply _ _
  rw [e, List.prod_map_mul, List.map_const', List.prod_replicate, prod_X, map_pow]

theorem coeff_lift {E R : Type} [DecidableEq E] [CommRing R] (c : R) (s : IntWordComb E)
    (μ : Multiset E) :
    coeff (Multiset.toFinsupp μ)
        (FreeAlgebra.lift ℤ (fun a => C c * (X a : MvPolynomial E R)) (wordCombToFreeAlgebra s)) =
      c ^ Multiset.card μ *
        ((Finsupp.mapDomain (fun l : List E => (l : Multiset E)) s μ : ℤ) : R) := by
  rw [wordCombToFreeAlgebra, map_finsuppSum, Finsupp.mapDomain, Finsupp.sum_apply]
  unfold Finsupp.sum
  rw [CompatibilityTheory.MvPolynomial.coeff_sum, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  rw [map_zsmul, lift_freeAlgebraWord, zsmul_eq_mul, ← map_intCast (C : R →+* MvPolynomial E R), ← mul_assoc,
    ← map_mul, CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_monomial, Finsupp.single_apply]
  by_cases h : (l : Multiset E) = μ
  · subst h
    simp
    ring
  · have h' : Multiset.toFinsupp (l : Multiset E) ≠ Multiset.toFinsupp μ := fun h2 =>
      h (Multiset.toFinsupp.injective h2)
    simp [h, h']

def Lin {E R : Type} [DecidableEq E] [CommRing R] (P : MvPolynomial E R) : Prop :=
  ∀ μ : Multiset E, Multiset.card μ ≠ 1 → coeff (Multiset.toFinsupp μ) P = 0

theorem lin_X {E R : Type} [DecidableEq E] [CommRing R] (b : E) : Lin (X b : MvPolynomial E R) := by
  intro μ hμ
  rw [CompatibilityTheory.MvPolynomial.coeff_X]
  have h : Finsupp.single b 1 ≠ Multiset.toFinsupp μ := by
    intro h
    rw [← Multiset.toFinsupp_singleton] at h
    have := Multiset.toFinsupp.injective h
    subst this
    exact hμ (Multiset.card_singleton b)
  simp [h]

theorem lin_C_mul {E R : Type} [DecidableEq E] [CommRing R] (a : R) {P : MvPolynomial E R}
    (hP : Lin P) : Lin (C a * P) := by
  intro μ hμ
  rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, hP μ hμ, mul_zero]

theorem lin_sum {E R ι : Type} [DecidableEq E] [CommRing R] (S : Finset ι)
    (P : ι → MvPolynomial E R) (hP : ∀ i ∈ S, Lin (P i)) : Lin (∑ i ∈ S, P i) := by
  intro μ hμ
  rw [CompatibilityTheory.MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun i hi => hP i hi μ hμ

theorem dvd_of_zmod {p N k : ℕ} (hp : p.Prime) (S : ℤ)
    (h : ((p : ZMod (p ^ N)) ^ k * (S : ZMod (p ^ N))) = 0) : (p : ℤ) ^ (N - k) ∣ S := by
  have h1 : ((p ^ N : ℕ) : ℤ) ∣ (p : ℤ) ^ k * S := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h
  rcases Nat.le_total N k with hk | hk
  · rw [Nat.sub_eq_zero_of_le hk, pow_zero]; exact one_dvd _
  · have e : ((p ^ N : ℕ) : ℤ) = (p : ℤ) ^ k * (p : ℤ) ^ (N - k) := by
      push_cast; rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [e] at h1
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).1 h1

end WordLiftLinearPart
end MagnusRankThree
end PadicSections
