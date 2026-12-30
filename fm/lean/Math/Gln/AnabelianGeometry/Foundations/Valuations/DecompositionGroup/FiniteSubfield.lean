import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.ConstantSubfield

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open Polynomial

variable {K : Type} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP (HE.Cl K) p]

def FrobeniusFixedSubfield (k : ℕ) : Subfield (HE.Cl K) where
  carrier := {x | x ^ (p ^ k) = x}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_pow, hx, hy]
  one_mem' := one_pow _
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [add_pow_char_pow, hx, hy]
  zero_mem' := zero_pow (pow_ne_zero _ hp.out.ne_zero)
  neg_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [← zero_sub, sub_pow_char_pow, hx, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [inv_pow, hx]

theorem mem_frobeniusFixedSubfield {k : ℕ} {x : HE.Cl K} :
    x ∈ FrobeniusFixedSubfield (K := K) p k ↔ x ^ (p ^ k) = x := Iff.rfl

theorem coe_frobeniusFixedSubfield {k : ℕ} (hk : 1 ≤ k) :
    (FrobeniusFixedSubfield (K := K) p k : Set (HE.Cl K)) =
      ((X ^ (p ^ k) - X : (HE.Cl K)[X]).rootSet (HE.Cl K)) := by
  have h1 : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.out.one_lt
  have h0 : (X ^ (p ^ k) - X : (HE.Cl K)[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ h1
  ext x
  rw [Polynomial.mem_rootSet_of_injective (algebraMap (HE.Cl K) (HE.Cl K)).injective h0]
  simp only [SetLike.mem_coe, mem_frobeniusFixedSubfield p, map_sub, map_pow, aeval_X, sub_eq_zero]

theorem finite_frobeniusFixedSubfield {k : ℕ} (hk : 1 ≤ k) : Finite (FrobeniusFixedSubfield (K := K) p k) := by
  have := (Polynomial.rootSet_finite (X ^ (p ^ k) - X : (HE.Cl K)[X]) (HE.Cl K)).to_subtype
  rw [← coe_frobeniusFixedSubfield p hk] at this
  exact this

theorem card_frobeniusFixedSubfield {k : ℕ} (hk : 1 ≤ k) : Nat.card (FrobeniusFixedSubfield (K := K) p k) = p ^ k := by
  classical
  have h1 : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.out.one_lt
  have hsep : (X ^ (p ^ k) - X : (HE.Cl K)[X]).Separable :=
    galois_poly_separable p (p ^ k) (dvd_pow_self p (by omega))
  have hc := card_rootSet_eq_natDegree (K := HE.Cl K) hsep (IsAlgClosed.splits _)
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ h1] at hc
  rw [← hc, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (CompatibilityTheory.Equiv.setCongr (coe_frobeniusFixedSubfield p hk))

end FamCut
end G
end PadicSections
