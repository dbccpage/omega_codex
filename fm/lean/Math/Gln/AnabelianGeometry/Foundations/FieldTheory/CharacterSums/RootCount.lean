import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.PartitionStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.FrobeniusConjugates

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace IrreducibleRootsEsymm

section Multi
variable {K : Type} [CommRing K]

lemma esymm_one' (s : Multiset K) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

lemma esymm_card' (s : Multiset K) : s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

lemma esymm_two_cons (a : K) (s : Multiset K) :
    (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.sum := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
  congr 1
  have : (Multiset.map (Multiset.prod ∘ Multiset.cons a) (Multiset.powersetCard 1 s)) =
      (Multiset.powersetCard 1 s).map fun t => a * t.prod := by
    apply Multiset.map_congr rfl; intro t _; simp
  rw [this, Multiset.sum_map_mul_left, ← esymm_one' s]
  rfl

lemma sum_sq (s : Multiset K) :
    (s.map fun r => r ^ 2).sum = s.sum ^ 2 - 2 * s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, esymm_two_cons, Multiset.sum_cons]
    ring

end Multi

lemma sum_period {R : Type} [AddCommMonoid R] (f : ℕ → R) (d : ℕ)
    (hf : ∀ k j, f (d * k + j) = f j) (k : ℕ) :
    ∑ i ∈ Finset.range (d * k), f i = k • ∑ i ∈ Finset.range d, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hf k j

lemma prod_period {R : Type} [CommMonoid R] (f : ℕ → R) (d : ℕ)
    (hf : ∀ k j, f (d * k + j) = f j) (k : ℕ) :
    ∏ i ∈ Finset.range (d * k), f i = (∏ i ∈ Finset.range d, f i) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
    congr 1
    exact Finset.prod_congr rfl fun j _ => hf k j

section Main
variable {F : Type} [Field F] [Fintype F]

lemma down_map (a : F) : PreimageInBaseField (algebraMap F (AlgebraicClosure F) a) = a := by
  have h : ∃ b : F, algebraMap F (AlgebraicClosure F) b = algebraMap F (AlgebraicClosure F) a :=
    ⟨a, rfl⟩
  unfold PreimageInBaseField
  rw [dif_pos h]
  exact (algebraMap F (AlgebraicClosure F)).injective h.choose_spec

lemma psi_nsmul {ψ : F → AlgebraicClosure ℚ} (h0 : ψ 0 = 1)
    (hadd : ∀ a b, ψ (a + b) = ψ a * ψ b) (w : F) (k : ℕ) : ψ ((k : F) * w) = ψ w ^ k := by
  induction k with
  | zero => simp [h0]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, pow_succ]

lemma chi_pow {χ : F → AlgebraicClosure ℚ} (c1 : χ 1 = 1)
    (cmul : ∀ a b, χ (a * b) = χ a * χ b) (v : F) (k : ℕ) : χ (v ^ k) = χ v ^ k := by
  induction k with
  | zero => simp [c1]
  | succ k ih => rw [pow_succ, cmul, ih, pow_succ]

lemma mem_roots_iff (P : F[X]) (hP : P ≠ 0) (x : AlgebraicClosure F) :
    x ∈ RootsInClosureFinset P ↔ aeval x P = 0 := by
  classical
  unfold RootsInClosureFinset
  rw [Multiset.mem_toFinset, mem_roots ((Polynomial.map_ne_zero_iff
    (algebraMap F (AlgebraicClosure F)).injective).mpr hP), IsRoot, eval_map, ← aeval_def]

lemma card_roots (P : MonicIrreduciblePoly F) : (RootsInClosureFinset P.1).card = P.1.natDegree := by
  classical
  unfold RootsInClosureFinset
  have hsep : (P.1.map (algebraMap F (AlgebraicClosure F))).Separable :=
    (PerfectField.separable_of_irreducible P.2.2).map
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
    natDegree_map]

end Main

end IrreducibleRootsEsymm
end G
end PadicSections
