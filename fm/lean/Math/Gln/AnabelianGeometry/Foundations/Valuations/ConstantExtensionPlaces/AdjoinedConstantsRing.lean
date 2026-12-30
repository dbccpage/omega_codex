import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FrobeniusCongruence
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

noncomputable section

namespace PadicSections
namespace G

open B

def FrobeniusPowRoots (ka K : Type) [Finite ka] [Field K] (n : ℕ) : Set (AlgebraicClosure K) :=
  {y | y ^ (Nat.card ka ^ n) = y}

def ValuationRingAdjoinRoots (ka K : Type) [Finite ka] [Field K] (V : ValuationSubring K) (n : ℕ) :
    Subring (AlgebraicClosure K) :=
  Subring.closure ((algebraMap K (AlgebraicClosure K)) '' (V : Set K) ∪ FrobeniusPowRoots ka K n)

theorem pow_pow_mul_eq_self_of_pow_pow_eq₂ {R : Type} [Monoid R] (y : R) (Q n : ℕ) (h : y ^ (Q ^ n) = y) :
    ∀ k, y ^ (Q ^ (n * k)) = y
  | 0 => by simp
  | k + 1 => by rw [Nat.mul_succ, pow_add, pow_mul, pow_pow_mul_eq_self_of_pow_pow_eq₂ y Q n h k, h]

theorem valuationRingAdjoinRoots_le_mul (ka K : Type) [Finite ka] [Field K] (V : ValuationSubring K) (n k : ℕ) :
    ValuationRingAdjoinRoots ka K V n ≤ ValuationRingAdjoinRoots ka K V (n * k) := by
  refine Subring.closure_mono (Set.union_subset_union_right _ ?_)
  intro y hy
  exact pow_pow_mul_eq_self_of_pow_pow_eq₂ y _ n hy k

theorem add_pow_natCard_pow (ka : Type) [Field ka] [Finite ka] {R : Type} [CommRing R] [Algebra ka R]
    (N : ℕ) (x y : R) :
    (x + y) ^ (Nat.card ka ^ N) = x ^ (Nat.card ka ^ N) + y ^ (Nat.card ka ^ N) := by
  letI := Fintype.ofFinite ka
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, Nat.card_eq_fintype_card]
    exact map_add (FiniteField.frobeniusAlgHom ka R) _ _

theorem neg_pow_natCard_pow (ka : Type) [Field ka] [Finite ka] {R : Type} [CommRing R] [Algebra ka R]
    (N : ℕ) (x : R) : (-x) ^ (Nat.card ka ^ N) = -(x ^ (Nat.card ka ^ N)) := by
  have h := add_pow_natCard_pow ka N (-x) x
  rw [neg_add_cancel, zero_pow (pow_ne_zero _ Nat.card_pos.ne')] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem valuation_frobenius_iterate_sub_lt_one {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (V : ValuationSubring K) {D : ℕ}
    (hD : ∀ a : K, a ∈ V → V.valuation (a ^ (Nat.card ka ^ D) - a) < 1) :
    ∀ k, ∀ a : K, a ∈ V → V.valuation (a ^ (Nat.card ka ^ (D * k)) - a) < 1 := by
  intro k
  induction k with
  | zero => intro a _; simp
  | succ k ih =>
    intro a ha
    have hb : a ^ (Nat.card ka ^ (D * k)) ∈ V := V.pow_mem ha _
    have e : a ^ (Nat.card ka ^ (D * (k + 1))) - a =
        ((a ^ (Nat.card ka ^ (D * k))) ^ (Nat.card ka ^ D) - a ^ (Nat.card ka ^ (D * k))) +
          (a ^ (Nat.card ka ^ (D * k)) - a) := by
      rw [Nat.mul_succ, pow_add, pow_mul]; ring
    rw [e]
    exact Valuation.map_add_lt _ (hD _ hb) (ih a ha)

theorem adjoinRoots_frobenius_sub_eq_unif_mul {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (V : HPlace ka K) {t : K} (ht : IsUnif V t) {D : ℕ}
    (hD : ∀ a : K, a ∈ V.1 → V.1.valuation (a ^ (Nat.card ka ^ D) - a) < 1) (n : ℕ) :
    ∀ y ∈ ValuationRingAdjoinRoots ka K V.1 n, ∃ w ∈ ValuationRingAdjoinRoots ka K V.1 n,
      y ^ (Nat.card ka ^ (n * D)) - y = algebraMap K (AlgebraicClosure K) t * w := by
  intro y hy
  have hE : Nat.card ka ^ (n * D) ≠ 0 := pow_ne_zero _ Nat.card_pos.ne'
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · obtain ⟨b, hb, he⟩ := exists_eq_unif_mul_of_valuation_lt_one V ht _ (valuation_frobenius_iterate_sub_lt_one V.1 hD n a ha)
      refine ⟨algebraMap K _ b, Subring.subset_closure (Or.inl ⟨b, hb, rfl⟩), ?_⟩
      rw [← map_pow, ← map_sub, mul_comm n D, he, map_mul]
    · refine ⟨0, Subring.zero_mem _, ?_⟩
      have : x ^ (Nat.card ka ^ (n * D)) = x := pow_pow_mul_eq_self_of_pow_pow_eq₂ x _ n hx D
      rw [this, sub_self, mul_zero]
  | zero => exact ⟨0, Subring.zero_mem _, by rw [zero_pow hE, sub_self, mul_zero]⟩
  | one => exact ⟨0, Subring.zero_mem _, by rw [one_pow, sub_self, mul_zero]⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨w1, hw1, e1⟩ := ihx
    obtain ⟨w2, hw2, e2⟩ := ihy
    refine ⟨w1 + w2, Subring.add_mem _ hw1 hw2, ?_⟩
    rw [add_pow_natCard_pow ka]
    linear_combination e1 + e2
  | neg x hx ihx =>
    obtain ⟨w1, hw1, e1⟩ := ihx
    refine ⟨-w1, Subring.neg_mem _ hw1, ?_⟩
    rw [neg_pow_natCard_pow ka]
    linear_combination -e1
  | mul x y hx hy ihx ihy =>
    obtain ⟨w1, hw1, e1⟩ := ihx
    obtain ⟨w2, hw2, e2⟩ := ihy
    refine ⟨x ^ (Nat.card ka ^ (n * D)) * w2 + w1 * y, Subring.add_mem _
      (Subring.mul_mem _ (Subring.pow_mem _ hx _) hw2) (Subring.mul_mem _ hw1 hy), ?_⟩
    rw [mul_pow]
    linear_combination x ^ (Nat.card ka ^ (n * D)) * e2 + y * e1

theorem unif_mem_valuationRingAdjoinRoots {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (V : HPlace ka K) {t : K} (ht : IsUnif V t) (n : ℕ) :
    algebraMap K (AlgebraicClosure K) t ∈ ValuationRingAdjoinRoots ka K V.1 n :=
  Subring.subset_closure (Or.inl ⟨t, unif_mem_valuationSubring V ht, rfl⟩)

theorem exists_unif_pow_mul_mem_adjoinRoots {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : IsFunField ka K) (V : HPlace ka K) {t : K} (ht : IsUnif V t)
    (y : AlgebraicClosure K) (hy : y ∈ ConstantFieldCompositum₃ ka K) :
    ∃ n, 1 ≤ n ∧ ∃ M : ℕ, algebraMap K (AlgebraicClosure K) t ^ M * y ∈ ValuationRingAdjoinRoots ka K V.1 n := by
  have hy' : y ∈ (ConstantFieldCompositum₃ ka K).toSubalgebra := hy
  clear hy
  rw [ConstantFieldCompositum₃, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)] at hy'
  induction hy' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨n, hn, hx⟩ := hx
    exact ⟨n, hn, 0, by rw [pow_zero, one_mul]; exact Subring.subset_closure (Or.inr hx)⟩
  | algebraMap c =>
    obtain ⟨M, hM⟩ := exists_unif_pow_mul_mem hK V ht c
    exact ⟨1, le_rfl, M, by
      rw [← map_pow, ← map_mul]; exact Subring.subset_closure (Or.inl ⟨_, hM, rfl⟩)⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨n1, hn1, M1, h1⟩ := ihx
    obtain ⟨n2, hn2, M2, h2⟩ := ihy
    refine ⟨n1 * n2, le_trans (by norm_num) (Nat.mul_le_mul hn1 hn2), M1 + M2, ?_⟩
    have e : algebraMap K (AlgebraicClosure K) t ^ (M1 + M2) * (x + y) =
        algebraMap K (AlgebraicClosure K) t ^ M2 * (algebraMap K (AlgebraicClosure K) t ^ M1 * x) +
        algebraMap K (AlgebraicClosure K) t ^ M1 * (algebraMap K (AlgebraicClosure K) t ^ M2 * y) := by
      ring
    rw [e]
    refine Subring.add_mem _ (Subring.mul_mem _ (Subring.pow_mem _ (unif_mem_valuationRingAdjoinRoots V ht _) _)
      (valuationRingAdjoinRoots_le_mul ka K V.1 n1 n2 h1)) (Subring.mul_mem _ (Subring.pow_mem _ (unif_mem_valuationRingAdjoinRoots V ht _) _) ?_)
    rw [mul_comm n1 n2]; exact valuationRingAdjoinRoots_le_mul ka K V.1 n2 n1 h2
  | mul x y _ _ ihx ihy =>
    obtain ⟨n1, hn1, M1, h1⟩ := ihx
    obtain ⟨n2, hn2, M2, h2⟩ := ihy
    refine ⟨n1 * n2, le_trans (by norm_num) (Nat.mul_le_mul hn1 hn2), M1 + M2, ?_⟩
    have e : algebraMap K (AlgebraicClosure K) t ^ (M1 + M2) * (x * y) =
        (algebraMap K (AlgebraicClosure K) t ^ M1 * x) *
        (algebraMap K (AlgebraicClosure K) t ^ M2 * y) := by
      ring
    rw [e]
    refine Subring.mul_mem _ (valuationRingAdjoinRoots_le_mul ka K V.1 n1 n2 h1) ?_
    rw [mul_comm n1 n2]; exact valuationRingAdjoinRoots_le_mul ka K V.1 n2 n1 h2

theorem mem_constantFieldCompositum_of_mem_adjoinRoots {ka K : Type} [Field ka] [Finite ka] [Field K] (V : ValuationSubring K)
    {n : ℕ} (hn : 1 ≤ n) : ∀ y ∈ ValuationRingAdjoinRoots ka K V n, y ∈ ConstantFieldCompositum₃ ka K := by
  intro y hy
  have : ValuationRingAdjoinRoots ka K V n ≤ (ConstantFieldCompositum₃ ka K).toSubalgebra.toSubring := by
    refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨a, -, rfl⟩; exact (ConstantFieldCompositum₃ ka K).algebraMap_mem a
    · intro x hx; exact IntermediateField.subset_adjoin K _ ⟨n, hn, hx⟩
  exact this hy

end G
end PadicSections

end
