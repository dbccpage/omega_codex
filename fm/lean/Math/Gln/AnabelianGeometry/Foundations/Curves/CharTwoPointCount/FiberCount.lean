import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.FixedPointSystem
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoPointCount.TraceCondition
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoPointCount.NormCondition
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoPointCount.RootSums
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.WeightSum

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace KloostermanFixedPerElement

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

open Classical in
def U (a₀ : F) (m : ℕ) (h : ShiftScaleGroup 2 F) : Finset (AlgebraicClosure F) :=
  (FrobeniusPowFixedRoots F m).filter (fun u => u ≠ 0 ∧
    FrobeniusOrbitNorm F m u ^ 3 = algebraMap F _ ((h.2⁻¹ : Fˣ) : F) ^ 3 ∧
    algebraMap F _ (AdditiveCharTraceCharTwo.tr (PreimageInBaseField (FrobeniusOrbitTrace F m (u + algebraMap F _ (a₀ ^ 21) * u⁻¹)))) +
      ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) = 0)

omit [CharP F 2] in
lemma w_fix (m : ℕ) (u : AlgebraicClosure F) (hu : u ^ (Fintype.card F ^ m) = u) (t : F) :
    (u + algebraMap F _ t * u⁻¹) ^ (Fintype.card F ^ m) = u + algebraMap F _ t * u⁻¹ := by
  rw [KloostermanRootSum.frob_add, KloostermanRootSum.frob_mul, KloostermanRootSum.frob_alg, inv_pow, hu]

omit [Fintype F] [CharP F 2] in
open Classical in
lemma zmem (u z : AlgebraicClosure F) : z ∈ (X ^ 21 - C u).roots.toFinset ↔ z ^ 21 = u := by
  rw [mem_roots_toFinset_iff_eval_eq_zero (X_pow_sub_C_ne_zero (by norm_num) u)]
  simp [sub_eq_zero]

open Classical in
lemma ymem (w y : AlgebraicClosure F) :
    y ∈ (X ^ 2 - X - C w).roots.toFinset ↔ y ^ 2 + y = w := by
  haveI := KloostermanFixedCondY.charP_algebraicClosure_two (F := F)
  have hne : (X ^ 2 - X - C w : (AlgebraicClosure F)[X]) ≠ 0 := by
    intro h
    have := natDegree_artinSchreier_poly (K := AlgebraicClosure F) 2 Nat.prime_two w
    rw [h] at this
    simp at this
  rw [mem_roots_toFinset_iff_eval_eq_zero hne]
  simp only [eval_sub, eval_pow, eval_X, eval_C]
  have h2 : (2 : AlgebraicClosure F) = 0 := CharTwo.two_eq_zero
  constructor
  · intro h; linear_combination h + y * h2
  · intro h; linear_combination h - y * h2

omit [CharP F 2] in
lemma hw (a₀ : F) (z : AlgebraicClosure F) :
    (algebraMap F _ a₀ / z) ^ 21 = algebraMap F _ (a₀ ^ 21) * (z ^ 21)⁻¹ := by
  rw [div_pow, map_pow, div_eq_mul_inv]

open Classical in
theorem per (hq : Fintype.card F = 64) (a₀ : F) (m : ℕ) (hm : 1 ≤ m) (h : ShiftScaleGroup 2 F) :
    KloostermanFixedPointCount a₀ m h = 42 * (U a₀ m h).card := by
  haveI := KloostermanFixedCondY.charP_algebraicClosure_two (F := F)
  have hS : {P : AlgebraicClosure F × AlgebraicClosure F | P.1 ≠ 0 ∧
      P.2 ^ 2 + P.2 = P.1 ^ 21 + (algebraMap F _ a₀ / P.1) ^ 21 ∧
      algebraMap F _ ((h.2 : F) ^ 3) * P.1 ^ (Fintype.card F ^ m) = P.1 ∧
      P.2 ^ (Fintype.card F ^ m) + ((Multiplicative.toAdd h.1).val : AlgebraicClosure F) = P.2} =
      ↑((U a₀ m h).biUnion fun u => (X ^ 21 - C u).roots.toFinset ×ˢ
        (X ^ 2 - X - C (u + algebraMap F _ (a₀ ^ 21) * u⁻¹)).roots.toFinset) := by
    ext ⟨z, y⟩
    simp only [Set.mem_setOf_eq, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_product, zmem, ymem, exists_prop]
    constructor
    · rintro ⟨hz, he, hzx, hy⟩
      have hzi := (KloostermanFixedCondZ.z_iff hq m hm h.2 z hz).mp hzx
      rw [hw] at he
      refine ⟨z ^ 21, ?_, rfl, he⟩
      rw [U, Finset.mem_filter, QuadraticFixedPointSum.mem_fix m hm]
      exact ⟨hzi.1, pow_ne_zero _ hz, hzi.2,
        (KloostermanFixedCondY.pow_add_eq_self_iff_trace_add_eq_zero hq m y _ he (w_fix m (z ^ 21) hzi.1 _) _).mp hy⟩
    · rintro ⟨u, hu, rfl, he⟩
      rw [U, Finset.mem_filter, QuadraticFixedPointSum.mem_fix m hm] at hu
      obtain ⟨hfix, hu0, hnm, htr⟩ := hu
      have hz : z ≠ 0 := by rintro rfl; simp at hu0
      exact ⟨hz, by rw [hw]; exact he, (KloostermanFixedCondZ.z_iff hq m hm h.2 z hz).mpr ⟨hfix, hnm⟩,
        (KloostermanFixedCondY.pow_add_eq_self_iff_trace_add_eq_zero hq m y _ he (w_fix m _ hfix _) _).mpr htr⟩
  have h21 : ((21 : ℕ) : AlgebraicClosure F) ≠ 0 := by
    have h2 : (2 : AlgebraicClosure F) = 0 := CharTwo.two_eq_zero
    intro h0
    apply one_ne_zero (α := AlgebraicClosure F)
    push_cast at h0
    linear_combination h0 - 10 * h2
  have hc : ∀ u ∈ U a₀ m h, ((X ^ 21 - C u).roots.toFinset ×ˢ
      (X ^ 2 - X - C (u + algebraMap F _ (a₀ ^ 21) * u⁻¹)).roots.toFinset).card = 42 := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2.1
    rw [Finset.card_product, card_roots_toFinset_eq_natDegree_of_separable (separable_X_pow_sub_C u h21 hu0),
      card_roots_toFinset_eq_natDegree_of_separable (separable_artinSchreier_poly 2 _), natDegree_X_pow_sub_C,
      natDegree_artinSchreier_poly 2 Nat.prime_two]
  rw [KloostermanFixedPointCount, hS, Set.ncard_coe_finset, Finset.card_biUnion, Finset.sum_congr rfl hc,
    Finset.sum_const, smul_eq_mul, mul_comm]
  intro u₁ _ u₂ _ hne
  refine Finset.disjoint_left.mpr (fun P h1 h2 => hne ?_)
  rw [Finset.mem_product, zmem] at h1 h2
  rw [← h1.1, ← h2.1]

end KloostermanFixedPerElement
end G
end PadicSections
