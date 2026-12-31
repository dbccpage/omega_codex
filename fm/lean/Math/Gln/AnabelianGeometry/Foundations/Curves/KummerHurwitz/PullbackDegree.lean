import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.RamificationIndexSum

namespace PadicSections
namespace G

open B

section
variable {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field E] [Algebra F E]
  [Algebra k E] [IsScalarTower k F E]
variable (hF : IsFunField k F) (hE : IsFunField k E) {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) {f : F} (hf : ∀ b : F, b ^ l ≠ f) {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) {D : HDiv k F} (hD : IsDivOf k F f D)

include hF hE hl hlk hf hy hadj hD

theorem sum_pullback_add_kummerRamificationIdx_sub_one [DecidableEq (HPlace k F)] [DecidableEq (HPlace k E)] (Z : HDiv k F) (s : Finset (HPlace k F)) (hs : ∀ P, P ∈ s ↔ ¬ (l : ℤ) ∣ D P) :
    ∑ W ∈ (Z.support ∪ s).biUnion (KummerPlacesAbove hF hE hl hlk hf hy hadj hD),
      ((KummerRamificationIdx hl hy hadj (D := D) W : ℤ) * Z (KummerPlaceBelow hl.pos hy hadj W) +
        ((KummerRamificationIdx hl hy hadj (D := D) W : ℤ) - 1)) =
      l * ∑ V ∈ Z.support, Z V + ((l : ℤ) - 1) * s.card := by
  set TV := KummerPlacesAbove hF hE hl hlk hf hy hadj hD
  have hdisj : ((Z.support ∪ s : Finset (HPlace k F)) : Set (HPlace k F)).PairwiseDisjoint TV := by
    intro V _ V' _ hne
    refine Finset.disjoint_left.2 fun W hW hW' => hne ?_
    exact ((mem_kummerPlacesAbove_iff_kummerPlaceBelow_eq hF hE hl hlk hf hy hadj hD V W).1 hW).symm.trans
      ((mem_kummerPlacesAbove_iff_kummerPlaceBelow_eq hF hE hl hlk hf hy hadj hD V' W).1 hW')
  rw [Finset.sum_biUnion hdisj]
  have hin : ∀ V, ∑ W ∈ TV V, ((KummerRamificationIdx hl hy hadj (D := D) W : ℤ) *
      Z (KummerPlaceBelow hl.pos hy hadj W) + ((KummerRamificationIdx hl hy hadj (D := D) W : ℤ) - 1)) =
      l * Z V + (if V ∈ s then (l : ℤ) - 1 else 0) := by
    intro V
    have hb : ∀ W ∈ TV V, KummerPlaceBelow hl.pos hy hadj W = V :=
      fun W hW => (mem_kummerPlacesAbove_iff_kummerPlaceBelow_eq hF hE hl hlk hf hy hadj hD V W).1 hW
    rw [Finset.sum_congr rfl fun W hW => by rw [hb W hW], Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, sum_kummerRamificationIdx hF hE hl hlk hf hy hadj hD V, Finset.sum_const,
      card_kummerPlacesAbove hF hE hl hlk hf hy hadj hD V]
    by_cases h : (l : ℤ) ∣ D V
    · rw [if_pos h, if_neg (by rw [hs]; exact not_not.2 h)]; simp
    · rw [if_neg h, if_pos ((hs V).2 h)]; simp
  rw [Finset.sum_congr rfl fun V _ => hin V, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : ∑ V ∈ Z.support ∪ s, Z V = ∑ V ∈ Z.support, Z V :=
    (Finset.sum_subset Finset.subset_union_left fun V _ hV => Finsupp.notMem_support_iff.1 hV).symm
  have h2 : (Z.support ∪ s).filter (fun V => V ∈ s) = s := by
    ext V; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  rw [h1, h2, mul_comm ((s.card : ℕ) : ℤ)]

end

end G
end PadicSections
