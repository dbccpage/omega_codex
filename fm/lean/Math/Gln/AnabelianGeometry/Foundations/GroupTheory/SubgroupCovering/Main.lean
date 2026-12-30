import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.SubgroupCovering.Statement

namespace PadicSections
namespace G

theorem finite_group_not_union_of_large_index_subgroups : PadicSections.G.NotUnionOfLargeIndexSubgroups := by
  intro G _ _ d H hH
  classical
  by_contra hcon
  push Not at hcon
  have hfin := Fintype.ofFinite G
  have hcov : (Finset.univ : Finset G) ⊆
      Finset.univ.biUnion (fun i => (Finset.univ.filter (fun g => g ∈ H i))) := by
    intro g _
    obtain ⟨i, hi⟩ := hcon g
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨i, hi⟩
  have h1 : Fintype.card G ≤ ∑ i, (Finset.univ.filter (fun g => g ∈ H i)).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have h2 : ∀ i, (d + 1) * (Finset.univ.filter (fun g => g ∈ H i)).card ≤ Nat.card G := by
    intro i
    have hc : (Finset.univ.filter (fun g => g ∈ H i)).card = Nat.card (H i) := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rw [hc, ← (H i).card_mul_index, mul_comm]
    exact Nat.mul_le_mul_left _ (hH i)
  have h3 : (d + 1) * Fintype.card G ≤ d * Nat.card G := by
    calc (d + 1) * Fintype.card G ≤ (d + 1) * ∑ i, (Finset.univ.filter (fun g => g ∈ H i)).card :=
          Nat.mul_le_mul_left _ h1
      _ = ∑ i, (d + 1) * (Finset.univ.filter (fun g => g ∈ H i)).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i : Fin d, Nat.card G := Finset.sum_le_sum (fun i _ => h2 i)
      _ = d * Nat.card G := by simp
  rw [← Nat.card_eq_fintype_card] at h3
  have hpos : 0 < Nat.card G := Nat.card_pos
  nlinarith

end G
end PadicSections
