import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Defs

namespace PadicSections
namespace G
namespace DisjointArcExistence

open Finset

theorem arc_disj {n s s' a b : ℕ}
    (h : ∀ z : ℤ, z ≡ (s' : ℤ) - s [ZMOD n] → ¬ (-(b : ℤ) < z ∧ z < a)) :
    Disjoint (PadicSections.G.DigitBackgroundSet.arc n s a) (PadicSections.G.DigitBackgroundSet.arc n s' b) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  simp only [PadicSections.G.DigitBackgroundSet.arc, Finset.mem_image, Finset.mem_range] at hu hu'
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, hxy⟩ := hu'
  have hm : ((s' + y : ℕ) : ℤ) ≡ ((s + x : ℕ) : ℤ) [ZMOD n] := by
    unfold Int.ModEq
    rw [← Int.natCast_mod, ← Int.natCast_mod, hxy]
  have hd := Int.modEq_iff_dvd.mp hm
  apply h ((x : ℤ) - y)
  · apply Int.modEq_iff_dvd.mpr
    have : (s' : ℤ) - s - ((x : ℤ) - y) = -(((s + x : ℕ) : ℤ) - ((s' + y : ℕ) : ℤ)) := by
      push_cast; ring
    rw [this]; exact dvd_neg.mpr hd
  · constructor <;> omega

theorem exists_good {ι : Type} [Fintype ι] (n L B : ℕ) (s : ι → ℤ)
    (hn : Fintype.card ι * (L + B) < n) :
    ∃ ta : ℕ, ta < n ∧ ∀ p, ∀ z : ℤ, z ≡ (ta : ℤ) + s p [ZMOD n] → ¬ (-(B : ℤ) < z ∧ z < L) := by
  classical
  let Bd : Finset ℕ := (univ : Finset ι).biUnion fun p =>
    (Finset.Ioo (-(B : ℤ)) (L : ℤ)).image fun z => ((z - s p) % (n : ℤ)).toNat
  have hc : Bd.card ≤ Fintype.card ι * (L + B) := by
    refine (Finset.card_biUnion_le).trans ?_
    have : ∀ p ∈ (univ : Finset ι), ((Finset.Ioo (-(B : ℤ)) (L : ℤ)).image
        fun z => ((z - s p) % (n : ℤ)).toNat).card ≤ L + B := by
      intro p _
      refine (Finset.card_image_le).trans ?_
      rw [Int.card_Ioo]; omega
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have hlt : Bd.card < (range n).card := by rw [Finset.card_range]; omega
  obtain ⟨ta, hta, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_range] at hta
  refine ⟨ta, hta, fun p z hz hw => hnot ?_⟩
  simp only [Bd, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Ioo]
  refine ⟨p, z, hw, ?_⟩
  have h1 : z - s p ≡ (ta : ℤ) [ZMOD n] := by
    have := hz.sub_right (s p); simpa using this
  unfold Int.ModEq at h1
  rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
  simp

end DisjointArcExistence
end G
end PadicSections
