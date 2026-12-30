import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.CyclicArcs
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Defs

namespace PadicSections
namespace G
namespace SegmentPositionRange

open DigitBackgroundSet

theorem add_mod_eq_add_sub_sub_mod_mod (ta la nn : ℕ) (hla : la < nn) :
    (ta + la) % nn = (ta + nn - (nn - la) % nn) % nn := by
  rcases Nat.eq_zero_or_pos la with h0 | h0
  · subst h0
    rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.add_zero, Nat.add_mod_right]
  · rw [Nat.mod_eq_of_lt (show nn - la < nn by omega), show ta + nn - (nn - la) = ta + la by omega]

theorem mem_of_int (a s l nn y : ℕ) (hn : 0 < nn) (h1 : (s + nn - a % nn) % nn ≤ y)
    (h2 : y < (s + nn - a % nn) % nn + l) : (a + y) % nn ∈ arc nn s l := by
  refine Finset.mem_image.2 ⟨y - (s + nn - a % nn) % nn, Finset.mem_range.2 (by omega), ?_⟩
  rw [← CyclicArcPositions.add_sub_mod_add_mod_eq_add_mod a s nn _ hn]
  congr 2
  omega

theorem int_of_mem (a s l nn y : ℕ) (hn : 0 < nn) (hy : y < nn) (hr : (s + nn - a % nn) % nn + l ≤ nn)
    (h : (a + y) % nn ∈ arc nn s l) :
    (s + nn - a % nn) % nn ≤ y ∧ y < (s + nn - a % nn) % nn + l := by
  obtain ⟨x, hx, heq⟩ := Finset.mem_image.1 h
  rw [Finset.mem_range] at hx
  have := CyclicArcPositions.eq_sub_mod_add_of_add_mod_eq a y s x nn hn hy heq.symm (by omega)
  omega

theorem disjoint_intervals_of_disjoint_arcs (a s l s' l' nn : ℕ) (hn : 0 < nn) (hd : Disjoint (arc nn s l) (arc nn s' l')) :
    ∀ y, (s + nn - a % nn) % nn ≤ y → y < (s + nn - a % nn) % nn + l →
      (s' + nn - a % nn) % nn ≤ y → y < (s' + nn - a % nn) % nn + l' → False := by
  intro y h1 h2 h3 h4
  exact Finset.disjoint_left.1 hd (mem_of_int a s l nn y hn h1 h2) (mem_of_int a s' l' nn y hn h3 h4)

theorem zero_pos (a nn : ℕ) (hn : 0 < nn) : (a + nn - a % nn) % nn = 0 := by
  have h1 : a % nn < nn := Nat.mod_lt a hn
  have : a + nn - a % nn = nn * (a / nn + 1) := by
    have := Nat.div_add_mod a nn
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [this, Nat.mul_mod_right]

theorem seg_rng (a s l l0 nn : ℕ) (hn : 0 < nn) (hl : 0 < l) (hl0 : 0 < l0) (hl0n : l0 ≤ nn)
    (hd : Disjoint (arc nn s l) (arc nn a l0)) :
    l0 ≤ (s + nn - a % nn) % nn ∧ (s + nn - a % nn) % nn + l ≤ nn := by
  have hr : (s + nn - a % nn) % nn < nn := Nat.mod_lt _ hn
  have h0 := zero_pos a nn hn
  constructor
  · by_contra h
    push Not at h
    have m1 := mem_of_int a s l nn ((s + nn - a % nn) % nn) hn le_rfl (by omega)
    have m2 := mem_of_int a a l0 nn ((s + nn - a % nn) % nn) hn (by omega) (by omega)
    exact Finset.disjoint_left.1 hd m1 m2
  · by_contra h
    push Not at h
    have m1 : (a + nn) % nn ∈ arc nn s l := by
      refine Finset.mem_image.2 ⟨nn - (s + nn - a % nn) % nn, Finset.mem_range.2 (by omega), ?_⟩
      rw [← CyclicArcPositions.add_sub_mod_add_mod_eq_add_mod a s nn _ hn]
      congr 2
      omega
    have m2 := mem_of_int a a l0 nn 0 hn (by omega) (by omega)
    rw [Nat.add_mod_right] at m1
    rw [Nat.add_zero] at m2
    exact Finset.disjoint_left.1 hd m1 m2

end SegmentPositionRange
end G
end PadicSections
