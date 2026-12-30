import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitUnionBound.ZeroSet

noncomputable section

namespace PadicSections
namespace G
namespace ExceptionalSetUnion

open Finset KummerReductionSourceData DigitBackgroundSet DigitGeometricSum PrescribedValueMap BackgroundBlockBounds DigitWordValues DigitWordPrescribedPlaces DigitFiberZeroSet

variable {K : Type} [Field K]

open Classical

theorem bad_card (X : Src K) (hq : 2 < qq X) (hR : Rot (K := K)) (wep : List (Idx X.J X.t → ℕ))
    (blk : List (Fin 3 → ℕ)) (i ta : ℕ) (hw : ∀ l ∈ wep, ∀ idx, l idx < qq X)
    (hb : ∀ l ∈ blk, ∀ w, l w < qq X) (Bad : Finset (Fin 3 → ZMod (qq X ^ i.factorial - 1))) (b₀ : ℕ)
    (hBad : Bad.card ≤ b₀) :
    (univ.filter (fun h : FreeDigitWord (qq X) i => aOf X i.factorial (dW X wep blk i ta h) ∈ Bad ∨
      ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0)).card ≤
      b₀ * (backgroundLetters (qq X)).card ^ (PrescribedDigitPlaces X wep blk i ta).card +
        6 * ((backgroundLetters (qq X)).card ^ (PrescribedDigitPlaces X wep blk i ta).card *
          ((backgroundLetters (qq X)).card - 1) ^ (PrescribedDigitPlaces X wep blk i ta)ᶜ.card) := by
  set P := PrescribedDigitPlaces X wep blk i ta with hP
  set C := (backgroundLetters (qq X)).card with hCd
  have hsub : univ.filter (fun h : FreeDigitWord (qq X) i => aOf X i.factorial (dW X wep blk i ta h) ∈ Bad ∨
      ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0) ⊆
      (Bad.filter (fun a => ∀ w, a w ≠ 0)).biUnion
        (fun a => univ.filter (fun h : FreeDigitWord (qq X) i => aOf X i.factorial (dW X wep blk i ta h) = a)) ∪
      (univ : Finset (Fin 3)).biUnion (fun w =>
        univ.filter (fun h : FreeDigitWord (qq X) i => ∀ y, y ∉ P → (h y).1 w = 0) ∪
        univ.filter (fun h : FreeDigitWord (qq X) i => ∀ y, y ∉ P → (h y).1 w = qq X - 1)) := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    by_cases hz : ∃ w, aOf X i.factorial (dW X wep blk i ta h) w = 0
    · obtain ⟨w, hw0⟩ := hz
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, ?_⟩
      rcases zero_of X hq wep blk i ta hw hb h w hw0 with H | H
      · exact Finset.mem_union_left _ (by simpa using H)
      · exact Finset.mem_union_right _ (by simpa using H)
    · push Not at hz
      have hB : aOf X i.factorial (dW X wep blk i ta h) ∈ Bad := by
        rcases hh with h1 | ⟨w, h1⟩
        · exact h1
        · exact absurd h1 (hz w)
      apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hB, hz⟩, by simp⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ ?_))
  · refine le_trans Finset.card_biUnion_le ?_
    calc _ ≤ ∑ a ∈ Bad.filter (fun a => ∀ w, a w ≠ 0), C ^ P.card := by
          apply Finset.sum_le_sum; intro a ha
          exact fiber X hq hR wep blk i ta hw hb a (Finset.mem_filter.mp ha).2
      _ = (Bad.filter (fun a => ∀ w, a w ≠ 0)).card * C ^ P.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ b₀ * C ^ P.card := Nat.mul_le_mul_right _ (le_trans (Finset.card_filter_le _ _) hBad)
  · refine le_trans Finset.card_biUnion_le ?_
    calc _ ≤ ∑ _w : Fin 3, 2 * (C ^ P.card * (C - 1) ^ Pᶜ.card) := by
          apply Finset.sum_le_sum; intro w _
          refine le_trans (Finset.card_union_le _ _) ?_
          have h1 := zero_set X hq wep blk i ta w 0
          have h2 := zero_set X hq wep blk i ta w (qq X - 1)
          rw [← hP, ← hCd] at h1 h2
          omega
      _ = _ := by simp; ring

theorem union_frac {q i : ℕ} {ι : Type} [Fintype ι] (E G B : FreeDigitWord q i → Prop) (NC : ι → FreeDigitWord q i → Prop)
    (h : ∀ x, E x → G x ∨ (∃ j, NC j x) ∨ B x) :
    frac E ≤ frac G + ∑ j, frac (NC j) + frac B := by
  unfold frac
  rw [← Finset.sum_div, ← add_div, ← add_div]
  gcongr
  have hsub : univ.filter E ⊆ univ.filter G ∪ (univ : Finset ι).biUnion (fun j => univ.filter (NC j)) ∪
      univ.filter B := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases h x hx with h1 | ⟨j, h1⟩ | h1
    · simp [h1]
    · apply Finset.mem_union_left; apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simpa using h1⟩
    · simp [h1]
  have := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add_right (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_left Finset.card_biUnion_le _)) _))
  exact_mod_cast this

end ExceptionalSetUnion
end G
end PadicSections

