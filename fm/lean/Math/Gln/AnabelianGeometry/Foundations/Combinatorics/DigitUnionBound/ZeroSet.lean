import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitUnionBound.PrescribedPlaces

noncomputable section

namespace PadicSections
namespace G
namespace DigitFiberZeroSet

open Finset KummerReductionSourceData DigitBackgroundSet DigitGeometricSum PrescribedValueMap BackgroundBlockBounds DigitWordValues DigitWordPrescribedPlaces

variable {K : Type} [Field K]

open Classical

theorem fiber (X : Src K) (hq : 2 < qq X) (hR : Rot (K := K)) (wep : List (Idx X.J X.t → ℕ))
    (blk : List (Fin 3 → ℕ)) (i ta : ℕ) (hw : ∀ l ∈ wep, ∀ idx, l idx < qq X)
    (hb : ∀ l ∈ blk, ∀ w, l w < qq X) (a : Fin 3 → ZMod (qq X ^ i.factorial - 1)) (ha : ∀ w, a w ≠ 0) :
    (univ.filter (fun h : FreeDigitWord (qq X) i => aOf X i.factorial (dW X wep blk i ta h) = a)).card ≤
      (backgroundLetters (qq X)).card ^ (PrescribedDigitPlaces X wep blk i ta).card := by
  have hq0 : 0 < qq X := by omega
  have hsub : univ.filter (fun h : FreeDigitWord (qq X) i => aOf X i.factorial (dW X wep blk i ta h) = a) ⊆
      Fintype.piFinset (fun y : Fin i.factorial => if y ∈ PrescribedDigitPlaces X wep blk i ta then (univ : Finset ↥(backgroundLetters (qq X)))
        else univ.filter (fun l : ↥(backgroundLetters (qq X)) => l.1 = fun w => (a w).val / qq X ^ (y : ℕ) % qq X)) := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    rw [Fintype.mem_piFinset]
    intro y
    split_ifs with hy
    · exact Finset.mem_univ _
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨hv, _⟩ := hR X (by omega) i.factorial (Nat.factorial_pos i) (dW X wep blk i ta h)
        (digitWord_lt_base X wep blk i ta h hq0 hw hb) (digitWord_mod_factorial X wep blk i ta h) (by rw [hh]; exact ha)
      funext w
      rw [← digitWord_eq_of_notMem_prescribedDigitPlaces X wep blk i ta h y hy, ← hh, hv w,
        digit_of_sum (qq X) hq0 i.factorial (fun k => dW X wep blk i ta h k w)
          (fun k _ => digitWord_lt_base X wep blk i ta h hq0 hw hb k w) y y.2]
  refine le_trans (Finset.card_le_card hsub) ?_
  rw [Fintype.card_piFinset]
  calc _ ≤ ∏ y : Fin i.factorial, (if y ∈ PrescribedDigitPlaces X wep blk i ta then (backgroundLetters (qq X)).card else 1) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        intro y _
        split_ifs
        · simp [Finset.card_univ]
        · exact Finset.card_le_one.mpr fun x hx z hz =>
            Subtype.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm)
    _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem zero_set (X : Src K) (hq : 2 < qq X) (wep : List (Idx X.J X.t → ℕ))
    (blk : List (Fin 3 → ℕ)) (i ta : ℕ) (w : Fin 3) (e : ℕ) :
    (univ.filter (fun h : FreeDigitWord (qq X) i => ∀ y, y ∉ PrescribedDigitPlaces X wep blk i ta → (h y).1 w = e)).card ≤
      (backgroundLetters (qq X)).card ^ (PrescribedDigitPlaces X wep blk i ta).card * ((backgroundLetters (qq X)).card - 1) ^ (PrescribedDigitPlaces X wep blk i ta)ᶜ.card := by
  have hsub : univ.filter (fun h : FreeDigitWord (qq X) i => ∀ y, y ∉ PrescribedDigitPlaces X wep blk i ta → (h y).1 w = e) ⊆
      Fintype.piFinset (fun y : Fin i.factorial => if y ∈ PrescribedDigitPlaces X wep blk i ta then (univ : Finset ↥(backgroundLetters (qq X)))
        else univ.filter (fun l : ↥(backgroundLetters (qq X)) => l.1 w = e)) := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    rw [Fintype.mem_piFinset]
    intro y
    split_ifs with hy
    · exact Finset.mem_univ _
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hh y hy
  have hone : (univ.filter (fun l : ↥(backgroundLetters (qq X)) => l.1 w = e)).card ≤ (backgroundLetters (qq X)).card - 1 := by
    have hA := zero_zero_pred_mem_backgroundLetters (qq X) (by omega)
    have hB := one_pred_zero_mem_backgroundLetters (qq X) (by omega)
    have hab := zero_zero_pred_apply_ne_one_pred_zero_apply (qq X) (by omega) w
    obtain ⟨ls, hls, hne⟩ : ∃ ls : Fin 3 → ℕ, ∃ h : ls ∈ backgroundLetters (qq X), ls w ≠ e := by
      by_cases h0 : (![0, 0, qq X - 1] : Fin 3 → ℕ) w = e
      · exact ⟨_, hB, fun h1 => hab (h0.trans h1.symm)⟩
      · exact ⟨_, hA, h0⟩
    have hs : univ.filter (fun l : ↥(backgroundLetters (qq X)) => l.1 w = e) ⊆ univ.erase ⟨ls, hls⟩ := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      refine Finset.mem_erase.mpr ⟨fun h => hne ?_, Finset.mem_univ _⟩
      rw [← hl, h]
    refine le_trans (Finset.card_le_card hs) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
  refine le_trans (Finset.card_le_card hsub) ?_
  rw [Fintype.card_piFinset, ← Finset.prod_mul_prod_compl (PrescribedDigitPlaces X wep blk i ta)]
  apply Nat.mul_le_mul
  · rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro y hy; rw [if_pos hy]; simp [Finset.card_univ]
  · rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro y hy; rw [if_neg (Finset.mem_compl.mp hy)]; exact hone

theorem zero_of (X : Src K) (hq : 2 < qq X) (wep : List (Idx X.J X.t → ℕ))
    (blk : List (Fin 3 → ℕ)) (i ta : ℕ) (hw : ∀ l ∈ wep, ∀ idx, l idx < qq X)
    (hb : ∀ l ∈ blk, ∀ w, l w < qq X) (h : FreeDigitWord (qq X) i) (w : Fin 3)
    (hz : aOf X i.factorial (dW X wep blk i ta h) w = 0) :
    (∀ y, y ∉ PrescribedDigitPlaces X wep blk i ta → (h y).1 w = 0) ∨ (∀ y, y ∉ PrescribedDigitPlaces X wep blk i ta → (h y).1 w = qq X - 1) := by
  rw [aOf_cast] at hz
  rcases zero_digits (qq X) (by omega) i.factorial (Nat.factorial_pos i) (fun k => dW X wep blk i ta h k w)
    (fun k _ => digitWord_lt_base X wep blk i ta h (by omega) hw hb k w) hz with H | H
  · left; intro y hy; rw [← digitWord_eq_of_notMem_prescribedDigitPlaces X wep blk i ta h y hy]; exact H y y.2
  · right; intro y hy; rw [← digitWord_eq_of_notMem_prescribedDigitPlaces X wep blk i ta h y hy]; exact H y y.2

end DigitFiberZeroSet
end G
end PadicSections
