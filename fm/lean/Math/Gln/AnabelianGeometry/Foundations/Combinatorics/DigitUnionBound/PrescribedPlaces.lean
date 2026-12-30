import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitUnionBound.ZeroDigits
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitUnionBound.DigitWordBound

noncomputable section

namespace PadicSections
namespace G
namespace DigitWordPrescribedPlaces

open Finset KummerReductionSourceData DigitBackgroundSet PrescribedValueMap BackgroundBlockBounds DigitWordValues

variable {K : Type} [Field K]

open Classical

theorem card_filter_matches_arc_le_length (n : ℕ) (hn : 0 < n) (a : ℕ × List (Fin 3 → ℕ)) :
    (univ.filter (fun y : Fin n => PrescribedValueMap.mt n y a = true)).card ≤ a.2.length := by
  have hs := Nat.mod_lt a.1 hn
  have : (univ.filter (fun y : Fin n => PrescribedValueMap.mt n y a = true)).card ≤ (range a.2.length).card := by
    apply Finset.card_le_card_of_injOn (fun y : Fin n => ((y : ℕ) % n + n - a.1 % n) % n)
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
      unfold PrescribedValueMap.mt at hy
      simpa using of_decide_eq_true hy
    · intro y1 _ y2 _ he
      simp only at he
      have h1 := y1.2; have h2 := y2.2
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at he
      have e1 : (y1 : ℕ) + n - a.1 % n = y1 + (n - a.1 % n) := by omega
      have e2 : (y2 : ℕ) + n - a.1 % n = y2 + (n - a.1 % n) := by omega
      rw [e1, e2] at he
      have := Nat.ModEq.add_right_cancel' (n - a.1 % n) he
      unfold Nat.ModEq at this
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
      exact Fin.ext this
  simpa using this

theorem card_any (n : ℕ) (hn : 0 < n) : ∀ arcs : List (ℕ × List (Fin 3 → ℕ)),
    (univ.filter (fun y : Fin n => ∃ a ∈ arcs, PrescribedValueMap.mt n y a = true)).card ≤ (arcs.map (fun a => a.2.length)).sum := by
  intro arcs
  induction arcs with
  | nil => simp
  | cons a l ih =>
    have hsub : univ.filter (fun y : Fin n => ∃ b ∈ a :: l, PrescribedValueMap.mt n y b = true) ⊆
        univ.filter (fun y : Fin n => PrescribedValueMap.mt n y a = true) ∪ univ.filter (fun y : Fin n => ∃ b ∈ l, PrescribedValueMap.mt n y b = true) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, Finset.mem_union] at hy ⊢
      obtain ⟨b, hb, hm⟩ := hy
      rcases hb with rfl | hb
      · exact Or.inl hm
      · exact Or.inr ⟨b, hb, hm⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ a.2.length + (l.map (fun a => a.2.length)).sum := Nat.add_le_add (card_filter_matches_arc_le_length n hn a) ih
      _ = _ := by simp

def PrescribedDigitPlaces (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (i ta : ℕ) :
    Finset (Fin i.factorial) :=
  univ.filter (fun y : Fin i.factorial => (pv i.factorial (arcsOf X wep blk i.factorial ta) y).isSome)

theorem card_prescribedDigitPlaces_le (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (i ta : ℕ) :
    (PrescribedDigitPlaces X wep blk i ta).card ≤ X.J * wep.length + blk.length := by
  have h1 : PrescribedDigitPlaces X wep blk i ta = univ.filter (fun y : Fin i.factorial =>
      ∃ a ∈ arcsOf X wep blk i.factorial ta, PrescribedValueMap.mt i.factorial y a = true) := by
    unfold PrescribedDigitPlaces; apply Finset.filter_congr; intro y _
    rw [prescribedValue_eq_map_find, Option.isSome_map, List.find?_isSome]
  rw [h1]
  refine le_trans (card_any _ (Nat.factorial_pos i) _) (le_of_eq ?_)
  unfold arcsOf
  simp [List.map_append, List.sum_append, Function.comp_def]

theorem digitWord_eq_of_notMem_prescribedDigitPlaces (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (i ta : ℕ)
    (h : FreeDigitWord (qq X) i) (y : Fin i.factorial) (hy : y ∉ PrescribedDigitPlaces X wep blk i ta) :
    dW X wep blk i ta h y = (h y).1 := by
  have hp : pv i.factorial (arcsOf X wep blk i.factorial ta) y = none := by
    unfold PrescribedDigitPlaces at hy; simpa using hy
  rw [digitWord_of_prescribedValue_none X wep blk i ta h _ hp]
  congr 2; exact Fin.ext (Nat.mod_eq_of_lt y.2)

theorem aOf_cast (X : Src K) (n : ℕ) (d : ℕ → Fin 3 → ℕ) (w : Fin 3) :
    aOf X n d w = ((∑ i ∈ range n, d i w * qq X ^ i : ℕ) : ZMod (qq X ^ n - 1)) := by
  unfold aOf; push_cast; rfl

end DigitWordPrescribedPlaces
end G
end PadicSections

