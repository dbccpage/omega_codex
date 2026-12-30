import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitUnionBound.PrescribedValue
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitUnionBound.BlockEntries

noncomputable section

namespace PadicSections
namespace G
namespace DigitWordValues

open Finset KummerReductionSourceData DigitBackgroundSet PrescribedValueMap BackgroundBlockBounds

variable {K : Type} [Field K]

section
variable (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (i ta : ℕ)
  (h : FreeDigitWord (qq X) i)

theorem digitWord_of_prescribedValue_some (y : ℕ) (l : Fin 3 → ℕ) (hp : pv i.factorial (arcsOf X wep blk i.factorial ta) y = some l) :
    dW X wep blk i ta h y = l := by
  simp only [dW, hp]

theorem digitWord_of_prescribedValue_none (y : ℕ) (hp : pv i.factorial (arcsOf X wep blk i.factorial ta) y = none) :
    dW X wep blk i ta h y = (h ⟨y % i.factorial, Nat.mod_lt _ (Nat.factorial_pos i)⟩).1 := by
  simp only [dW, hp]

theorem prescribedValue_mod (n : ℕ) (arcs : List (ℕ × List (Fin 3 → ℕ))) (y : ℕ) : pv n arcs (y % n) = pv n arcs y := by
  simp only [pv, Nat.mod_mod]

theorem digitWord_mod_factorial (y : ℕ) : dW X wep blk i ta h (y % i.factorial) = dW X wep blk i ta h y := by
  unfold dW
  rw [prescribedValue_mod]
  simp only [Nat.mod_mod]

variable (hL : wep.length ≤ i.factorial) (hB : blk.length ≤ i.factorial)
  (hjj : ∀ j j', j ≠ j' → Disjoint (arc i.factorial (i.factorial - (X.la j i.factorial).val) wep.length)
      (arc i.factorial (i.factorial - (X.la j' i.factorial).val) wep.length))
  (hjb : ∀ j, Disjoint (arc i.factorial (i.factorial - (X.la j i.factorial).val) wep.length)
      (arc i.factorial ta blk.length))
include hL hB hjj hjb

theorem digitWord_wep_eq_prj (j : Fin X.J) (x : ℕ) (hx : x < wep.length) :
    dW X wep blk i ta h ((i.factorial - (X.la j i.factorial).val + x) % i.factorial) =
      prj j (wep.get ⟨x, hx⟩) :=
  digitWord_of_prescribedValue_some X wep blk i ta h _ _ (prescribedValue_arcsOf_wep X wep blk _ ta (Nat.factorial_pos i) hL hB hjj hjb j x hx)

theorem digitWord_block_eq (x : ℕ) (hx : x < blk.length) :
    dW X wep blk i ta h ((ta + x) % i.factorial) = blk.get ⟨x, hx⟩ :=
  digitWord_of_prescribedValue_some X wep blk i ta h _ _ (prescribedValue_arcsOf_block X wep blk _ ta (Nat.factorial_pos i) hL hB hjj hjb x hx)

omit hL hB hjj hjb in
theorem digitWord_inBackground (y : ℕ) (hy : y < i.factorial)
    (h1 : ∀ j, y ∉ arc i.factorial (i.factorial - (X.la j i.factorial).val) wep.length)
    (h2 : y ∉ arc i.factorial ta blk.length) : InBackground (qq X) (dW X wep blk i ta h y) := by
  rw [digitWord_of_prescribedValue_none X wep blk i ta h y (prescribedValue_eq_none_of_notMem_arc X wep blk _ ta (Nat.factorial_pos i) y hy h1 h2)]
  exact bgF_inBackground (h _).2

end

theorem digitWord_lt_base (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (i ta : ℕ)
    (h : FreeDigitWord (qq X) i) (hq : 0 < qq X) (hw : ∀ l ∈ wep, ∀ idx, l idx < qq X)
    (hb : ∀ l ∈ blk, ∀ w, l w < qq X) : ∀ x w, dW X wep blk i ta h x w < qq X := by
  intro x w
  cases hp : pv i.factorial (arcsOf X wep blk i.factorial ta) x with
  | none => rw [digitWord_of_prescribedValue_none X wep blk i ta h x hp]; exact apply_lt_of_mem_backgroundLetters (h _).2 w
  | some l =>
    rw [digitWord_of_prescribedValue_some X wep blk i ta h x l hp]
    refine prescribedValue_lt _ _ hq _ ?_ x l hp w
    intro a ha l' hl' w'
    unfold arcsOf at ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl'
      exact hw l0 hl0 _
    · rw [List.mem_singleton] at ha; subst ha; exact hb l' hl' w'

end DigitWordValues
end G
end PadicSections
