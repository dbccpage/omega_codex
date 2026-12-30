import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.FractionalPartDigits
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.BoxCoordinates
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.PrescribedPlaces

noncomputable section

namespace PadicSections
namespace G
namespace DigitBoxEventualBound

open Finset KummerReductionSourceData PadicSections.G.DigitBackgroundSet PadicSections.G.DigitBoxMembership PadicSections.G.PrescribedArcLengths

variable {K : Type} [Field K]

theorem ev1 (p : ℕ) (X : Src K) (hS : SrcAx p X) (hq : 2 < qq X) (hI : Ind X) (hF : Four (K := K))
    (wep : List (Idx X.J X.t → ℕ)) (hwep : ∀ l ∈ wep, ∀ idx, l idx < qq X) (blk : List (Fin 3 → ℕ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ i0 : ℕ, ∀ i, i0 ≤ i → ∀ ta : ℕ, wep.length ≤ i.factorial →
      ((qq X : ℝ) ^ (X.t * wep.length))⁻¹ - ε ≤
        frac (q := qq X) (i := i) (fun h => ∀ x (hx : x < wep.length), ∀ r : Fin X.t,
          uL X i.factorial (dW X wep blk i ta h) x (Sum.inr r) = wep.get ⟨x, hx⟩ (Sum.inr r)) := by
  set L := wep.length with hLdef
  have hq1 : 1 ≤ qq X := by omega
  let e : Fin X.t → ℕ → ℕ := fun r x => if hx : x < L then wep.get ⟨x, hx⟩ (Sum.inr r) else 0
  have he : ∀ r x, e r x < qq X := by
    intro r x; simp only [e]; split_ifs
    · exact hwep _ (List.get_mem _ _) _
    · omega
  let bx : Fin X.t → ℕ := fun r => ∑ x ∈ range L, e r x * qq X ^ x
  have hbx : ∀ bx' ∈ ({bx} : Finset (Fin X.t → ℕ)), ∀ r, bx' r < qq X ^ L := by
    intro bx' hb r
    rw [mem_singleton] at hb; subst hb
    have := DigitExtraction.sum_le (qq X) hq1 (e r) (he r) L
    have : 1 ≤ qq X ^ L := Nat.one_le_pow _ _ hq1
    simp only [bx]; omega
  obtain ⟨i0, hi0⟩ := u_digit p X hS hq hI hF (X.J * L + blk.length) L {bx} hbx ε hε
  refine ⟨i0, fun i hi ta hL => ?_⟩
  set n := i.factorial
  have hn : 0 < n := Nat.factorial_pos i
  set arcs := arcsOf X wep blk n ta
  have hcard : (PrescribedPlaces n arcs).card ≤ X.J * L + blk.length := by
    have := card_prescribedPlaces_le n hn arcs; rwa [arcs_sum] at this
  have h1 := hi0 i hi (PrescribedPlaces n arcs) hcard (fun y => (pv n arcs y).getD 0) 0 (by omega)
  have heq : frac (q := qq X) (i := i) (fun h => ∀ x (hx : x < L), ∀ r : Fin X.t,
      uL X n (dW X wep blk i ta h) x (Sum.inr r) = wep.get ⟨x, hx⟩ (Sum.inr r)) =
      frac (q := qq X) (i := i) (fun h => CoordinateDigitBlock X i (PrescribedPlaces n arcs) (fun y => (pv n arcs y).getD 0) 0 L h ∈
        ({bx} : Finset (Fin X.t → ℕ))) := by
    congr 1
    funext h
    apply propext
    rw [mem_singleton, funext_iff, dW_eq_dP_prescribedPlaces]
    unfold CoordinateDigitBlock uL
    constructor
    · intro H r
      have := (DigitBoxExpansion.digits_iff (qq X) hq1
        (xa X n (aOf X n (dP (PrescribedPlaces n arcs) (fun y => (pv n arcs y).getD 0) h)) (Sum.inr r)).val 0 L
        (e r) (he r)).1 (by
          intro x hx
          have := H x hx r
          rw [Nat.mod_eq_of_lt (show x < n by omega)] at this
          simp only [zero_add, e, dif_pos hx]; exact this)
      simpa using this
    · intro H x hx r
      have := (DigitBoxExpansion.digits_iff (qq X) hq1
        (xa X n (aOf X n (dP (PrescribedPlaces n arcs) (fun y => (pv n arcs y).getD 0) h)) (Sum.inr r)).val 0 L
        (e r) (he r)).2 (by simpa using H r) x hx
      rw [Nat.mod_eq_of_lt (show x < n by omega)]
      simpa [e, dif_pos hx] using this
  rw [heq]
  rw [card_singleton, Nat.cast_one, one_mul] at h1
  have hc : ((qq X : ℝ) ^ (X.t * L))⁻¹ = (((qq X : ℝ) ^ L) ^ X.t)⁻¹ := by rw [← pow_mul, mul_comm]
  rw [hc]
  have := (abs_le.1 h1).1
  linarith

end DigitBoxEventualBound
end G
end PadicSections
