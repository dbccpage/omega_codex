import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitUnionBound.CyclicMatching

noncomputable section

namespace PadicSections
namespace G
namespace PrescribedValueMap

open Finset KummerReductionSourceData DigitBackgroundSet CyclicPositionMatching

variable {K : Type} [Field K]

def mt (n y : ℕ) (a : ℕ × List (Fin 3 → ℕ)) : Bool := decide ((y % n + n - a.1 % n) % n < a.2.length)

theorem prescribedValue_eq_map_find (n : ℕ) (arcs : List (ℕ × List (Fin 3 → ℕ))) (y : ℕ) :
    pv n arcs y = (arcs.find? (mt n y)).map
      fun a => a.2.getD ((y % n + n - a.1 % n) % n) (fun _ => 0) := rfl

theorem mod_mem_arc_of_mt {n y : ℕ} (hn : 0 < n) {a : ℕ × List (Fin 3 → ℕ)} (h : mt n y a = true) :
    y % n ∈ arc n a.1 a.2.length := by
  unfold mt at h
  obtain ⟨x, hx, he⟩ := match_mem n a.1 a.2.length y hn (of_decide_eq_true h)
  exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx, he⟩

theorem pairwise_arcs (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (n ta : ℕ)
    (hjj : ∀ j j', j ≠ j' → Disjoint (arc n (n - (X.la j n).val) wep.length)
      (arc n (n - (X.la j' n).val) wep.length))
    (hjb : ∀ j, Disjoint (arc n (n - (X.la j n).val) wep.length) (arc n ta blk.length)) :
    (arcsOf X wep blk n ta).Pairwise
      (fun a b => Disjoint (arc n a.1 a.2.length) (arc n b.1 b.2.length)) := by
  unfold arcsOf
  rw [List.pairwise_append]
  refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
  · rw [List.pairwise_map]
    apply (List.nodup_finRange X.J).pairwise_of_forall_ne
    intro j _ j' _ hne
    simpa [List.length_map] using hjj j j' hne
  · intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    simpa [List.length_map] using hjb j

theorem prescribedValue_of_mem_arcs (n : ℕ) (hn : 0 < n) (arcs : List (ℕ × List (Fin 3 → ℕ)))
    (hP : arcs.Pairwise (fun a b => Disjoint (arc n a.1 a.2.length) (arc n b.1 b.2.length)))
    (hlen : ∀ a ∈ arcs, a.2.length ≤ n) (a : ℕ × List (Fin 3 → ℕ)) (ha : a ∈ arcs)
    (x : ℕ) (hx : x < a.2.length) :
    pv n arcs ((a.1 + x) % n) = some (a.2.getD x (fun _ => 0)) := by
  have hm : mt n ((a.1 + x) % n) a = true := by
    unfold mt; rw [mem_match n a.1 a.2.length x hn (hlen a ha) hx]; simpa using hx
  have hf := find_eq (mt n ((a.1 + x) % n))
    (fun a b => Disjoint (arc n a.1 a.2.length) (arc n b.1 b.2.length))
    (fun a b hab ha hb => Finset.disjoint_left.mp hab (mod_mem_arc_of_mt hn ha) (mod_mem_arc_of_mt hn hb)) arcs hP a ha hm
  rw [prescribedValue_eq_map_find, hf, Option.map_some, mem_match n a.1 a.2.length x hn (hlen a ha) hx]

theorem arcs_len (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (n ta : ℕ)
    (hL : wep.length ≤ n) (hB : blk.length ≤ n) : ∀ a ∈ arcsOf X wep blk n ta, a.2.length ≤ n := by
  intro a ha
  unfold arcsOf at ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h; simpa using hL
  · rw [List.mem_singleton] at h; subst h; exact hB

theorem prescribedValue_arcsOf_wep (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (n ta : ℕ)
    (hn : 0 < n) (hL : wep.length ≤ n) (hB : blk.length ≤ n)
    (hjj : ∀ j j', j ≠ j' → Disjoint (arc n (n - (X.la j n).val) wep.length)
      (arc n (n - (X.la j' n).val) wep.length))
    (hjb : ∀ j, Disjoint (arc n (n - (X.la j n).val) wep.length) (arc n ta blk.length))
    (j : Fin X.J) (x : ℕ) (hx : x < wep.length) :
    pv n (arcsOf X wep blk n ta) ((n - (X.la j n).val + x) % n) = some (prj j (wep.get ⟨x, hx⟩)) := by
  have ha : (n - (X.la j n).val, wep.map (prj j)) ∈ arcsOf X wep blk n ta := by
    unfold arcsOf; exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  have := prescribedValue_of_mem_arcs n hn _ (pairwise_arcs X wep blk n ta hjj hjb) (arcs_len X wep blk n ta hL hB) _ ha x
    (by simpa using hx)
  rw [this]; simp [List.getD_eq_getElem?_getD, hx]

theorem prescribedValue_arcsOf_block (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (n ta : ℕ)
    (hn : 0 < n) (hL : wep.length ≤ n) (hB : blk.length ≤ n)
    (hjj : ∀ j j', j ≠ j' → Disjoint (arc n (n - (X.la j n).val) wep.length)
      (arc n (n - (X.la j' n).val) wep.length))
    (hjb : ∀ j, Disjoint (arc n (n - (X.la j n).val) wep.length) (arc n ta blk.length))
    (x : ℕ) (hx : x < blk.length) :
    pv n (arcsOf X wep blk n ta) ((ta + x) % n) = some (blk.get ⟨x, hx⟩) := by
  have ha : (ta, blk) ∈ arcsOf X wep blk n ta := by
    unfold arcsOf; exact List.mem_append_right _ (List.mem_singleton_self _)
  have := prescribedValue_of_mem_arcs n hn _ (pairwise_arcs X wep blk n ta hjj hjb) (arcs_len X wep blk n ta hL hB) _ ha x hx
  rw [this]; simp [List.getD_eq_getElem?_getD, hx]

theorem prescribedValue_eq_none_of_notMem_arc (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (blk : List (Fin 3 → ℕ)) (n ta : ℕ)
    (hn : 0 < n) (y : ℕ) (hy : y < n) (h1 : ∀ j, y ∉ arc n (n - (X.la j n).val) wep.length)
    (h2 : y ∉ arc n ta blk.length) : pv n (arcsOf X wep blk n ta) y = none := by
  rw [prescribedValue_eq_map_find, Option.map_eq_none_iff, List.find?_eq_none]
  intro a ha hm
  have hmem := mod_mem_arc_of_mt hn hm
  rw [Nat.mod_eq_of_lt hy] at hmem
  unfold arcsOf at ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact h1 j (by simpa using hmem)
  · rw [List.mem_singleton] at h; subst h; exact h2 hmem

theorem prescribedValue_lt (n q : ℕ) (hq : 0 < q) (arcs : List (ℕ × List (Fin 3 → ℕ)))
    (hA : ∀ a ∈ arcs, ∀ l ∈ a.2, ∀ w, l w < q) (y : ℕ) (l : Fin 3 → ℕ)
    (h : pv n arcs y = some l) : ∀ w, l w < q := by
  rw [prescribedValue_eq_map_find, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  have ham := List.mem_of_find?_eq_some ha
  intro w
  rw [List.getD_eq_getElem?_getD]
  cases hg : a.2[(y % n + n - a.1 % n) % n]? with
  | none => simpa using hq
  | some l' => simpa using hA a ham l' (List.mem_of_getElem? hg) w

end PrescribedValueMap
end G
end PadicSections
