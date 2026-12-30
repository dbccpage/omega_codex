import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.Pattern
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.DisjointArcs

noncomputable section

namespace PadicSections
namespace G
namespace BlockPositionFacts

open DigitBackgroundSet KummerReductionSourceData SegmentPositionRange

variable {K : Type} [Field K]

def blkOf (X : Src K) (wj : Fin X.J → List (Idx X.J X.t → ℕ)) (f1 f2 : List (Fin 3 → ℕ)) (N : ℕ) :
    List (Fin 3 → ℕ) :=
  f1 ++ (List.finRange X.J).flatMap (fun j => (List.replicate N ((wj j).map (prj j))).flatten) ++ f2

def laN (X : Src K) (nn : ℕ) (j : Fin X.J) : ℕ := (X.la j nn).val

def streamBlockStart (X : Src K) (nn ta : ℕ) (j : Fin X.J) : ℕ := (ta + laN X nn j) % nn

def offN (X : Src K) (wj : Fin X.J → List (Idx X.J X.t → ℕ)) (f1 : List (Fin 3 → ℕ)) (N : ℕ)
    (j : Fin X.J) : ℕ :=
  f1.length + N * ∑ j' : Fin X.J, if j' < j then (wj j').length else 0

def wordCopyStart (X : Src K) (wj : Fin X.J → List (Idx X.J X.t → ℕ)) (f1 : List (Fin 3 → ℕ)) (N nn ta : ℕ)
    (cc : Fin X.J → ℕ) (j : Fin X.J) : ℕ :=
  streamBlockStart X nn ta j + offN X wj f1 N j + cc j * (wj j).length

def aN (X : Src K) (nn : ℕ) (j : Fin X.J) : ℕ := nn - laN X nn j

def rN (X : Src K) (nn : ℕ) (j j'' : Fin X.J) : ℕ := (nn - laN X nn j'' + nn - aN X nn j % nn) % nn

theorem uL_mod_eq (X : Src K) (n : ℕ) (d : ℕ → Fin 3 → ℕ) (y : ℕ) : uL X n d (y % n) = uL X n d y := by
  unfold uL
  simp [Nat.mod_mod]

theorem len_mid (X : Src K) (wj : Fin X.J → List (Idx X.J X.t → ℕ)) (N : ℕ) :
    ((List.finRange X.J).flatMap (fun j => (List.replicate N ((wj j).map (prj j))).flatten)).length =
      N * ∑ j : Fin X.J, (wj j).length := by
  rw [List.length_flatMap, Finset.mul_sum, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [List.length_flatten, List.map_replicate, List.sum_replicate]

theorem sum_lt (J : ℕ) (f : Fin J → ℕ) (j : Fin J) :
    (∑ j' : Fin J, if j' < j then f j' else 0) + f j ≤ ∑ j' : Fin J, f j' := by
  have : f j = ∑ j' : Fin J, if j' = j then f j' else 0 := by
    rw [Finset.sum_ite_eq']; simp
  rw [this, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j' _
  by_cases h1 : j' < j
  · rw [if_pos h1, if_neg (ne_of_lt h1)]; simp
  · rw [if_neg h1]
    by_cases h2 : j' = j
    · rw [if_pos h2]; simp
    · rw [if_neg h2]; simp

theorem add_sub_sub_mod_mod_eq_add_mod (ta la la' nn : ℕ) (hla : la < nn) (hla' : la' < nn) :
    (ta + la' + nn - la + nn - (nn - la) % nn) % nn = (ta + la') % nn := by
  rcases Nat.eq_zero_or_pos la with h0 | h0
  · subst h0
    simp only [Nat.sub_zero, Nat.mod_self, Nat.add_mod_right]
  · rw [Nat.mod_eq_of_lt (show nn - la < nn by omega),
      show ta + la' + nn - la + nn - (nn - la) = ta + la' + nn by omega, Nat.add_mod_right]

theorem pos_facts (X : Src K) (wep : List (Idx X.J X.t → ℕ)) (wj : Fin X.J → List (Idx X.J X.t → ℕ))
    (f1 f2 : List (Fin 3 → ℕ)) (n₀ N i : ℕ) (d : ℕ → Fin 3 → ℕ) (ta : ℕ) (cc : Fin X.J → ℕ)
    (hwep : wep ≠ []) (hf1 : f1 ≠ []) (hf12 : f1.length ≤ f2.length)
    (hP : IsWordPattern X wep wj f1 f2 n₀ N i d ta cc) :
    0 < i.factorial ∧ n₀ ≤ i.factorial ∧ wep.length ≤ i.factorial ∧ (∀ x w, d x w < qq X) ∧
    (∀ j, laN X i.factorial j < i.factorial) ∧
    (∀ j, wep.length ≤ streamBlockStart X i.factorial ta j ∧
      streamBlockStart X i.factorial ta j + (blkOf X wj f1 f2 N).length ≤ i.factorial) ∧
    (∀ j, streamBlockStart X i.factorial ta j + f1.length ≤ wordCopyStart X wj f1 N i.factorial ta cc j ∧
      wordCopyStart X wj f1 N i.factorial ta cc j + (wj j).length + f1.length ≤
        streamBlockStart X i.factorial ta j + (blkOf X wj f1 f2 N).length) ∧
    (∀ j x (hx : x < (wj j).length), uL X i.factorial d (wordCopyStart X wj f1 N i.factorial ta cc j + x) =
      (wj j).get ⟨x, hx⟩) ∧
    (∀ x (hx : x < wep.length), uL X i.factorial d x = wep.get ⟨x, hx⟩) ∧
    (∀ j j', j ≠ j' → ∀ y, streamBlockStart X i.factorial ta j ≤ y → y < streamBlockStart X i.factorial ta j + (blkOf X wj f1 f2 N).length →
      streamBlockStart X i.factorial ta j' ≤ y → y < streamBlockStart X i.factorial ta j' + (blkOf X wj f1 f2 N).length → False) ∧
    (∀ j y, prj j (uL X i.factorial d y) = d ((aN X i.factorial j + y) % i.factorial)) ∧
    (∀ j x (hx : x < (blkOf X wj f1 f2 N).length),
      d ((aN X i.factorial j + (streamBlockStart X i.factorial ta j + x)) % i.factorial) = (blkOf X wj f1 f2 N).get ⟨x, hx⟩) ∧
    (∀ j j'', j'' ≠ j → wep.length ≤ rN X i.factorial j j'' ∧ rN X i.factorial j j'' + wep.length ≤ i.factorial) ∧
    (∀ j j'' x (hx : x < wep.length),
      d ((aN X i.factorial j + (rN X i.factorial j j'' + x)) % i.factorial) = prj j'' (wep.get ⟨x, hx⟩)) ∧
    (∀ j j'', j'' ≠ j → rN X i.factorial j j'' + wep.length ≤ streamBlockStart X i.factorial ta j ∨
      streamBlockStart X i.factorial ta j + (blkOf X wj f1 f2 N).length ≤ rN X i.factorial j j'') ∧
    (∀ j j' j'', j' ≠ j'' → ∀ y, rN X i.factorial j j' ≤ y → y < rN X i.factorial j j' + wep.length →
      rN X i.factorial j j'' ≤ y → y < rN X i.factorial j j'' + wep.length → False) ∧
    (∀ j j', j ≠ j' → ∀ j'' y, streamBlockStart X i.factorial ta j' ≤ y →
      y < streamBlockStart X i.factorial ta j' + (blkOf X wj f1 f2 N).length →
      rN X i.factorial j j'' ≤ y → y < rN X i.factorial j j'' + wep.length → False) ∧
    (∀ j y, wep.length ≤ y → y < i.factorial →
      ¬ (streamBlockStart X i.factorial ta j ≤ y ∧ y < streamBlockStart X i.factorial ta j + (blkOf X wj f1 f2 N).length) →
      (∀ j'', j'' ≠ j → ¬ (rN X i.factorial j j'' ≤ y ∧ y < rN X i.factorial j j'' + wep.length)) →
      InBackground (qq X) (d ((aN X i.factorial j + y) % i.factorial))) := by
  dsimp only [IsWordPattern] at hP
  obtain ⟨hn0, -, -, -, hdq, hper, -, hprj, hblkn, hpw, hpb, hbg, huw, hcp, hLn, hnw, hd0, hdb, hd3,
    hd4, hd5⟩ := hP
  set nn := i.factorial with hnn
  have hn : 0 < nn := Nat.factorial_pos i
  haveI : NeZero nn := ⟨hn.ne'⟩
  have hla : ∀ j, laN X nn j < nn := fun j => ZMod.val_lt (X.la j nn)
  set blk := blkOf X wj f1 f2 N with hblk
  set L := wep.length with hL
  have hb0 : 0 < blk.length := by
    have : 0 < f1.length := List.length_pos_of_ne_nil hf1
    simp only [hblk, blkOf, List.length_append]; omega
  have hL0 : 0 < L := List.length_pos_of_ne_nil hwep
  have hbjA : ∀ j, streamBlockStart X nn ta j = (ta + nn - aN X nn j % nn) % nn := fun j =>
    add_mod_eq_add_sub_sub_mod_mod ta (laN X nn j) nn (hla j)
  have hA1 : ∀ j, L ≤ streamBlockStart X nn ta j ∧ streamBlockStart X nn ta j + blk.length ≤ nn := by
    intro j
    refine ⟨?_, hnw j⟩
    by_contra h
    push Not at h
    have m1 : streamBlockStart X nn ta j ∈ arc nn 0 L :=
      Finset.mem_image.2 ⟨streamBlockStart X nn ta j, Finset.mem_range.2 h, by
        rw [Nat.zero_add]; unfold streamBlockStart; exact Nat.mod_mod _ _⟩
    have m2 : streamBlockStart X nn ta j ∈ arc nn (ta + (X.la j nn).val) blk.length :=
      Finset.mem_image.2 ⟨0, Finset.mem_range.2 hb0, by rw [Nat.add_zero]; rfl⟩
    exact Finset.disjoint_left.1 (hd0 j) m1 m2
  have hA2 : ∀ j, streamBlockStart X nn ta j + f1.length ≤ wordCopyStart X wj f1 N nn ta cc j ∧
      wordCopyStart X wj f1 N nn ta cc j + (wj j).length + f1.length ≤ streamBlockStart X nn ta j + blk.length := by
    intro j
    have hcj := (hcp j).1
    have hs := sum_lt X.J (fun j => (wj j).length) j
    have hlen : blk.length = f1.length + N * ∑ j : Fin X.J, (wj j).length + f2.length := by
      simp only [hblk, blkOf, List.length_append, len_mid]
    have h1 : cc j * (wj j).length + (wj j).length ≤ N * (wj j).length := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hcj
    have h2 : N * (∑ j' : Fin X.J, if j' < j then (wj j').length else 0) + N * (wj j).length ≤
        N * ∑ j : Fin X.J, (wj j).length := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hs
    unfold wordCopyStart offN
    constructor <;> omega
  have hA3 : ∀ j x (hx : x < (wj j).length), uL X nn d (wordCopyStart X wj f1 N nn ta cc j + x) =
      (wj j).get ⟨x, hx⟩ := by
    intro j x hx
    rw [← (hcp j).2 x hx, ← uL_mod_eq X nn d (wordCopyStart X wj f1 N nn ta cc j + x),
      ← uL_mod_eq X nn d (ta + (X.la j nn).val + _ + _ + x)]
    congr 1
    unfold wordCopyStart streamBlockStart laN offN
    exact Nat.ModEq.add_right _ (Nat.ModEq.add_right _ (Nat.ModEq.add_right _ (Nat.mod_modEq _ _)))
  have hR0 : ∀ st, (st + nn - 0 % nn) % nn = st % nn := by
    intro st; rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right]
  have hA4 : ∀ j j', j ≠ j' → ∀ y, streamBlockStart X nn ta j ≤ y → y < streamBlockStart X nn ta j + blk.length →
      streamBlockStart X nn ta j' ≤ y → y < streamBlockStart X nn ta j' + blk.length → False := by
    intro j j' hjj y h1 h2 h3 h4
    have := disjoint_intervals_of_disjoint_arcs 0 (ta + (X.la j nn).val) blk.length (ta + (X.la j' nn).val) blk.length nn hn
      (hdb j j' hjj) y
    rw [hR0, hR0] at this
    exact this h1 h2 h3 h4
  have hA5 : ∀ j y, prj j (uL X nn d y) = d ((aN X nn j + y) % nn) := by
    intro j y
    rw [hprj j y]
    congr 2
    have := hla j
    unfold aN laN at *
    omega
  have hA6 : ∀ j x (hx : x < blk.length), d ((aN X nn j + (streamBlockStart X nn ta j + x)) % nn) = blk.get ⟨x, hx⟩ := by
    intro j x hx
    rw [hbjA j, CyclicArcPositions.add_sub_mod_add_mod_eq_add_mod _ _ nn x hn]
    exact hpb x hx
  have hA7 : ∀ j j'', j'' ≠ j → L ≤ rN X nn j j'' ∧ rN X nn j j'' + L ≤ nn := by
    intro j j'' hne
    exact seg_rng (aN X nn j) (nn - laN X nn j'') L L nn hn hL0 hL0 hLn (hd3 j'' j hne)
  have hA8 : ∀ j j'' x (hx : x < L), d ((aN X nn j + (rN X nn j j'' + x)) % nn) = prj j'' (wep.get ⟨x, hx⟩) := by
    intro j j'' x hx
    unfold rN
    rw [CyclicArcPositions.add_sub_mod_add_mod_eq_add_mod _ _ nn x hn]
    exact hpw j'' x hx
  have hA9 : ∀ j j'', j'' ≠ j → rN X nn j j'' + L ≤ streamBlockStart X nn ta j ∨ streamBlockStart X nn ta j + blk.length ≤ rN X nn j j'' := by
    intro j j'' _
    have hdi := disjoint_intervals_of_disjoint_arcs (aN X nn j) (nn - laN X nn j'') L ta blk.length nn hn (hd4 j'')
    rw [← hbjA j] at hdi
    by_contra h
    push Not at h
    exact hdi (max (rN X nn j j'') (streamBlockStart X nn ta j)) (le_max_left _ _) (by unfold rN at h ⊢; omega)
      (le_max_right _ _) (by omega)
  have hA10 : ∀ j j' j'', j' ≠ j'' → ∀ y, rN X nn j j' ≤ y → y < rN X nn j j' + L →
      rN X nn j j'' ≤ y → y < rN X nn j j'' + L → False := by
    intro j j' j'' hne y h1 h2 h3 h4
    exact disjoint_intervals_of_disjoint_arcs (aN X nn j) (nn - laN X nn j') L (nn - laN X nn j'') L nn hn (hd3 j' j'' hne) y h1 h2 h3 h4
  have hA11 : ∀ j j', j ≠ j' → ∀ j'' y, streamBlockStart X nn ta j' ≤ y → y < streamBlockStart X nn ta j' + blk.length →
      rN X nn j j'' ≤ y → y < rN X nn j j'' + L → False := by
    intro j j' hjj j'' y h1 h2 h3 h4
    have hR : ((ta + (X.la j' nn).val + nn - (X.la j nn).val) + nn - aN X nn j % nn) % nn = streamBlockStart X nn ta j' :=
      add_sub_sub_mod_mod_eq_add_mod ta _ _ nn (hla j) (hla j')
    have m1 := mem_of_int (aN X nn j) (ta + (X.la j' nn).val + nn - (X.la j nn).val) blk.length nn y hn
      (by rw [hR]; exact h1) (by rw [hR]; exact h2)
    have m2 := mem_of_int (aN X nn j) (nn - laN X nn j'') L nn y hn h3 h4
    exact Finset.disjoint_left.1 (hd5 j j' hjj j'') m1 m2
  have hA12 : ∀ j y, L ≤ y → y < nn → ¬ (streamBlockStart X nn ta j ≤ y ∧ y < streamBlockStart X nn ta j + blk.length) →
      (∀ j'', j'' ≠ j → ¬ (rN X nn j j'' ≤ y ∧ y < rN X nn j j'' + L)) →
      InBackground (qq X) (d ((aN X nn j + y) % nn)) := by
    intro j y hLy hy hnb hns
    apply hbg _ (Nat.mod_lt _ hn)
    · intro j'' hm
      by_cases hjj : j'' = j
      · subst hjj
        have h0 := zero_pos (aN X nn j'') nn hn
        have := int_of_mem (aN X nn j'') (aN X nn j'') L nn y hn hy (by rw [h0]; omega) hm
        rw [h0] at this
        omega
      · exact hns j'' hjj (int_of_mem (aN X nn j) (nn - laN X nn j'') L nn y hn hy (hA7 j j'' hjj).2 hm)
    · intro hm
      have := int_of_mem (aN X nn j) ta blk.length nn y hn hy (by rw [← hbjA j]; exact (hA1 j).2) hm
      rw [← hbjA j] at this
      exact hnb this
  exact ⟨hn, hn0, hLn, hdq, hla, hA1, hA2, hA3, huw, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11, hA12⟩

end BlockPositionFacts
end G
end PadicSections
