import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.Statement
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.Stages

namespace PadicSections
namespace G
namespace BackAndForthProof

open Classical

noncomputable section

variable {X X' : Type} [Infinite X] [Infinite X']

def z (d : D X X') (n : ℕ) : X := (st d (n + 1)).l[n]'(by rw [len]; omega)

lemma pre_eq (d : D X X') (n : ℕ) : BackAndForthStatement.pre (z d) n = (st d n).l := by
  apply List.ext_getElem
  · simp [BackAndForthStatement.pre, len]
  · intro i h1 h2
    simp only [BackAndForthStatement.pre, List.getElem_ofFn, z]
    exact (pfx d (show i + 1 ≤ n by rw [len] at h2; omega)).getElem _

lemma inj (d : D X X') : Function.Injective (z d) := by
  intro i j h
  have hi : z d i = (st d (i + j + 1)).l[i]'(by rw [len]; omega) :=
    (pfx d (show i + 1 ≤ i + j + 1 by omega)).getElem _
  have hj : z d j = (st d (i + j + 1)).l[j]'(by rw [len]; omega) :=
    (pfx d (show j + 1 ≤ i + j + 1 by omega)).getElem _
  rw [hi, hj] at h
  exact (st d (i + j + 1)).hn.getElem_inj_iff.1 h

lemma mem_range (d : D X X') (k : ℕ) {y : X} (h : y ∈ (st d k).l) : y ∈ Set.range (z d) := by
  rw [← pre_eq] at h
  obtain ⟨i, rfl⟩ := (List.mem_ofFn).1 h
  exact ⟨i, rfl⟩

lemma img (d : D X X') (a : ℕ) : (Finset.range a).image (z d) = (st d a).l.toFinset := by
  rw [← pre_eq]; ext y; simp [BackAndForthStatement.pre, List.mem_ofFn, Fin.exists_iff]

lemma closure_image_range_subset_range (d : D X X') (a : ℕ) : d.cl ((Finset.range a).image (z d)) ⊆ Set.range (z d) := by
  intro y hy
  rw [img] at hy
  obtain ⟨c, hc⟩ := exists_closureEnumeration_eq_some d.cl d.hcl _ y hy
  obtain ⟨k, hkdef⟩ : ∃ k, k = 2 * Nat.pair a c  := ⟨_, rfl⟩
  have hk : k % 2 = 0 := by omega
  have hk2 : k / 2 = Nat.pair a c := by omega
  have htake : (st d k).l.take a = (st d a).l := by
    have := List.prefix_iff_eq_take.1 (pfx d (show a ≤ k by have := Nat.left_le_pair a c; omega))
    rw [len] at this; exact this.symm
  have hstep : (st d (k + 1)).l = (st d k).l ++ [pick (st d k).l (some y)] := by
    show (stage d k (st d k)).l = _
    unfold stage
    rw [if_pos hk]
    show (st d k).l ++ [pick (st d k).l (closureEnumeration d.cl d.hcl ((st d k).l.take (k / 2).unpair.1).toFinset (k / 2).unpair.2)] = _
    rw [hk2, Nat.unpair_pair]
    dsimp only
    rw [htake, hc]
  by_cases hm : y ∈ (st d k).l
  · exact mem_range d k hm
  · apply mem_range d (k + 1)
    rw [hstep, pick_some _ _ hm]; simp

def z' (d : D X X') (n : ℕ) : X' := (st d (n + 1)).l'[n]'(by rw [len']; omega)

lemma pre_eq' (d : D X X') (n : ℕ) : BackAndForthStatement.pre (z' d) n = (st d n).l' := by
  apply List.ext_getElem
  · simp [BackAndForthStatement.pre, len']
  · intro i h1 h2
    simp only [BackAndForthStatement.pre, List.getElem_ofFn, z']
    exact (stage_right_prefix_of_le d (show i + 1 ≤ n by rw [len'] at h2; omega)).getElem _

lemma inj' (d : D X X') : Function.Injective (z' d) := by
  intro i j h
  have hi : z' d i = (st d (i + j + 1)).l'[i]'(by rw [len']; omega) :=
    (stage_right_prefix_of_le d (show i + 1 ≤ i + j + 1 by omega)).getElem _
  have hj : z' d j = (st d (i + j + 1)).l'[j]'(by rw [len']; omega) :=
    (stage_right_prefix_of_le d (show j + 1 ≤ i + j + 1 by omega)).getElem _
  rw [hi, hj] at h
  exact (st d (i + j + 1)).hn'.getElem_inj_iff.1 h

lemma mem_range' (d : D X X') (k : ℕ) {y : X'} (h : y ∈ (st d k).l') : y ∈ Set.range (z' d) := by
  rw [← pre_eq'] at h
  obtain ⟨i, rfl⟩ := (List.mem_ofFn).1 h
  exact ⟨i, rfl⟩

lemma img' (d : D X X') (a : ℕ) : (Finset.range a).image (z' d) = (st d a).l'.toFinset := by
  rw [← pre_eq']; ext y; simp [BackAndForthStatement.pre, List.mem_ofFn, Fin.exists_iff]

lemma clos' (d : D X X') (a : ℕ) : d.cl' ((Finset.range a).image (z' d)) ⊆ Set.range (z' d) := by
  intro y hy
  rw [img'] at hy
  obtain ⟨c, hc⟩ := exists_closureEnumeration_eq_some d.cl' d.countableClosureRight _ y hy
  obtain ⟨k, hkdef⟩ : ∃ k, k = 2 * Nat.pair a c + 1 := ⟨_, rfl⟩
  have hk : k % 2 = 1 := by omega
  have hk2 : k / 2 = Nat.pair a c := by omega
  have htake : (st d k).l'.take a = (st d a).l' := by
    have := List.prefix_iff_eq_take.1 (stage_right_prefix_of_le d (show a ≤ k by have := Nat.left_le_pair a c; omega))
    rw [len'] at this; exact this.symm
  have hstep : (st d (k + 1)).l' = (st d k).l' ++ [pick (st d k).l' (some y)] := by
    show (stage d k (st d k)).l' = _
    unfold stage
    rw [if_neg (by omega)]
    show (st d k).l' ++ [pick (st d k).l' (closureEnumeration d.cl' d.countableClosureRight ((st d k).l'.take (k / 2).unpair.1).toFinset (k / 2).unpair.2)] = _
    rw [hk2, Nat.unpair_pair]
    dsimp only
    rw [htake, hc]
  by_cases hm : y ∈ (st d k).l'
  · exact mem_range' d k hm
  · apply mem_range' d (k + 1)
    rw [hstep, pick_some _ _ hm]; simp

end

theorem backAndForth_holds : PadicSections.G.BackAndForthStatement.Stmt := by
  intro X X' _ _ cl cl' hcl hcl' R h0 fo ba
  let d : D X X' := ⟨cl, cl', hcl, hcl', R, h0, fo, ba⟩
  refine ⟨z d, z' d, inj d, inj' d, fun n => ?_, closure_image_range_subset_range d, clos' d⟩
  rw [pre_eq, pre_eq']
  exact (st d n).hR

end BackAndForthProof
end G
end PadicSections
