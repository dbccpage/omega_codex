import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.Statement

noncomputable section

namespace PadicSections
namespace G
namespace ArcCopyPositions

open Finset KummerReductionSourceData PadicSections.G.DigitBackgroundSet

variable {K : Type} [Field K]

private lemma mem_arc_of {n st len y : ℕ} (hy : y < len) : (st + y) % n ∈ arc n st len := by
  unfold arc
  exact mem_image.mpr ⟨y, mem_range.mpr hy, rfl⟩

private lemma copy_lt {l N c x : ℕ} (hc : c < N) (hx : x < l) : c * l + x < N * l := by
  have h1 : (c + 1) * l ≤ N * l := Nat.mul_le_mul_right _ hc
  have h2 : (c + 1) * l = c * l + l := Nat.succ_mul c l
  omega

private lemma la_val_lt (X : Src K) (j : Fin X.J) {n : ℕ} (hn : 0 < n) : (X.la j n).val < n := by
  have : NeZero n := ⟨by omega⟩
  exact ZMod.val_lt _

private lemma rw_pos (a b y n : ℕ) (hb : b < n) : (a + y + n - b) % n = (a + n - b + y) % n := by
  congr 1
  omega

theorem rhoOff_holds : CopyPositionConditions.RhoOff (K := K) := by
  intro X L B n ta hn hP j o l N hB c x j' hj'
  obtain ⟨-, -, -, -, -, -, -, h8, h9, -⟩ := hP
  have hy : o + (c : ℕ) * l + (x : ℕ) < B := by
    have := copy_lt c.isLt x.isLt
    omega
  have hlt := la_val_lt X j' hn
  have heq : (ta + (X.la j n).val + o + (c : ℕ) * l + (x : ℕ) + n - (X.la j' n).val) % n =
      (ta + (X.la j n).val + n - (X.la j' n).val + (o + (c : ℕ) * l + (x : ℕ))) % n := by
    congr 1
    omega
  rw [heq]
  have hm := mem_arc_of (n := n) (st := ta + (X.la j n).val + n - (X.la j' n).val) hy
  refine ⟨fun j'' hmem => ?_, fun hmem => ?_⟩
  · exact Finset.disjoint_left.mp (h8 j' j hj' j'') hm hmem
  · exact Finset.disjoint_left.mp (h9 j' j hj') hm hmem

theorem rhoInj_holds : CopyPositionConditions.RhoInj (K := K) := by
  intro X L B n ta hn hP j o l N hB c1 c2 x1 x2 j1 j2 hj1 hj2 hE
  obtain ⟨-, hBn, -, -, -, -, -, -, -, h10⟩ := hP
  have hy1 : o + (c1 : ℕ) * l + (x1 : ℕ) < B := by
    have := copy_lt c1.isLt x1.isLt
    omega
  have hy2 : o + (c2 : ℕ) * l + (x2 : ℕ) < B := by
    have := copy_lt c2.isLt x2.isLt
    omega
  have hl1 := la_val_lt X j1 hn
  have hl2 := la_val_lt X j2 hn
  have e1 : (ta + (X.la j n).val + o + (c1 : ℕ) * l + (x1 : ℕ) + n - (X.la j1 n).val) % n =
      (ta + (X.la j n).val + n - (X.la j1 n).val + (o + (c1 : ℕ) * l + (x1 : ℕ))) % n := by
    congr 1
    omega
  have e2 : (ta + (X.la j n).val + o + (c2 : ℕ) * l + (x2 : ℕ) + n - (X.la j2 n).val) % n =
      (ta + (X.la j n).val + n - (X.la j2 n).val + (o + (c2 : ℕ) * l + (x2 : ℕ))) % n := by
    congr 1
    omega
  rw [e1, e2] at hE
  have hj : j1 = j2 := by
    by_contra hne
    have m1 := mem_arc_of (n := n) (st := ta + (X.la j n).val + n - (X.la j1 n).val) hy1
    have m2 := mem_arc_of (n := n) (st := ta + (X.la j n).val + n - (X.la j2 n).val) hy2
    rw [hE] at m1
    exact Finset.disjoint_left.mp (h10 j j1 j2 hj1 hj2 hne) m1 m2
  subst hj
  have hmod : o + (c1 : ℕ) * l + (x1 : ℕ) ≡ o + (c2 : ℕ) * l + (x2 : ℕ) [MOD n] :=
    Nat.ModEq.add_left_cancel' _ hE
  have hyeq : o + (c1 : ℕ) * l + (x1 : ℕ) = o + (c2 : ℕ) * l + (x2 : ℕ) := by
    have := Nat.ModEq.eq_of_lt_of_lt hmod (by omega) (by omega)
    exact this
  have hs : (c1 : ℕ) * l + (x1 : ℕ) = (c2 : ℕ) * l + (x2 : ℕ) := by omega
  have hlpos : 0 < l := by have := x1.isLt; omega
  have hx : (x1 : ℕ) = (x2 : ℕ) := by
    have hs' : (x1 : ℕ) + (c1 : ℕ) * l = (x2 : ℕ) + (c2 : ℕ) * l := by omega
    have a := congrArg (· % l) hs'
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x1.isLt, Nat.mod_eq_of_lt x2.isLt] at a
    exact a
  have hc : (c1 : ℕ) = (c2 : ℕ) := by
    rw [hx] at hs
    have : (c1 : ℕ) * l = (c2 : ℕ) * l := by omega
    exact Nat.eq_of_mul_eq_mul_right hlpos this
  exact ⟨Fin.ext hc, Fin.ext hx, rfl⟩

theorem copiesEndInBlock_holds : CopyPositionConditions.CopiesEndInBlock (K := K) := by
  intro X wj f1 f2 N j
  simp only [offOf, blkOf, List.length_append, List.length_flatMap, List.length_flatten,
    List.map_replicate, List.sum_replicate, List.length_map, smul_eq_mul]
  rw [← List.ofFn_eq_map, List.sum_ofFn, ← Finset.mul_sum]
  have key : (∑ j' : Fin X.J, if j' < j then (wj j').length else 0) + (wj j).length ≤
      ∑ j' : Fin X.J, (wj j').length := by
    have hsplit := Finset.sum_ite (s := (univ : Finset (Fin X.J))) (p := fun j' => j' < j)
      (f := fun j' => (wj j').length) (g := fun _ => 0)
    have hsplit2 := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin X.J)) (fun j' => j' < j)
      (fun j' => (wj j').length)
    have hone : (wj j).length ≤ ∑ j' ∈ univ.filter (fun j' => ¬ j' < j), (wj j').length :=
      Finset.single_le_sum (f := fun j' => (wj j').length) (fun _ _ => Nat.zero_le _)
        (by simp)
    simp only [Finset.sum_const_zero, add_zero] at hsplit
    rw [hsplit]
    omega
  have := Nat.mul_le_mul_left N key
  rw [Nat.mul_add] at this
  omega

end ArcCopyPositions
end G
end PadicSections
