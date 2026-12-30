import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Multiplicative Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
theorem leaf_classes_agree_at_next_layer (tw : StepOffLeaf) {n l : ℕ} {P D : Type} [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D] {S : CuspidalExtension.ProPSurfaceGroup p 0 (n + 3) P} (H : AbsoluteGenusZero.AllLayersGenusZero S)
    (Y Y' : LeafData₃ S (l + 3) D) {N : Subgroup P} (aN : Y.LeafInLayer N) (aN' : Y'.LeafInLayer N) (h0 : Y'.a 0 = Y.a 0) (cl : ∀ j, AbsoluteGenusZero.SameCuspClass N (Y.a j) (Y'.a j)) {c o : AbsoluteGenusZero.Cusp₂ S} (co : ¬ AbsoluteGenusZero.SameCuspClass N c o)
    (oc : Y.IsLeafCusp N c) (oo : Y.IsLeafCusp N o) (nj : Y.IsCuspLike (AbsoluteGenusZero.sb N c o 1) (Y'.i (Y'.T.c Y'.z (ofAdd 1)))) (j : Fin (l + 3)) : AbsoluteGenusZero.SameCuspClass (AbsoluteGenusZero.sb N c o 1) (Y.a j) (Y'.a j) := by
  have le : AbsoluteGenusZero.sb N c o 1 ≤ N := AbsoluteGenusZero.coveringSubgroup_le 1
  have oc' : Y'.IsLeafCusp N c := fun j x => oc j (x.trans (cl j).symm)
  have oo' : Y'.IsLeafCusp N o := fun j x => oo j (x.trans (cl j).symm)
  have bN' : Y'.LeafInLayer (AbsoluteGenusZero.sb N c o 1) := (tw p n P S (l + 1) D Y' N aN').1 c o co oc' oo'
  generalize AbsoluteGenusZero.sb N c o 1 = M at *
  have k := (H M bN'.1).2.1
  generalize hy : Y'.i (Y'.T.c Y'.z (ofAdd 1)) = y at *
  have key : ∀ d j, Y'.u.1 * AbsoluteGenusZero.ps M (Y.a j) d y = (∑ i, if AbsoluteGenusZero.SameCuspClass M (Y'.a i) d then (1 : ℤ_[p]) else 0) - if AbsoluteGenusZero.SameCuspClass M (Y.a j) (Y'.a j) then 1 else 0 := fun d j => by
    have q := (tw p n P S (l + 1) D Y' M bN').2 _ _ (k.ps (Y.a j) d)
    have ln := character_linear_on_padicLine (k.ps (Y.a j) d) (Y'.i.comp (Y'.T.c Y'.z)) (fun t => bN'.2.1 _) Y'.u.1
    have s : ∑ i, (if AbsoluteGenusZero.SameCuspClass M (Y'.a i) (Y.a j) then (1 : ℤ_[p]) else 0) = if AbsoluteGenusZero.SameCuspClass M (Y.a j) (Y'.a j) then 1 else 0 := by
      rw [Finset.sum_eq_single j (fun i _ ne => if_neg fun x => ne (aN.2.2.2.1 i j ((cl i).trans (x.mono le)))) (fun x => absurd (Finset.mem_univ j) x)]
      exact if_congr ⟨AbsoluteGenusZero.SameCuspClass.symm, AbsoluteGenusZero.SameCuspClass.symm⟩ rfl rfl
    have e : Y'.u.1 * AbsoluteGenusZero.ps M (Y.a j) d y = -∑ i, AbsoluteGenusZero.dv M (Y.a j) d (Y'.a i) := hy ▸ ln.symm.trans q
    rw [e]
    simp only [AbsoluteGenusZero.dv, Finset.sum_sub_distrib, s]
    ring
  have J0 : AbsoluteGenusZero.SameCuspClass M (Y.a 0) (Y'.a 0) := by rw [h0]; exact .rfl
  by_contra nJ
  by_cases A : ∃ j2, j2 ≠ 0 ∧ AbsoluteGenusZero.SameCuspClass M (Y.a j2) (Y'.a j2)
  · obtain ⟨j2, n2, J2⟩ := A
    have z : ∑ i, (if AbsoluteGenusZero.SameCuspClass M (Y'.a i) c then (1 : ℤ_[p]) else 0) = 0 := Finset.sum_eq_zero fun i _ => if_neg fun x => oc' i (x.symm.mono le)
    have v0 := key c 0
    have vj := key c j
    have v2 := key c j2
    rw [z, if_pos J0] at v0
    rw [z, if_neg nJ] at vj
    rw [z, if_pos J2] at v2
    rcases nj c (fun j => AbsoluteGenusZero.ps M (Y.a j) c y) (fun j x => oc j (x.mono le)) (fun _ => rfl) ⟨0, isUnit_iff_exists_inv.2 ⟨-Y'.u.1, by linear_combination -v0⟩⟩ with e | ⟨j0, e⟩
    · have e1 : AbsoluteGenusZero.ps M (Y.a j) c y = AbsoluteGenusZero.ps M (Y.a 0) c y := e j 0
      exact one_ne_zero (α := ℤ_[p]) (by linear_combination v0 - vj + Y'.u.1 * e1)
    · by_cases x : j0 = 0
      · have e1 : AbsoluteGenusZero.ps M (Y.a j2) c y = 0 := e j2 (x ▸ n2)
        exact one_ne_zero (α := ℤ_[p]) (by linear_combination v2 - Y'.u.1 * e1)
      · have e1 : AbsoluteGenusZero.ps M (Y.a 0) c y = 0 := e 0 (Ne.symm x)
        exact one_ne_zero (α := ℤ_[p]) (by linear_combination v0 - Y'.u.1 * e1)
  · simp only [not_exists, not_and] at A
    obtain ⟨i1, i2, n1, n2, n12⟩ : ∃ i1 i2 : Fin (l + 3), i1 ≠ 0 ∧ i2 ≠ 0 ∧ i2 ≠ i1 :=
      ⟨⟨1, by omega⟩, ⟨2, by omega⟩, fun e => absurd (congrArg Fin.val e) (by simp), fun e => absurd (congrArg Fin.val e) (by simp), fun e => absurd (congrArg Fin.val e) (by simp)⟩
    have z : ∑ i, (if AbsoluteGenusZero.SameCuspClass M (Y'.a i) (Y'.a i1) then (1 : ℤ_[p]) else 0) = 1 := by
      rw [Finset.sum_eq_single i1 (fun i _ ne => if_neg fun x => ne (bN'.2.2.2.1 i i1 x)) (fun x => absurd (Finset.mem_univ i1) x), if_pos .rfl]
    have f : Y.IsLeafCusp M (Y'.a i1) := fun j x => by
      have := aN.2.2.2.1 i1 j ((cl i1).trans (x.mono le))
      subst this
      exact A i1 n1 x.symm
    have v0 := key (Y'.a i1) 0
    have v1 := key (Y'.a i1) i1
    have v2 := key (Y'.a i1) i2
    rw [z, if_pos J0] at v0
    rw [z, if_neg (A i1 n1)] at v1
    rw [z, if_neg (A i2 n2)] at v2
    rcases nj (Y'.a i1) (fun j => AbsoluteGenusZero.ps M (Y.a j) (Y'.a i1) y) f (fun _ => rfl) ⟨i1, isUnit_iff_exists_inv.2 ⟨Y'.u.1, by linear_combination v1⟩⟩ with e | ⟨j0, e⟩
    · have e1 : AbsoluteGenusZero.ps M (Y.a 0) (Y'.a i1) y = AbsoluteGenusZero.ps M (Y.a i1) (Y'.a i1) y := e 0 i1
      exact one_ne_zero (α := ℤ_[p]) (by linear_combination v0 - v1 - Y'.u.1 * e1)
    · by_cases x : j0 = i1
      · have e1 : AbsoluteGenusZero.ps M (Y.a i2) (Y'.a i1) y = 0 := e i2 (x ▸ n12)
        exact one_ne_zero (α := ℤ_[p]) (by linear_combination Y'.u.1 * e1 - v2)
      · have e1 : AbsoluteGenusZero.ps M (Y.a i1) (Y'.a i1) y = 0 := e i1 (Ne.symm x)
        exact one_ne_zero (α := ℤ_[p]) (by linear_combination Y'.u.1 * e1 - v1)
end ProPGrothendieck.MotivicMarkedExtensions
