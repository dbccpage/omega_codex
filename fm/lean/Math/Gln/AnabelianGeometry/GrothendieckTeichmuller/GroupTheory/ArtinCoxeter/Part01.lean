import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.BraidRelations.Kernel

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

theorem exists_braid_action_swapping_adjacent (p : T.BraidPermutationStatement) (e : T.ErasingStatement) (n : ℕ) {K : Type} [Group K] (v : Br n →* K) :
    ∃ A : Br (n + 1) →* Equiv.Perm (Fin (n + 2) × K),
      (∀ i < n, ∀ x, A (sd _ i) (Fin.last _, x) = (Fin.last _, v (sd n i) * x)) ∧
      (∀ i : Fin (n + 1), ∀ x, A (sd _ i) (i.castSucc, x) = (i.succ, x)) ∧
      (∀ i : Fin (n + 1), ∀ x, A (sd _ i) (i.succ, x) = (i.castSucc, x)) := by
  obtain ⟨h1, h2⟩ := (e n).1
  have h0 : ∀ k, T.er n 1 k = 1 := fun k => by
    have := h1 1 1 k
    simpa using this
  let F : Br (n + 1) →* Function.End (Fin (n + 2) × K) :=
    { toFun := fun g y => (T.braidPermutation _ g y.1, v (T.er n g y.1) * y.2)
      map_one' := by
        funext y
        rw [h0, map_one, map_one, one_mul]; rfl
      map_mul' := fun g h => by
        funext y
        rw [h1, map_mul, map_mul, mul_assoc]; rfl }
  have hF : ∀ g k x, F.toHomPerm g (k, x) = (T.braidPermutation _ g k, v (T.er n g k) * x) := fun _ _ _ => rfl
  have hs : ∀ i : Fin (n + 1), sd (n + 1) i = PresentedGroup.of i := fun i => dif_pos i.2
  refine ⟨F.toHomPerm, fun i hi x => ?_, fun i x => ?_, fun i x => ?_⟩
  · have := hs ⟨i, by omega⟩
    simp only at this
    rw [this, hF, p, h2, if_neg (by simp; omega), if_pos (by simp; omega), T.adjacentSwap₃,
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
    rfl
  · rw [hs, hF, p, h2, if_neg (by simp), if_neg (by simp), T.adjacentSwap₃]
    simp
  · rw [hs, hF, p, h2, if_neg (by simp), if_neg (by simp), T.adjacentSwap₃]
    simp

theorem braid_action_om_eq_one (w : W1) (n : ℕ) {K : Type} [Group K] (v : Br n →* K)
    (hv : v (om (sd n) (n + 1)) = 1) (A : Br (n + 1) →* Equiv.Perm (Fin (n + 2) × K))
    (a1 : ∀ i < n, ∀ x, A (sd _ i) (Fin.last _, x) = (Fin.last _, v (sd n i) * x))
    (a2 : ∀ i : Fin (n + 1), ∀ x, A (sd _ i) (i.castSucc, x) = (i.succ, x))
    (a3 : ∀ i : Fin (n + 1), ∀ x, A (sd _ i) (i.succ, x) = (i.castSucc, x)) :
    A (om (sd (n + 1)) (n + 1 + 1)) = 1 := by
  have b1 : ∀ j : Fin (n + 2), ∀ x, A (yy (sd _) j) (j, x) = (j, x) := fun j x => by
    induction j using Fin.induction with
    | zero => simp [yy]
    | succ j ih =>
      rw [Fin.val_castSucc] at ih
      rw [Fin.val_succ, yy, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, a3, ih, a2]
  have b2 : ∀ j ≤ n, ∀ x, A (yy (sd _) j) (Fin.last _, x) = (Fin.last _, v (yy (sd n) j) * x) := by
    intro j
    induction j with
    | zero => simp [yy]
    | succ j ih =>
      intro hj x
      simp only [yy, map_mul, Equiv.Perm.mul_apply, a1 j hj, ih (by omega), mul_assoc]
  have b3 : ∀ j ≤ n + 1, ∀ x,
      A (om (sd _) j) (Fin.last _, x) = (Fin.last _, v (om (sd n) j) * x) := by
    intro j
    induction j with
    | zero => simp [om]
    | succ j ih =>
      intro hj x
      simp only [om, map_mul, Equiv.Perm.mul_apply, b2 j (by omega), ih (by omega), mul_assoc]
  refine Equiv.ext fun ⟨k, x⟩ => ?_
  rw [Equiv.Perm.one_apply]
  induction k using Fin.reverseInduction with
  | last =>
    have := b1 (Fin.last _) x
    rw [Fin.val_last] at this
    rw [om, map_mul, Equiv.Perm.mul_apply, this, b3 _ le_rfl, hv, one_mul]
  | cast i ih =>
    have c := ((w _ (n + 1) _ (BT_sd _)).2.2.2.1 i.1 (n + 1 + 1) (by omega) le_rfl).map A
    rw [← a3, ← Equiv.Perm.mul_apply, ← c.eq, Equiv.Perm.mul_apply, ih]

theorem groupUniquenessImplication_holds : TeichmullerAuxImplicationB := by
  intro w p e n h hh
  refine sep fun K _ _ _ _ u => ?_
  let v : Br n →* K := u.toMonoidHom.comp (Hat.of.comp (QuotientGroup.mk' _))
  have hq : ∀ m i, sq m i = Hat.of (QuotientGroup.mk' _ (sd m i)) := fun m i => Hat.lift_of _ _
  have hv : v (om (sd n) (n + 1)) = 1 := by
    have : QuotientGroup.mk' (Subgroup.normalClosure {om (sd n) (n + 1)})
        (om (sd n) (n + 1)) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
    simp only [v, MonoidHom.comp_apply, this, map_one]
  obtain ⟨A, a1, a2, a3⟩ := exists_braid_action_swapping_adjacent p e n v
  have h0 := braid_action_om_eq_one w n v hv A a1 a2 a3
  letI : TopologicalSpace (Equiv.Perm (Fin (n + 2) × K)) := ⊥
  haveI : DiscreteTopology (Equiv.Perm (Fin (n + 2) × K)) := ⟨rfl⟩
  let r : BraidModFullTwist (n + 1) →* Equiv.Perm (Fin (n + 2) × K) := QuotientGroup.lift _ A
    (Subgroup.normalClosure_le_normal (N := A.ker) (by rintro _ rfl; exact h0))
  let B : ProfiniteBraidModFullTwist (n + 1) →ₜ* Equiv.Perm (Fin (n + 2) × K) := Hat.lift r
  have hB : ∀ i, B (sq _ i) = A (sd _ i) := fun i => by
    rw [hq]; exact Hat.lift_of _ _
  let S : Subgroup (ProfiniteBraidModFullTwist (n + 1) × ProfiniteBraidModFullTwist n) :=
    { carrier := {y | ∀ x, B y.1 (Fin.last _, x) = (Fin.last _, u y.2 * x)}
      one_mem' := fun x => by simp
      mul_mem' := fun {a b} ha hb x => by
        rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, Equiv.Perm.mul_apply, hb, ha, mul_assoc]
      inv_mem' := fun {a} ha x => by
        rw [Prod.fst_inv, Prod.snd_inv, map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, ha,
          mul_inv_cancel_left] }
  have c : IsClosed (S : Set (ProfiniteBraidModFullTwist (n + 1) × ProfiniteBraidModFullTwist n)) :=
    (isClosed_discrete {z : Equiv.Perm (Fin (n + 2) × K) × K |
      ∀ x, z.1 (Fin.last _, x) = (Fin.last _, z.2 * x)}).preimage
      (B.continuous.prodMap u.continuous)
  have hS : (1, h) ∈ S := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) c hh
    rintro _ (⟨i, hi, rfl⟩ | rfl) x
    · show B (sq _ i) _ = (_, u (sq n i) * x)
      rw [hB, a1 i hi, hq]; rfl
    · show B (sq _ n ^ 2) _ = (_, u 1 * x)
      have e2 := a2 (Fin.last n) x
      have e3 := a3 (Fin.last n) x
      rw [Fin.val_last, Fin.succ_last] at e2 e3
      rw [pow_two, map_mul, hB, Equiv.Perm.mul_apply, e3, e2, map_one, one_mul]
  have := hS 1
  simp only [map_one, Equiv.Perm.one_apply, mul_one, Prod.mk.injEq, true_and] at this
  rw [← this, map_one]

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
