import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T

section
variable {n : ℕ}

private theorem adjacentSwap_val₂ (i : Fin n) (k : Fin (n + 1)) :
    (adjacentSwap₃ i k).1 = if k.1 = i.1 then i.1 + 1 else if k.1 = i.1 + 1 then i.1 else k.1 := by
  simp only [adjacentSwap₃, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp

private theorem mul_swap_mul_swap (w : PermutationsOfStrands n) (i : Fin n) : w * adjacentSwap₃ i * adjacentSwap₃ i = w := by
  simp [adjacentSwap₃, mul_assoc]

private theorem swap_lt_swap_or_adjacent (i : Fin n) {a b : Fin (n + 1)} (h : a < b) :
    adjacentSwap₃ i a < adjacentSwap₃ i b ∨ (a = i.castSucc ∧ b = i.succ) := by
  simp only [Fin.lt_def, Fin.ext_iff, adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ] at *
  split_ifs <;> omega

private def IsDescentAt (w : PermutationsOfStrands n) (i : Fin n) : Prop := w i.succ < w i.castSucc

private theorem eq_one_or_exists_isDescentAt (w : PermutationsOfStrands n) : w = 1 ∨ ∃ i, IsDescentAt w i := by
  by_contra h
  rw [not_or, not_exists] at h
  apply h.1
  have hm : StrictMono w := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine lt_of_le_of_ne (not_lt.1 (h.2 i)) fun e => ?_
    exact (Fin.castSucc_lt_succ (i := i)).ne (w.injective e)
  ext k
  exact congrArg Fin.val (le_antisymm hm.apply_le hm.le_apply)

private theorem descent_induction (P : PermutationsOfStrands n → Prop)
    (h : ∀ w, (∀ i, IsDescentAt w i → P (w * adjacentSwap₃ i)) → P w) (w : PermutationsOfStrands n) : P w := by
  have wf : WellFounded (InvImage (· < ·)
      (fun w : PermutationsOfStrands n => (toLex (fun k => w k) : Lex (Fin (n + 1) → Fin (n + 1))))) :=
    InvImage.wf _ (Finite.wellFounded_of_trans_of_irrefl (α := Lex (Fin (n + 1) → Fin (n + 1))) (· < ·))
  induction w using wf.induction with
  | _ w ih =>
    refine h w fun i hi => ih _ ⟨i.castSucc, fun j hj => ?_, ?_⟩
    · show w (adjacentSwap₃ i j) = w j
      congr 1
      simp only [Fin.lt_def, Fin.ext_iff, adjacentSwap_val₂, Fin.val_castSucc] at *
      split_ifs <;> omega
    · show w (adjacentSwap₃ i i.castSucc) < w i.castSucc
      simpa [adjacentSwap₃, IsDescentAt] using hi

private theorem sw_braid_relation_of_adjacent {i j : Fin n} (h : i.1 + 1 = j.1) :
    adjacentSwap₃ i * adjacentSwap₃ j * adjacentSwap₃ i = adjacentSwap₃ j * adjacentSwap₃ i * adjacentSwap₃ j := by
  have e : j.castSucc = i.succ := Fin.ext h.symm
  have n1 : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  have n2 : i.castSucc ≠ j.succ := by simp [Fin.ext_iff]; omega
  have n3 : j.succ ≠ i.succ := by simp [Fin.ext_iff]; omega
  simp only [adjacentSwap₃, e]
  rw [Equiv.swap_mul_swap_mul_swap n1 n2, Equiv.swap_comm i.castSucc, Equiv.swap_comm _ j.succ,
    Equiv.swap_mul_swap_mul_swap n3 n2.symm, Equiv.swap_comm]

private theorem red_sw_sw_of_ne {i j : Fin n} (h : i.1 ≠ j.1) : Red (adjacentSwap₃ i) (adjacentSwap₃ j) := by
  intro a b hab hl
  rcases swap_lt_swap_or_adjacent j hab with l | ⟨rfl, rfl⟩
  · exact (lt_asymm l hl).elim
  · simp only [Fin.lt_def, adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

private theorem red_sw_mul_sw_of_adjacent {i j : Fin n} (h : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    Red (adjacentSwap₃ i * adjacentSwap₃ j) (adjacentSwap₃ i) := by
  intro a b hab hl
  rcases swap_lt_swap_or_adjacent i hab with l | ⟨rfl, rfl⟩
  · exact (lt_asymm l hl).elim
  · have e1 : adjacentSwap₃ i i.succ = i.castSucc := by simp [adjacentSwap₃]
    have e2 : adjacentSwap₃ i i.castSucc = i.succ := by simp [adjacentSwap₃]
    rw [e1, e2]
    simp only [Fin.lt_def, Equiv.Perm.mul_apply, adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

end

theorem positive_braid_unique_of (hPos : Pos) (braidPermutation₂ : BraidPermutationStatement) :
    PosU := by
  intro n H _ q hq
  have hr : ∀ r ∈ artinBraidRelations n, FreeGroup.lift (fun i => q (adjacentSwap₃ i)) r = 1 := by
    rintro r ⟨i, j, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      rw [← hq _ _ (red_sw_sw_of_ne (by omega)), ← hq _ _ (red_sw_sw_of_ne (by omega)), ← hq _ _ (red_sw_mul_sw_of_adjacent (Or.inl h)),
        ← hq _ _ (red_sw_mul_sw_of_adjacent (Or.inr h)), sw_braid_relation_of_adjacent h]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      rw [← hq _ _ (red_sw_sw_of_ne (by omega)), ← hq _ _ (red_sw_sw_of_ne (by omega))]
      congr 1; ext k
      simp only [Equiv.Perm.mul_apply, adjacentSwap_val₂]; split_ifs <;> omega
  have hp := (hPos n).1
  refine ⟨PresentedGroup.toGroup hr, fun u => ?_⟩
  induction u using descent_induction with
  | _ u ih =>
    rcases eq_one_or_exists_isDescentAt u with rfl | ⟨i, hi⟩
    · have := hp.2 1 1 fun _ _ _ h => h
      have h2 := hq 1 1 fun _ _ _ h => h
      rw [mul_one, left_eq_mul] at this h2
      rw [this, map_one, h2]
    have hR : Red (u * adjacentSwap₃ i) (adjacentSwap₃ i) := fun a b hab h => by
      rcases swap_lt_swap_or_adjacent i hab with l | ⟨rfl, rfl⟩
      · exact (lt_asymm l h).elim
      · simpa [adjacentSwap₃, IsDescentAt] using hi
    have := hp.2 _ _ hR
    have h2 := hq _ _ hR
    rw [mul_swap_mul_swap] at this h2
    rw [this, map_mul, ih i hi, hp.1, PresentedGroup.toGroup.of, ← h2]

end PadicSections.GrothendieckTeichmullerTheory.T
