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

private def IsDescent (w : PermutationsOfStrands n) (i : Fin n) : Prop := w i.succ < w i.castSucc

private theorem eq_one_or_exists_isDescentAt (w : PermutationsOfStrands n) : w = 1 ∨ ∃ i, IsDescent w i := by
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
    (h : ∀ w, (∀ i, IsDescent w i → P (w * adjacentSwap₃ i)) → P w) (w : PermutationsOfStrands n) : P w := by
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
      simpa [adjacentSwap₃, IsDescent] using hi

private inductive R : PermutationsOfStrands n → Br n → Prop
  | one : R 1 1
  | step (w g i) : IsDescent w i → R (w * adjacentSwap₃ i) g → R w (g * PresentedGroup.of i)

private theorem R_ex (w : PermutationsOfStrands n) : ∃ g, R w g := by
  induction w using descent_induction with
  | _ w ih =>
    rcases eq_one_or_exists_isDescentAt w with rfl | ⟨i, hi⟩
    · exact ⟨1, R.one⟩
    · obtain ⟨g, hg⟩ := ih i hi
      exact ⟨_, R.step _ _ _ hi hg⟩

private theorem not_Des_one (i : Fin n) : ¬ IsDescent (1 : PermutationsOfStrands n) i :=
  not_lt.2 (Fin.castSucc_lt_succ (i := i)).le

private theorem R_inv {w : PermutationsOfStrands n} {g : Br n} (h : R w g) : (w = 1 ∧ g = 1) ∨
    ∃ i g', IsDescent w i ∧ R (w * adjacentSwap₃ i) g' ∧ g = g' * PresentedGroup.of i := by
  cases h with
  | one => exact Or.inl ⟨rfl, rfl⟩
  | step _ g i h1 h2 => exact Or.inr ⟨i, g, h1, h2, rfl⟩

private theorem braid_relation_of_adjacent {i j : Fin n} (h : i.1 + 1 = j.1) :
    (PresentedGroup.of i * PresentedGroup.of j * PresentedGroup.of i : Br n) =
      PresentedGroup.of j * PresentedGroup.of i * PresentedGroup.of j := by
  simpa only [map_mul, PresentedGroup.of] using PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := artinBraidRelations n)
    (x := .of i * .of j * .of i)
    (y := .of j * .of i * .of j) ⟨i, j, Or.inl ⟨h, rfl⟩⟩

private theorem braid_of_comm_of_add_one_lt {i j : Fin n} (h : i.1 + 1 < j.1) :
    (PresentedGroup.of i * PresentedGroup.of j : Br n) =
      PresentedGroup.of j * PresentedGroup.of i := by
  simpa only [map_mul, PresentedGroup.of] using PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := artinBraidRelations n)
    (x := .of i * .of j)
    (y := .of j * .of i) ⟨i, j, Or.inr ⟨h, rfl⟩⟩

private theorem isDescentAt_mul_of_lt (w x : PermutationsOfStrands n) (i : Fin n) {a b : Fin (n + 1)} (h : w a < w b)
    (ha : (x i.succ).1 = a.1) (hb : (x i.castSucc).1 = b.1) : IsDescent (w * x) i := by
  unfold IsDescent
  rwa [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Fin.ext ha, Fin.ext hb]

private theorem sw_braid_relation_of_adjacent {i j : Fin n} (h : i.1 + 1 = j.1) :
    adjacentSwap₃ i * adjacentSwap₃ j * adjacentSwap₃ i = adjacentSwap₃ j * adjacentSwap₃ i * adjacentSwap₃ j := by
  have e : j.castSucc = i.succ := Fin.ext h.symm
  have n1 : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  have n2 : i.castSucc ≠ j.succ := by simp [Fin.ext_iff]; omega
  have n3 : j.succ ≠ i.succ := by simp [Fin.ext_iff]; omega
  simp only [adjacentSwap₃, e]
  rw [Equiv.swap_mul_swap_mul_swap n1 n2, Equiv.swap_comm i.castSucc, Equiv.swap_comm _ j.succ,
    Equiv.swap_mul_swap_mul_swap n3 n2.symm, Equiv.swap_comm]

private theorem R_two {w : PermutationsOfStrands n} {i j : Fin n} (hij : i < j) (hi : IsDescent w i) (hj : IsDescent w j) :
    ∃ g g', R (w * adjacentSwap₃ i) g ∧ R (w * adjacentSwap₃ j) g' ∧
      g * PresentedGroup.of i = g' * PresentedGroup.of j := by
  rw [Fin.lt_def] at hij
  by_cases h : i.1 + 1 = j.1
  · have e : j.castSucc = i.succ := Fin.ext h.symm
    have hk : w j.succ < w i.castSucc := lt_trans (by have := hj; rwa [IsDescent, e] at this) hi
    have hb : w * (adjacentSwap₃ i * adjacentSwap₃ j) * adjacentSwap₃ i = w * (adjacentSwap₃ j * adjacentSwap₃ i) * adjacentSwap₃ j := by
      rw [mul_assoc, mul_assoc w]; congr 1
      exact sw_braid_relation_of_adjacent h
    obtain ⟨g, hg⟩ := R_ex (w * (adjacentSwap₃ i * adjacentSwap₃ j) * adjacentSwap₃ i)
    have h1 := R.step _ _ _ (isDescentAt_mul_of_lt w _ i hj
      (by simp only [Equiv.Perm.mul_apply, adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)
      (by simp only [Equiv.Perm.mul_apply, adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)) hg
    have h2 := R.step _ _ _ (isDescentAt_mul_of_lt w _ j hi
      (by simp only [Equiv.Perm.mul_apply, adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)
      (by simp only [Equiv.Perm.mul_apply, adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)) (hb ▸ hg)
    rw [← mul_assoc] at h1 h2
    refine ⟨_, _, R.step _ _ _ (isDescentAt_mul_of_lt w _ j hk
      (by simp only [adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)
      (by simp only [adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)) h1,
      R.step _ _ _ (isDescentAt_mul_of_lt w _ i hk
      (by simp only [adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)
      (by simp only [adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)) h2, ?_⟩
    have := braid_relation_of_adjacent h
    simp only [mul_assoc] at this ⊢
    rw [this]
  · have hb : w * adjacentSwap₃ i * adjacentSwap₃ j = w * adjacentSwap₃ j * adjacentSwap₃ i := by
      rw [mul_assoc, mul_assoc w]; congr 1; ext k
      simp only [Equiv.Perm.mul_apply, adjacentSwap_val₂]; split_ifs <;> omega
    obtain ⟨g, hg⟩ := R_ex (w * adjacentSwap₃ i * adjacentSwap₃ j)
    refine ⟨_, _, R.step _ _ _ (isDescentAt_mul_of_lt w _ j hj
      (by simp only [adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)
      (by simp only [adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)) hg,
      R.step _ _ _ (isDescentAt_mul_of_lt w _ i hi
      (by simp only [adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)
      (by simp only [adjacentSwap_val₂, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)) (hb ▸ hg), ?_⟩
    rw [mul_assoc, mul_assoc, braid_of_comm_of_add_one_lt (i := i) (j := j) (by omega)]

private theorem R_uniq (w : PermutationsOfStrands n) : ∀ g g', R w g → R w g' → g = g' := by
  induction w using descent_induction with
  | _ w ih =>
    intro g g' h h'
    rcases R_inv h with ⟨rfl, rfl⟩ | ⟨i, a, hi, ha, rfl⟩
    · rcases R_inv h' with ⟨-, rfl⟩ | ⟨j, b, hj, -⟩
      · rfl
      · exact (not_Des_one j hj).elim
    rcases R_inv h' with ⟨rfl, -⟩ | ⟨j, b, hj, hb, rfl⟩
    · exact (not_Des_one i hi).elim
    rcases lt_trichotomy i j with l | rfl | l
    · obtain ⟨c, d, hc, hd, e⟩ := R_two l hi hj
      rw [ih i hi _ _ ha hc, ih j hj _ _ hb hd, e]
    · rw [ih i hi _ _ ha hb]
    · obtain ⟨c, d, hc, hd, e⟩ := R_two l hj hi
      rw [ih i hi _ _ ha hd, ih j hj _ _ hb hc, e]

private theorem ex_pos : ∃ q : PermutationsOfStrands n → Br n, IsPos q := by
  choose q hq using R_ex (n := n)
  have h1 : q 1 = 1 := R_uniq _ _ _ (hq 1) R.one
  have hs : ∀ w i, IsDescent w i → q w = q (w * adjacentSwap₃ i) * PresentedGroup.of i := fun w i h =>
    R_uniq _ _ _ (hq w) (R.step _ _ _ h (hq _))
  refine ⟨q, fun i => ?_, fun v u => ?_⟩
  · have e := mul_swap_mul_swap 1 i
    rw [one_mul] at e
    rw [hs _ i (by simp [IsDescent, adjacentSwap₃]), e, h1, one_mul]
  · induction u using descent_induction with
    | _ u ih =>
      intro hr
      rcases eq_one_or_exists_isDescentAt u with rfl | ⟨i, hi⟩
      · rw [mul_one, h1, mul_one]
      rw [hs (v * u) i (hr _ _ Fin.castSucc_lt_succ hi), hs u i hi, mul_assoc, ih i hi, mul_assoc]
      intro a b hab h
      rcases swap_lt_swap_or_adjacent i hab with l | ⟨rfl, rfl⟩
      · exact hr _ _ l h
      · exact (lt_asymm hi (by simpa [adjacentSwap₃] using h)).elim

end

theorem positive_braid_of_perm (braidPermutation₂ : BraidPermutationStatement) :
    Pos := by
  intro n
  have hp : IsPos (pos n) := Classical.epsilon_spec ex_pos
  refine ⟨hp, fun u => ?_⟩
  induction u using descent_induction with
  | _ u ih =>
    rcases eq_one_or_exists_isDescentAt u with rfl | ⟨i, hi⟩
    · have := hp.2 1 1 fun _ _ _ h => h
      rw [mul_one, left_eq_mul] at this
      rw [this, map_one]
    have := hp.2 (u * adjacentSwap₃ i) (adjacentSwap₃ i) fun a b hab h => by
      rcases swap_lt_swap_or_adjacent i hab with l | ⟨rfl, rfl⟩
      · exact (lt_asymm l h).elim
      · simpa [adjacentSwap₃, IsDescent] using hi
    rw [mul_swap_mul_swap] at this
    rw [this, map_mul, ih i hi, hp.1, braidPermutation₂, mul_swap_mul_swap]

end PadicSections.GrothendieckTeichmullerTheory.T
