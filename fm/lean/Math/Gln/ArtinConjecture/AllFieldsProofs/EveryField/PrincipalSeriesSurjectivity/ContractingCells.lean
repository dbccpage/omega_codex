import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesSurjectivity.BaseVector
import Gln.ArtinConjecture.AllFields.IwahoriLevel.SchwartzFramedFlags
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
open _root_.ArtinAllFields.Loc
open IwahoriSchwartzHecke (Contr)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F]
  {U : Subgroup Fˣ} {a : ι → Fˣ} {ε : ℝ}

theorem tame_units (hU : IsTame U) : IsTame (units F) :=
  ⟨hU.nontrivial, fun _ hu => hu, fun u hu => by
    have := IsUltrametricDist.norm_add_le_max ((u : F) - 1) 1
    have h2 := IsUltrametricDist.norm_add_le_max (1 - (u : F)) (u : F)
    rw [sub_add_cancel, norm_one] at this
    rw [sub_add_cancel, norm_one, norm_sub_rev] at h2
    exact (le_antisymm (this.trans (max_le hu.le le_rfl)) ((le_max_iff.1 h2).resolve_left hu.not_ge) : ‖(u : F)‖ = 1)⟩

theorem le_units (hU : IsTame U) : U ≤ units F := fun u hu => hU.norm_eq u hu

def Cell (a : ι → Fˣ) (x : GL ι F) : Prop := x ∈ iwahoriSubgroupWithDiagonal ι (units F) ∧ ∀ i j, j < i → ‖x.val i j‖ < ‖(a i : F) / a j‖

theorem Cell.mul (hU : IsTame U) (ha : Contr 1 a) {x y : GL ι F} (hx : Cell a x) (hy : Cell a y) : Cell a (x * y) := by
  refine ⟨mul_mem hx.1 hy.1, fun i j hij => ?_⟩
  have bx := ((mem_iwahori_iff₇ (tame_units hU)).1 hx.1).1
  have by' := ((mem_iwahori_iff₇ (tame_units hU)).1 hy.1).1
  rw [Units.val_mul, Matrix.mul_apply]
  obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty (t := (Finset.univ : Finset ι)) ⟨i, Finset.mem_univ i⟩
    fun k => x.val i k * y.val k j
  refine hk.trans_lt ?_
  rw [norm_mul]
  have mul : ∀ l, ‖(a i : F) / a j‖ = ‖(a i : F) / a l‖ * ‖(a l : F) / a j‖ := fun l => by
    rw [← norm_mul]; congr 1; field_simp
  rcases lt_or_ge j k with h | h
  · rcases lt_or_ge k i with h' | h'
    · rw [mul k]; exact mul_lt_mul'' (hx.2 i k h') (hy.2 k j h) (norm_nonneg _) (norm_nonneg _)
    · refine (mul_le_of_le_one_left (norm_nonneg _) (bx i k)).trans_lt ((hy.2 k j h).trans_le ?_)
      rcases h'.eq_or_lt with e | e
      · rw [e]
      · rw [show ‖(a k : F) / a j‖ = ‖(a k : F) / a i‖ * ‖(a i : F) / a j‖ by rw [← norm_mul]; congr 1; field_simp]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha k i e)
  · refine (mul_le_of_le_one_right (norm_nonneg _) (by' k j)).trans_lt ((hx.2 i k (h.trans_lt hij)).trans_le ?_)
    rcases h.eq_or_lt with e | e
    · rw [e]
    · rw [show ‖(a i : F) / a k‖ = ‖(a i : F) / a j‖ * ‖(a j : F) / a k‖ by rw [← norm_mul]; congr 1; field_simp]
      exact mul_le_of_le_one_right (norm_nonneg _) (ha j k e)

theorem upper_mem (hU : IsTame U) {u : GL ι F} (hu : u.val.BlockTriangular id) (hm : u ∈ maxCompact ι F) : Cell a u := by
  have hi : u⁻¹.val.BlockTriangular id := by
    let _ := u.invertible
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hu
  refine ⟨(mem_iwahori_iff₇ (tame_units hU)).2 ⟨fun i j => (mem_maxCompact.1 hm i j).1, fun i j h => by simp [hu h], fun i => ?_⟩,
    fun i j h => by rw [hu h, norm_zero]; simp [norm_pos_iff]⟩
  have e := IwahoriSchwartzHecke.tri_diag hu hi i
  rw [Units.mul_inv, Matrix.one_apply_eq] at e
  have n : u.val i i ≠ 0 := fun z => by simp [z] at e
  refine ⟨Units.mk0 _ n, ?_, rfl⟩
  change ‖u.val i i‖ = 1
  have := congrArg norm e
  rw [norm_mul, norm_one] at this
  exact le_antisymm (mem_maxCompact.1 hm i i).1 (this ▸ mul_le_of_le_one_right (norm_nonneg _) (mem_maxCompact.1 hm i i).2)

theorem Cell.split (hU : IsTame U) (ha : Contr 1 a) (he : Contr ε a) (hε : 0 ≤ ε) {x : GL ι F} (hx : Cell a x) :
    ∃ e, (∀ i j, ‖e.val i j - (1 : Matrix ι ι F) i j‖ ≤ ε) ∧ (diag a)⁻¹ * e * diag a ∈ iwahoriSubgroupWithDiagonal ι U ∧ (e⁻¹ * x).val.BlockTriangular id := by
  have hT := tame_units hU
  obtain ⟨l, hl, n, hn, low, rfl⟩ := exists_lower_mul_unip hT hx.1
  have hnw : n ∈ iwahoriSubgroupWithDiagonal ι (units F) := by simpa using mul_mem (inv_mem hl) hx.1
  obtain ⟨bl, -, dl⟩ := (mem_iwahori_iff₇ hT).1 hl
  choose d hd hd' using dl
  have bound : ∀ i j, j < i → ‖l.val i j‖ < ‖(a i : F) / a j‖ := fun i j hij => by
    have hm : Cell a n⁻¹ := upper_mem hU (IwahoriSchwartzHecke.unip_tri (IwahoriSchwartzHecke.unip_inv hn)) (iwahori_le_maxCompact hT (inv_mem hnw))
    simpa using (Cell.mul hU ha hx hm).2 i j hij
  refine ⟨l * (diag d)⁻¹, fun i j => ?_, ?_, ?_⟩
  · rw [← map_inv, IwahoriSchwartzHecke.mul_diag_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [low i j h, h.ne, hε]
    · rw [hd' i, Pi.inv_apply, ← Units.val_mul, mul_inv_cancel]; simp [hε]
    · rw [Matrix.one_apply_ne h.ne', sub_zero, norm_mul]
      have : ‖((d⁻¹ j : Fˣ) : F)‖ = 1 := (units F).inv_mem (hd j)
      rw [this, mul_one]; exact (bound i j h).le.trans (he i j h)
  · have key : ∀ i j, ((diag a)⁻¹ * (l * (diag d)⁻¹) * diag a : GL ι F).val i j = (a j : F) / a i * (l.val i j * ((d⁻¹ j : Fˣ) : F)) := by
      intro i j
      have := IwahoriSchwartzHecke.conj_apply a⁻¹ (l * (diag d)⁻¹) i j
      rw [map_inv, inv_inv] at this
      rw [this, ← map_inv, IwahoriSchwartzHecke.mul_diag_apply, Pi.inv_apply, Pi.inv_apply, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
      field_simp
    have low' : ∀ i j, j < i → ‖(a j : F) / a i * (l.val i j * ((d⁻¹ j : Fˣ) : F))‖ < 1 := fun i j h => by
      have : ‖((d⁻¹ j : Fˣ) : F)‖ = 1 := (units F).inv_mem (hd j)
      rw [norm_mul, norm_mul, this, mul_one]
      calc ‖(a j : F) / a i‖ * ‖l.val i j‖ < ‖(a j : F) / a i‖ * ‖(a i : F) / a j‖ :=
            mul_lt_mul_of_pos_left (bound i j h) (norm_pos_iff.2 (by simp))
        _ = 1 := by rw [← norm_mul, div_mul_div_cancel₀ (Units.ne_zero _), div_self (Units.ne_zero _), norm_one]
    refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j h => by rw [key]; exact low' i j h, fun i => ⟨1, one_mem _, ?_⟩⟩
    · rw [key]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [low i j h]
      · rw [hd' i, Pi.inv_apply, ← Units.val_mul, mul_inv_cancel]; simp
      · exact (low' i j h).le
    · rw [key, hd' i, Pi.inv_apply, ← Units.val_mul, mul_inv_cancel]; simp
  · rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, Units.val_mul, IwahoriSchwartzHecke.diag_val]
    exact (Matrix.blockTriangular_diagonal _).mul (IwahoriSchwartzHecke.unip_tri hn)

theorem cell_conj (hU : IsTame U) (ha : Contr 1 a) {q : GL ι F} (hq : q ∈ iwahoriSubgroupWithDiagonal ι U) :
    ∃ x, Cell a x ∧ (x⁻¹ * (diag a * q * (diag a)⁻¹)).val.BlockTriangular id := by
  obtain ⟨l, hl, n, hn, low, rfl⟩ := exists_lower_mul_unip hU hq
  refine ⟨diag a * l * (diag a)⁻¹, ⟨IwahoriSchwartzHecke.iwahori_mono (le_units hU) (Contr.conj_mem hU ha hl low), fun i j h => ?_⟩, ?_⟩
  · rw [IwahoriSchwartzHecke.conj_apply, norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 (by simp)) (((mem_iwahori_iff₇ hU).1 hl).2.1 i j h)
  · rw [show (diag a * l * (diag a)⁻¹)⁻¹ * (diag a * (l * n) * (diag a)⁻¹) = diag a * n * (diag a)⁻¹ by group]
    exact IwahoriSchwartzHecke.unip_tri (IwahoriSchwartzHecke.unip_conj a hn)

end ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
