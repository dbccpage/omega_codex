import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.CupProductLemmas

namespace AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem wt_cup : CupProductNondegenerate p := by
  intro F _ _ _ _ _ _ n x c0 hV κ hκ hκ0 hx
  obtain ⟨hlcκ, hadd⟩ := hκ
  have ha : ∀ u v : F, κ (u * v) = κ u + κ v := fun u v => hadd u (Subgroup.mem_top u) v (Subgroup.mem_top v)
  have hκF : IsLocallyConstant κ := wt_cup_top κ hlcκ
  obtain ⟨U, hU⟩ : ∃ U : Subgroup F, ∀ v, v ∈ U ↔ κ v = 0 :=
    ⟨{ carrier := {v | κ v = 0}
       mul_mem' := fun {a b} h1 h2 => by
         simp only [Set.mem_ofPred_eq] at *; rw [ha, h1, h2, add_zero]
       one_mem' := by simp only [Set.mem_ofPred_eq]; exact wt_cup_k1 κ ha
       inv_mem' := fun {a} h1 => by
         simp only [Set.mem_ofPred_eq] at *; rw [additive_zmod_map_inv κ ha, h1, neg_zero] }, fun v => Iff.rfl⟩
  have hUo : IsOpen (U : Set F) := by
    have : (U : Set F) = κ ⁻¹' {0} := Set.ext fun v => hU v
    rw [this]; exact hκF.isOpen_fiber 0
  obtain ⟨t, ht⟩ : ∃ t : F, κ t = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, κ v ≠ 0 := by
      by_contra h; push Not at h; exact hκ0 (funext h)
    refine ⟨v ^ ((κ v)⁻¹).val, ?_⟩
    rw [additive_zmod_map_pow κ ha, ZMod.natCast_zmod_val, inv_mul_cancel₀ hv]
  let a : Fin n → ZMod p → ZMod p := fun c j =>
    if c = c0 then ((if j = 1 then 1 else 0) - (if j = 0 then 1 else 0)) else 0
  have hsum : ∑ c : Fin n, ∑ j : ZMod p, a c j = 0 := by
    simp [a, Finset.sum_sub_distrib]
  obtain ⟨l, ⟨hlcl, haddl⟩, hl⟩ := hV κ U ⟨hlcκ, hadd⟩ hκ0 hU hx a hsum
  let lj : ZMod p → F → ZMod p := fun j v => l (t ^ j.val * v * (t ^ (j + κ v).val)⁻¹)
  have hK : ∀ (j : ZMod p) (v : F), κ (t ^ j.val * v * (t ^ (j + κ v).val)⁻¹) = 0 := by
    intro j v
    rw [ha, ha, additive_zmod_map_inv κ ha, additive_zmod_map_pow κ ha, additive_zmod_map_pow κ ha, ht, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    ring
  have hco : ∀ (j : ZMod p) (v w : F), lj j (v * w) = lj j v + lj (j + κ v) w := by
    intro j v w
    have e1 := hK j v
    have e2 := hK (j + κ v) w
    show l (t ^ j.val * (v * w) * (t ^ (j + κ (v * w)).val)⁻¹) =
      l (t ^ j.val * v * (t ^ (j + κ v).val)⁻¹) + l (t ^ (j + κ v).val * w * (t ^ (j + κ v + κ w).val)⁻¹)
    rw [← haddl _ ((hU _).2 e1) _ ((hU _).2 e2), ha, ← add_assoc]
    congr 1
    simp only [mul_assoc, inv_mul_cancel_left]
  let W : Set F := ⋂ j : ZMod p, (fun w => t ^ j.val * w * (t ^ j.val)⁻¹) ⁻¹' {w : F | w ∈ U ∧ l w = 0}
  have hWo : IsOpen W := by
    refine isOpen_iInter_of_finite fun j => (wt_cup_open U hUo l hlcl).preimage ?_
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hW1 : (1 : F) ∈ W := by
    simp only [W, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, mul_one, mul_inv_cancel]
    intro j
    exact ⟨U.one_mem, by have := haddl 1 U.one_mem 1 U.one_mem; rw [one_mul] at this; linear_combination -this⟩
  have hW : ∀ w ∈ W, κ w = 0 ∧ ∀ j : ZMod p, lj j w = 0 := by
    intro w hw
    simp only [W, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq] at hw
    have hw0 : κ w = 0 := by
      have := (hw 0).1
      rw [hU] at this
      simpa using this
    refine ⟨hw0, fun j => ?_⟩
    show l (t ^ j.val * w * (t ^ (j + κ w).val)⁻¹) = 0
    rw [hw0, add_zero]
    exact (hw j).2
  have hshift : ∀ (c : ZMod p) (f : ZMod p → ZMod p), ∑ j, f (j + c) = ∑ j, f j :=
    fun c f => Fintype.sum_equiv (Equiv.addRight c) _ _ (fun j => rfl)
  have hS : ∀ v w : F, ∑ j, lj j (v * w) = ∑ j, lj j v + ∑ j, lj j w := by
    intro v w
    simp only [hco, Finset.sum_add_distrib]
    have := hshift (κ v) (fun j => lj j w)
    rw [this]
  have hM : ∀ v w : F, ∑ j, j * lj j (v * w) = ∑ j, j * lj j v + ∑ j, j * lj j w - κ v * ∑ j, lj j w := by
    intro v w
    simp only [hco, mul_add, Finset.sum_add_distrib]
    have := hshift (κ v) (fun i => (i - κ v) * lj i w)
    simp only [add_sub_cancel_right] at this
    rw [this, Finset.mul_sum]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hxc : ∀ (c : Fin n) (j : ZMod p), lj j (x c) = a c j := by
    intro c j
    show l (t ^ j.val * x c * (t ^ (j + κ (x c)).val)⁻¹) = _
    rw [hx c, add_zero, hl c (t ^ j.val), additive_zmod_map_pow κ ha, ht, mul_one, ZMod.natCast_zmod_val]
  have hW0 : ∀ w ∈ W, ∑ j, lj j w = 0 := fun w hw => by simp [(hW w hw).2]
  have hW0' : ∀ w ∈ W, ∑ j, j * lj j w = 0 := fun w hw => by simp [(hW w hw).2]
  have hadd' : ∀ v w : F, -∑ j, lj j (v * w) = -∑ j, lj j v + -∑ j, lj j w := by
    intro v w; rw [hS]; ring
  refine ⟨fun v => -∑ j, lj j v, fun v => ∑ j, j * lj j v, ⟨⟨hlcκ, hadd⟩, ⟨?_, fun u _ v _ => hadd' u v⟩, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · refine wt_cup_top' (fun v => -∑ j, lj j v) (wt_cup_lc _ W hWo hW1 fun v w hw => ?_)
    rw [hadd', hW0 w hw, neg_zero, add_zero]
  · refine wt_cup_lc _ W hWo hW1 fun v w hw => ?_
    rw [hM, hW0 w hw, hW0' w hw, mul_zero, sub_zero, add_zero]
  · intro v w
    simp only
    rw [hM]; ring
  · intro c
    simp only [hxc, a]
    split_ifs <;> simp [Finset.sum_sub_distrib]
  · simp [hxc, a, mul_sub, Finset.sum_sub_distrib]
  · intro c hc
    simp [hxc, a, hc]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
