import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.RegularThetaProduct

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem intLinearCombination_cons {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) {r : ℕ}
    (a : ℤ) (t : Fin r → ℤ) (X : T.M) (C : Fin r → T.M) :
    T.intLinearCombination (Fin.cons a t : Fin (r + 1) → ℤ) (Fin.cons X C) = a • X + ∑ j, t j • C j := by
  unfold ThetaVarietyData.intLinearCombination
  rw [Fin.sum_univ_succ]
  simp

def PlusMinusOneVector (m : ℕ) : Fin (m + m) → ℤ := Fin.append (fun _ => 1) (fun _ => -1)

def ShiftedBasisVectorFamily (m : ℕ) (i0 : Fin m) : Fin m ⊕ Fin m → (Fin (m + m + 1) → ℤ)
  | Sum.inl i => Fin.cons 1 (Pi.single (Fin.castAdd m i) 1)
  | Sum.inr i => Fin.cons 1 (Pi.single (Fin.natAdd m i) 1 + if i = i0 then PlusMinusOneVector m else 0)

theorem castAdd_ne_natAdd₃ {m : ℕ} (a b : Fin m) : Fin.castAdd m a ≠ Fin.natAdd m b := by
  intro h; have := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this; omega

theorem shiftedBasisVectorFamily_zero (m : ℕ) (i0 : Fin m) (k : Fin m ⊕ Fin m) : ShiftedBasisVectorFamily m i0 k 0 = 1 := by
  cases k <;> simp [ShiftedBasisVectorFamily]

theorem shiftedBasisVectorFamily_inl_castAdd (m : ℕ) (i0 i a : Fin m) :
    ShiftedBasisVectorFamily m i0 (Sum.inl i) (Fin.castAdd m a).succ = if a = i then 1 else 0 := by
  simp only [ShiftedBasisVectorFamily, Fin.cons_succ, Pi.single_apply, Fin.castAdd_inj]

theorem shiftedBasisVectorFamily_inl_natAdd (m : ℕ) (i0 i a : Fin m) :
    ShiftedBasisVectorFamily m i0 (Sum.inl i) (Fin.natAdd m a).succ = 0 := by
  simp only [ShiftedBasisVectorFamily, Fin.cons_succ, Pi.single_apply]
  rw [if_neg (fun h => castAdd_ne_natAdd₃ i a h.symm)]

theorem shiftedBasisVectorFamily_inr_castAdd (m : ℕ) (i0 i a : Fin m) :
    ShiftedBasisVectorFamily m i0 (Sum.inr i) (Fin.castAdd m a).succ = if i = i0 then 1 else 0 := by
  simp only [ShiftedBasisVectorFamily, Fin.cons_succ, Pi.add_apply, Pi.single_apply]
  rw [if_neg (castAdd_ne_natAdd₃ a i)]
  by_cases h : i = i0
  · simp only [h, if_true, PlusMinusOneVector, Fin.append_left, zero_add]
  · simp only [h, if_false, Pi.zero_apply, add_zero]

theorem shiftedBasisVectorFamily_inr_natAdd (m : ℕ) (i0 i a : Fin m) :
    ShiftedBasisVectorFamily m i0 (Sum.inr i) (Fin.natAdd m a).succ =
      (if a = i then 1 else 0) - if i = i0 then 1 else 0 := by
  simp only [ShiftedBasisVectorFamily, Fin.cons_succ, Pi.add_apply, Pi.single_apply, Fin.natAdd_inj]
  by_cases h : i = i0
  · simp only [h, if_true, PlusMinusOneVector, Fin.append_right]; ring
  · simp only [h, if_false, Pi.zero_apply, add_zero, sub_zero]

theorem shiftedBasisVectorFamily_injective (m : ℕ) (i0 i1 : Fin m) (h01 : i1 ≠ i0) :
    Function.Injective (ShiftedBasisVectorFamily m i0) := by
  rintro (i | i) (i' | i') hE
  · have := congrFun hE (Fin.castAdd m i).succ
    rw [shiftedBasisVectorFamily_inl_castAdd, shiftedBasisVectorFamily_inl_castAdd] at this
    by_cases h : i = i'
    · rw [h]
    · rw [if_pos rfl, if_neg h] at this; exact absurd this one_ne_zero
  · exfalso
    by_cases hi : i' = i0
    · have := congrFun hE (Fin.natAdd m i1).succ
      rw [shiftedBasisVectorFamily_inl_natAdd, shiftedBasisVectorFamily_inr_natAdd, if_pos hi] at this
      split_ifs at this <;> omega
    · have := congrFun hE (Fin.castAdd m i).succ
      rw [shiftedBasisVectorFamily_inl_castAdd, shiftedBasisVectorFamily_inr_castAdd, if_pos rfl, if_neg hi] at this
      exact one_ne_zero this
  · exfalso
    by_cases hi : i = i0
    · have := congrFun hE (Fin.natAdd m i1).succ
      rw [shiftedBasisVectorFamily_inl_natAdd, shiftedBasisVectorFamily_inr_natAdd, if_pos hi] at this
      split_ifs at this <;> omega
    · have := congrFun hE (Fin.castAdd m i').succ
      rw [shiftedBasisVectorFamily_inl_castAdd, shiftedBasisVectorFamily_inr_castAdd, if_pos rfl, if_neg hi] at this
      exact one_ne_zero this.symm
  · by_cases hii : i = i'
    · rw [hii]
    exfalso
    by_cases hi : i = i0
    · have hi' : i' ≠ i0 := fun h => hii (hi.trans h.symm)
      have := congrFun hE (Fin.natAdd m i').succ
      rw [shiftedBasisVectorFamily_inr_natAdd, shiftedBasisVectorFamily_inr_natAdd, if_pos hi, if_neg hi', if_pos rfl,
        if_neg (Ne.symm hii)] at this
      omega
    · have := congrFun hE (Fin.natAdd m i).succ
      rw [shiftedBasisVectorFamily_inr_natAdd, shiftedBasisVectorFamily_inr_natAdd, if_neg hi, if_pos rfl, if_neg hii] at this
      split_ifs at this <;> omega

end PadicSections.G.ThetaVarieties
