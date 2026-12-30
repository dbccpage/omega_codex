import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.ExponentVectors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem regular_denominator_ratio (hN : ThetaFunctionFirstStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) {m : ℕ} (hm : 2 ≤ m) (B1 B2 : Fin m → T.M) (h1 : ∀ i, T.IsFixedOverSubfield L (B1 i))
    (h2 : ∀ i, T.IsFixedOverSubfield L (B2 i)) (hs : ∑ i, B1 i = ∑ i, B2 i) :
    T.IsRationalPeriodicFunction L (T.ThetaTranslateProduct B2) (fun X => T.ThetaTranslateProduct B1 X / T.ThetaTranslateProduct B2 X) := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let C : Fin (m + m) → T.M := Fin.append B1 B2
  have hC : ∀ j, T.IsFixedOverSubfield L (C j) := by
    intro j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp only [C, Fin.append_left]; exact h1 a
    · simp only [C, Fin.append_right]; exact h2 a
  let s : Fin m ⊕ Fin m → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hD : ∑ j, PlusMinusOneVector m j • C j = 0 := by
    rw [Fin.sum_univ_add]
    simp only [PlusMinusOneVector, C, Fin.append_left, Fin.append_right, one_smul, neg_smul,
      Finset.sum_neg_distrib, hs, add_neg_cancel]
  have hvd : ∀ k X, T.intLinearCombination (ShiftedBasisVectorFamily m i0 k) (Fin.cons X C) = X + Sum.elim B1 B2 k := by
    intro k X
    cases k with
    | inl i =>
      simp only [ShiftedBasisVectorFamily]
      rw [intLinearCombination_cons]
      simp [Pi.single_apply, C]
    | inr i =>
      simp only [ShiftedBasisVectorFamily]
      rw [intLinearCombination_cons]
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, one_smul, Sum.elim_inr]
      have e : ∑ j, (Pi.single (Fin.natAdd m i) (1 : ℤ) : Fin (m + m) → ℤ) j • C j = B2 i := by
        simp [Pi.single_apply, C]
        rw [show i.addNat m = Fin.natAdd m i from Fin.ext (by simp [Nat.add_comm]), Fin.append_right]
      rw [e]
      by_cases hi : i = i0
      · simp only [hi, if_true, hD, add_zero]
      · simp only [hi, if_false, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    intro hd
    have := Int.eq_one_of_dvd_one (by positivity) hd
    have : p = 1 := by exact_mod_cast this
    exact hp.one_lt.ne' this
  have H := regular_theta_zpow_prod hN hp hU T hT L hL C hC (ShiftedBasisVectorFamily m i0) (shiftedBasisVectorFamily_injective m i0 i1 h01) s
    (by intro k; cases k <;> simp [s]) (fun k => by rw [shiftedBasisVectorFamily_zero]; exact hp1)
    (by simp [shiftedBasisVectorFamily_zero, Fintype.sum_sum_type, s])
    (by simp [shiftedBasisVectorFamily_zero, Fintype.sum_sum_type, s])
    (by
      intro j
      simp only [shiftedBasisVectorFamily_zero, one_mul, Fintype.sum_sum_type, s, Sum.elim_inl, Sum.elim_inr,
        neg_one_mul, Finset.sum_neg_distrib]
      refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · simp only [shiftedBasisVectorFamily_inl_castAdd, shiftedBasisVectorFamily_inr_castAdd, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        simp
      · simp only [shiftedBasisVectorFamily_inl_natAdd, shiftedBasisVectorFamily_inr_natAdd, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
        simp)
  refine ThetaVarietyData.isRationalPeriodicFunction_congr T H (fun X hX => ?_) (fun X => ?_)
  · simp only [hvd, Fintype.prod_sum_type, s, Sum.elim_inl, Sum.elim_inr]
    simpa [ThetaVarietyData.ThetaTranslateProduct] using hX
  · simp only [hvd, Fintype.prod_sum_type, s, Sum.elim_inl, Sum.elim_inr, zpow_one, zpow_neg,
      Finset.prod_inv_distrib, ThetaVarietyData.ThetaTranslateProduct, div_eq_mul_inv]

end PadicSections.G.ThetaVarieties
