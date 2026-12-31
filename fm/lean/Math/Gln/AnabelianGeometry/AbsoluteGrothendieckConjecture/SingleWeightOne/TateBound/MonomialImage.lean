import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.GroupRingEquivariance

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem augmentationMonomialCoeff_zero {h ν : ℕ} (b : LatticeModPrimePow p h ν) :
    augmentationMonomialCoeff p ν (0 : Fin h →₀ ℕ) b = if b = 0 then 1 else 0 := by
  classical
  unfold augmentationMonomialCoeff
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one]
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hb : b = 0
  · rw [if_pos hb.symm, if_pos hb]
  · rw [if_neg (Ne.symm hb), if_neg hb]

theorem augmentationMonomialCoeff_single {h ν : ℕ} (k0 : Fin h) (b : LatticeModPrimePow p h ν) :
    augmentationMonomialCoeff p ν (Finsupp.single k0 1) b =
      (if b = Pi.single k0 1 then 1 else 0) - (if b = 0 then 1 else 0) := by
  classical
  unfold augmentationMonomialCoeff
  have e : ∏ i, basisElementSubOne p ν i ^ (Finsupp.single k0 1 : Fin h →₀ ℕ) i = basisElementSubOne p ν k0 := by
    rw [Finset.prod_eq_single k0]
    · rw [Finsupp.single_eq_same, pow_one]
    · intro i _ hi
      rw [Finsupp.single_apply, if_neg (Ne.symm hi), pow_zero]
    · intro hh; exact absurd (Finset.mem_univ k0) hh
  rw [e, basisElementSubOne, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  congr 1
  · by_cases hb : b = Pi.single k0 1
    · rw [if_pos hb.symm, if_pos hb]
    · rw [if_neg (Ne.symm hb), if_neg hb]
  · by_cases hb : b = 0
    · rw [if_pos hb.symm, if_pos hb]
    · rw [if_neg (Ne.symm hb), if_neg hb]

theorem matrixActZMod_zero {h ν : ℕ} (A : Matrix (Fin h) (Fin h) ℤ_[p]) :
    matrixActZMod p ν A 0 = 0 := by
  funext j
  simp [matrixActZMod]

theorem hasSum_coeff_prod_mul_augmentationMonomialCoeff {h ν : ℕ} (n0 : Fin h → ℕ) (b : LatticeModPrimePow p h ν) :
    HasSum (fun L : Fin h →₀ ℕ => coeff L (∏ j, onePlusXPadicPow p j (n0 j : ℤ_[p])) * augmentationMonomialCoeff p ν L b)
      (if b = (fun i => (n0 i : ZMod (p ^ ν))) then 1 else 0) := by
  classical
  set a0 : LatticeModPrimePow p h ν := fun i => (n0 i : ZMod (p ^ ν)) with ha0
  set A0 : Matrix (Fin h) (Fin h) ℤ_[p] := fun _ j => (n0 j : ℤ_[p]) with hA0
  have h0 := augmentationCoeffEquivariance_holds (p := p) h ν A0 0 b
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one] at h0
  have hS0 : (∑ b' : LatticeModPrimePow p h ν, if matrixActZMod p ν A0 b' = b then augmentationMonomialCoeff p ν 0 b' else 0) =
      if b = 0 then 1 else 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [matrixActZMod_zero, augmentationMonomialCoeff_zero, if_pos rfl]
      by_cases hb : b = 0
      · rw [if_pos hb.symm, if_pos hb]
      · rw [if_neg (Ne.symm hb), if_neg hb]
    · intro b' _ hb'
      rw [augmentationMonomialCoeff_zero, if_neg hb']; simp
    · intro hh; exact absurd (Finset.mem_univ _) hh
  rw [hS0] at h0
  rcases isEmpty_or_nonempty (Fin h) with hh | hh
  · have hb : b = a0 := Subsingleton.elim _ _
    have hz : b = 0 := Subsingleton.elim _ _
    have e : ∏ j, onePlusXPadicPow p j (n0 j : ℤ_[p]) = 1 := Finset.prod_of_isEmpty _
    rw [e, if_pos hb]
    rw [if_pos hz] at h0
    exact h0
  obtain ⟨k0⟩ := hh
  have h1 := augmentationCoeffEquivariance_holds (p := p) h ν A0 (Finsupp.single k0 1) b
  have e1 : ∏ k, matrixBinomialSubst p A0 k ^ (Finsupp.single k0 1 : Fin h →₀ ℕ) k = matrixBinomialSubst p A0 k0 := by
    rw [Finset.prod_eq_single k0]
    · rw [Finsupp.single_eq_same, pow_one]
    · intro i _ hi
      rw [Finsupp.single_apply, if_neg (Ne.symm hi), pow_zero]
    · intro hh; exact absurd (Finset.mem_univ k0) hh
  rw [e1] at h1
  have hAe : matrixActZMod p ν A0 (Pi.single k0 1) = a0 := by
    rw [matrixActZMod_single]
    funext j
    simp [hA0, ha0]
  have hS1 : (∑ b' : LatticeModPrimePow p h ν, if matrixActZMod p ν A0 b' = b then
      augmentationMonomialCoeff p ν (Finsupp.single k0 1) b' else 0) =
      (if b = a0 then 1 else 0) - (if b = 0 then 1 else 0) := by
    simp only [augmentationMonomialCoeff_single]
    have e2 : ∀ b' : LatticeModPrimePow p h ν, (if matrixActZMod p ν A0 b' = b then
        ((if b' = Pi.single k0 1 then (1 : ℤ_[p]) else 0) - (if b' = 0 then 1 else 0)) else 0) =
        (if b' = Pi.single k0 1 then (if matrixActZMod p ν A0 b' = b then 1 else 0) else 0) -
          (if b' = 0 then (if matrixActZMod p ν A0 b' = b then 1 else 0) else 0) := by
      intro b'
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl (fun b' _ => e2 b'), Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), hAe,
      matrixActZMod_zero]
    congr 1
    · by_cases hb : b = a0
      · rw [if_pos hb.symm, if_pos hb]
      · rw [if_neg (Ne.symm hb), if_neg hb]
    · by_cases hb : b = 0
      · rw [if_pos hb.symm, if_pos hb]
      · rw [if_neg (Ne.symm hb), if_neg hb]
  rw [hS1] at h1
  have hsum := h1.add h0
  rw [sub_add_cancel] at hsum
  have hf : (fun L : Fin h →₀ ℕ => coeff L (∏ j, onePlusXPadicPow p j (n0 j : ℤ_[p])) * augmentationMonomialCoeff p ν L b) =
      fun L => coeff L (matrixBinomialSubst p A0 k0) * augmentationMonomialCoeff p ν L b +
        coeff L (1 : padicIntMvPowerSeries p h) * augmentationMonomialCoeff p ν L b := by
    funext L
    rw [← add_mul, ← map_add, matrixBinomialSubst, sub_add_cancel]
  rw [hf]
  exact hsum

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
