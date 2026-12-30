import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Hasse.BinomialPowers

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem hasSubst_const_X_baseSeries (i : Fin S.g) : HasSubst (fun _ : Fin 1 => (X i : S.PS)) :=
  hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X i)

theorem onePlusVarPow_eq_substAlgHom (i : Fin S.g) (c : ℤ_[p]) :
    onePlusVarPow S i c = substAlgHom (hasSubst_const_X_baseSeries S i) (padicBinomialSeries₂ S.ι c) := by
  rw [coe_substAlgHom]
  rfl

theorem onePlusVarPow_add (i : Fin S.g) (a b : ℤ_[p]) :
    onePlusVarPow S i (a + b) = onePlusVarPow S i a * onePlusVarPow S i b := by
  rw [onePlusVarPow_eq_substAlgHom, onePlusVarPow_eq_substAlgHom, onePlusVarPow_eq_substAlgHom, padicBinomialSeries_add, map_mul]

theorem onePlusVarPow_natCast (i : Fin S.g) (k : ℕ) : onePlusVarPow S i (k : ℤ_[p]) = (1 + X i) ^ k := by
  rw [onePlusVarPow_eq_substAlgHom, padicBinomialSeries_natCast, map_pow, map_add, map_one, substAlgHom_X]

theorem invariantHasseDeriv_onePlusVarPow (i : Fin S.g) (c : ℤ_[p]) (I : Fin S.g →₀ ℕ) :
    invariantHasseDeriv I (onePlusVarPow S i c) = C (coeff I (onePlusVarPow S i c)) * onePlusVarPow S i c := by
  classical
  rw [invariantHasseDeriv, mvHasseDeriv_onePlusVarPow, coeff_onePlusVarPow]
  split_ifs with hI
  · have hone : (onePlusXPow I : S.PS) = (1 + X i) ^ (I i) := by
      rw [onePlusXPow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_eq_one, mul_one]
      intro k hk
      have hk' := Finset.ne_of_mem_erase hk
      have h2 := congrArg (fun K : Fin S.g →₀ ℕ => K k) hI
      simp only [Finsupp.single_eq_of_ne hk'] at h2
      rw [h2, pow_zero]
    rw [hone, ← onePlusVarPow_natCast]
    calc onePlusVarPow S i ((I i : ℕ) : ℤ_[p]) * (C (S.ι (Ring.choose c (I i))) * onePlusVarPow S i (c - (I i : ℕ)))
        = C (S.ι (Ring.choose c (I i))) * (onePlusVarPow S i ((I i : ℕ) : ℤ_[p]) * onePlusVarPow S i (c - (I i : ℕ))) := by
          ring
      _ = _ := by rw [← onePlusVarPow_add, add_sub_cancel]
  · rw [mul_zero, map_zero, zero_mul]

abbrev mapConstCoeffSeries : S.PS →+* MvPowerSeries (Fin S.g) S.PS :=
  MvPowerSeries.map (C : Cp →+* S.PS)

theorem mulTaylorRingHom_onePlusVarPow (i : Fin S.g) (c : ℤ_[p]) :
    mulTaylorRingHom (onePlusVarPow S i c) = C (onePlusVarPow S i c) * mapConstCoeffSeries S (onePlusVarPow S i c) := by
  ext I : 1
  rw [coeff_mulTaylorRingHom, invariantHasseDeriv_onePlusVarPow, coeff_C_mul, coeff_map, mul_comm]

theorem mulTaylorRingHom_multLeafGroupElement (a : padicRationalSpace p S.h) :
    mulTaylorRingHom (multLeafGroupElement S hgh a) = C (multLeafGroupElement S hgh a) * mapConstCoeffSeries S (multLeafGroupElement S hgh a) := by
  rw [multLeafGroupElement, map_prod, map_prod, map_prod]
  simp_rw [mulTaylorRingHom_onePlusVarPow]
  rw [Finset.prod_mul_distrib]

theorem invariantHasseDeriv_multLeafGroupElement (a : padicRationalSpace p S.h) (I : Fin S.g →₀ ℕ) :
    invariantHasseDeriv I (multLeafGroupElement S hgh a) = C (coeff I (multLeafGroupElement S hgh a)) * multLeafGroupElement S hgh a := by
  rw [← coeff_mulTaylorRingHom, mulTaylorRingHom_multLeafGroupElement, coeff_C_mul, coeff_map, mul_comm]

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
