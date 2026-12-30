import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.InvariantDerivations

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

def linearCoordAddHom (i : Fin S.g) : padicRationalSpace p S.h →+ Cp where
  toFun a := S.lin a i
  map_zero' := by rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero]; rfl
  map_add' a b := by rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_add]; rfl

theorem continuous_lin_apply₂ (i : Fin S.g) : Continuous fun a : padicRationalSpace p S.h => S.lin a i := by
  induction i using Fin.cases with
  | zero =>
    have : (fun a : padicRationalSpace p S.h => S.lin a 0) = fun a => ∑ j, S.c j a * S.ta j := by
      funext a
      simp [W4Base.lin, W4Base.be]
    rw [this]
    exact continuous_finsetSum _ fun j _ => (S.c_cont j).mul continuous_const
  | succ l =>
    have : (fun a : padicRationalSpace p S.h => S.lin a l.succ) = fun a => S.up l a := by
      funext a
      simp [W4Base.lin]
    rw [this]
    exact S.up_cont l

theorem lin_padicInt_smul (z : ℤ_[p]) (v : padicRationalSpace p S.h) (i : Fin S.g) :
    S.lin ((z : ℚ_[p]) • v) i = S.ι z * S.lin v i := by
  have hf : Continuous fun z : ℤ_[p] => S.lin ((z : ℚ_[p]) • v) i :=
    (continuous_lin_apply₂ S i).comp (continuous_subtype_val.smul continuous_const)
  have hg : Continuous fun z : ℤ_[p] => S.ι z * S.lin v i := S.ι_cont.mul continuous_const
  have h := PadicInt.denseRange_natCast.equalizer hf hg (funext fun n => by
    show S.lin (((n : ℤ_[p]) : ℚ_[p]) • v) i = S.ι n * S.lin v i
    rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul, map_natCast]
    have := map_nsmul (linearCoordAddHom S i) n v
    simp only [linearCoordAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rw [this, nsmul_eq_mul])
  exact congrFun h z

theorem eq_sum_intCoord_smul_multLeafBasisVec (a : padicRationalSpace p S.h) (ha : a ∈ S.lat 0) :
    a = ∑ k, ((multLeafIntCoord S hgh a k : ℤ_[p]) : ℚ_[p]) • multLeafBasisVec S hgh k := by
  have hz : ∀ k, ((multLeafIntCoord S hgh a k : ℤ_[p]) : ℚ_[p]) = a (Fin.cast hgh k) := by
    intro k
    have h1 : ‖a (Fin.cast hgh k)‖ ≤ 1 := by simpa using ha (Fin.cast hgh k)
    simp [multLeafIntCoord, h1]
  funext m
  rw [Finset.sum_apply, Finset.sum_eq_single (Fin.cast hgh.symm m)]
  · simp [hz, multLeafBasisVec]
  · intro k _ hk
    have : Fin.cast hgh k ≠ m := by
      intro h
      apply hk
      ext
      simp [← h]
    simp [multLeafBasisVec, this.symm]
  · simp

theorem lin_decomp (a : padicRationalSpace p S.h) (ha : a ∈ S.lat 0) (j : Fin S.g) :
    S.lin a j = ∑ k, S.ι (multLeafIntCoord S hgh a k) * multLeafLinMatrix S hgh k j := by
  conv_lhs => rw [eq_sum_intCoord_smul_multLeafBasisVec S hgh a ha]
  have := map_sum (linearCoordAddHom S j) (fun k => ((multLeafIntCoord S hgh a k : ℤ_[p]) : ℚ_[p]) •
    multLeafBasisVec S hgh k) Finset.univ
  simp only [linearCoordAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lin_padicInt_smul]
  rfl

theorem key_pow_mul_sum_lin_eq_intCoord (hM : IsUnit (multLeafLinMatrix S hgh).det) (n : ℕ) (a : padicRationalSpace p S.h)
    (ha : a ∈ S.lat 0) (i : Fin S.g) :
    (p : Cp) ^ n * ∑ j, S.lin (((p : ℚ_[p]) ^ n)⁻¹ • a) j * multLeafLinMatrixInv S hgh j i =
      S.ι (multLeafIntCoord S hgh a i) := by
  have hb : ∀ j, (p : Cp) ^ n * S.lin (((p : ℚ_[p]) ^ n)⁻¹ • a) j = S.lin a j := by
    intro j
    have hpn : (((p : ℤ_[p]) ^ n : ℤ_[p]) : ℚ_[p]) • (((p : ℚ_[p]) ^ n)⁻¹ • a) = a := by
      rw [PadicInt.coe_pow, PadicInt.coe_natCast, smul_smul, mul_inv_cancel₀, one_smul]
      exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    conv_rhs => rw [← hpn]
    rw [lin_padicInt_smul, map_pow, map_natCast]
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, hb, lin_decomp S hgh a ha, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hMN : multLeafLinMatrix S hgh * multLeafLinMatrixInv S hgh = 1 := Matrix.mul_nonsing_inv _ hM
  have : ∀ k, ∑ j, S.ι (multLeafIntCoord S hgh a k) * multLeafLinMatrix S hgh k j * multLeafLinMatrixInv S hgh j i =
      S.ι (multLeafIntCoord S hgh a k) * (multLeafLinMatrix S hgh * multLeafLinMatrixInv S hgh) k i := by
    intro k
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [this, hMN, Matrix.one_apply]
  simp

theorem pderiv_onePlusVarPow_of_ne (i k : Fin S.g) (hik : i ≠ k) (c : ℤ_[p]) :
    pderiv (R := Cp) i (onePlusVarPow S k c) = 0 := by
  rw [onePlusVarPow, restriction_chain (hasSubst_Xi S k) (fun _ => constantCoeff_X k),
    Fin.sum_univ_one, pderiv_X_of_ne (Ne.symm hik), mul_zero]

theorem one_add_X_mul_pderiv_onePlusVarPow (i : Fin S.g) (c : ℤ_[p]) :
    (1 + X i) * pderiv (R := Cp) i (onePlusVarPow S i c) = C (S.ι c) * onePlusVarPow S i c := by
  rw [onePlusVarPow, restriction_chain (hasSubst_Xi S i) (fun _ => constantCoeff_X i),
    Fin.sum_univ_one, pderiv_X_self, mul_one]
  have h := mulInvariantDerivation_binomial (Cp := Cp) S.ι c
  rw [mulInvariantDerivation_apply] at h
  have h2 := congrArg (subst (fun _ : Fin 1 => (X i : S.PS))) h
  have h1 : subst (fun _ : Fin 1 => (X i : S.PS)) (1 : MvPowerSeries (Fin 1) Cp) = 1 := by
    rw [← coe_substAlgHom (hasSubst_Xi S i), map_one]
  rw [subst_mul (hasSubst_Xi S i), subst_add (hasSubst_Xi S i),
    subst_X (hasSubst_Xi S i), h1, subst_mul (hasSubst_Xi S i), subst_C] at h2
  exact h2

theorem derivation_prod_eq_zero {R : Type*} [CommRing R] [Algebra Cp R] (D : Derivation Cp R R) {ι : Type*}
    (s : Finset ι) (f : ι → R) (h : ∀ k ∈ s, D (f k) = 0) : D (∏ k ∈ s, f k) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Derivation.leibniz, ih (fun k hk => h k (Finset.mem_insert_of_mem hk)),
      h a (Finset.mem_insert_self a s)]
    simp

theorem one_add_X_mul_pderiv_multLeafGroupElement (a : padicRationalSpace p S.h) (i : Fin S.g) :
    (1 + X i) * pderiv (R := Cp) i (multLeafGroupElement S hgh a) =
      C (S.ι (multLeafIntCoord S hgh a i)) * multLeafGroupElement S hgh a := by
  rw [multLeafGroupElement, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Derivation.leibniz,
    smul_eq_mul, smul_eq_mul]
  have h0 : pderiv (R := Cp) i (∏ k ∈ Finset.univ.erase i, onePlusVarPow S k (multLeafIntCoord S hgh a k)) = 0 :=
    derivation_prod_eq_zero (pderiv (R := Cp) i) _ _ fun k hk =>
      pderiv_onePlusVarPow_of_ne S i k (Finset.ne_of_mem_erase hk).symm _
  rw [h0, mul_zero, zero_add]
  have h1 := one_add_X_mul_pderiv_onePlusVarPow S i (multLeafIntCoord S hgh a i)
  calc (1 + X i) * ((∏ k ∈ Finset.univ.erase i, onePlusVarPow S k (multLeafIntCoord S hgh a k)) *
        pderiv (R := Cp) i (onePlusVarPow S i (multLeafIntCoord S hgh a i)))
      = (∏ k ∈ Finset.univ.erase i, onePlusVarPow S k (multLeafIntCoord S hgh a k)) *
        ((1 + X i) * pderiv (R := Cp) i (onePlusVarPow S i (multLeafIntCoord S hgh a i))) := by ring
    _ = _ := by rw [h1]; ring

theorem constantCoeff_onePlusVarPow (k : Fin S.g) (c : ℤ_[p]) : constantCoeff (onePlusVarPow S k c) = 1 := by
  rw [onePlusVarPow, constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_Xi S k) (fun _ => constantCoeff_X k), constantCoeff_padicBinomialSeries]

theorem constantCoeff_multLeafGroupElement (a : padicRationalSpace p S.h) : constantCoeff (multLeafGroupElement S hgh a) = 1 := by
  rw [multLeafGroupElement, map_prod]
  simp [constantCoeff_onePlusVarPow]

theorem ainfExpMapScaled_mono_eq_multLeafGroupElement (hM : IsUnit (multLeafLinMatrix S hgh).det) (n : ℕ) (a : padicRationalSpace p S.h)
    (ha : a ∈ S.lat 0) :
    ainfExpMapScaled S hgh n (S.mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1) = multLeafGroupElement S hgh a := by
  have h1 : subst (scaledLogFamily S hgh n) (1 : S.PS) = 1 := by
    rw [← coe_substAlgHom (hasSubst_scaledLogFamily S hgh n), map_one]
  rw [ainfExpMapScaled_mono, h1, one_mul]
  apply eq_of_constantCoeff_eq_of_invariant_deriv_eq (c := fun i => S.ι (multLeafIntCoord S hgh a i))
  · rw [constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_scaledLogFamily S hgh n) (scaledLogFamily_const S hgh n),
      cc_expLin, constantCoeff_multLeafGroupElement]
  · intro i
    rw [th_expLin, key_pow_mul_sum_lin_eq_intCoord S hgh hM n a ha i]
  · intro i
    exact one_add_X_mul_pderiv_multLeafGroupElement S hgh a i

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
