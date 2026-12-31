import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.BinomialUnits

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem ainf_ext {M : Type*} [AddCommGroup M] (F H : S.Ainf →+ M)
    (h : ∀ a f, F (S.mono a f) = H (S.mono a f)) (x : S.Ainf) : F x = H x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single a f => exact h a f

theorem multLeafDerivation_apply (f : S.PS) :
    multLeafDerivation S hgh f = ∑ i, C (multLeafMaxCoeff S hgh) * multLeafNormalizedCoeff S hgh i * pderiv (R := Cp) i f := by
  classical
  have hs : ∀ s : Finset (Fin S.g), (∑ i ∈ s, multLeafNormalizedCoeff S hgh i • powerSeriesPartialDeriv (C' := Cp) i :
      Derivation Cp S.PS S.PS) f = ∑ i ∈ s, multLeafNormalizedCoeff S hgh i * pderiv (R := Cp) i f := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, Derivation.add_apply, ih,
        Derivation.smul_apply, smul_eq_mul]
      rfl
  rw [multLeafDerivation, Derivation.smul_apply, smul_eq_mul, vectorFieldDerivation, hs, Finset.mul_sum]
  simp_rw [mul_assoc]

theorem multLeafDerivation_C_mul (c : Cp) (f : S.PS) : multLeafDerivation S hgh (C c * f) = C c * multLeafDerivation S hgh f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have : multLeafDerivation S hgh (C c) = 0 := (multLeafDerivation S hgh).map_algebraMap c
  rw [this, mul_zero, add_zero]

theorem multLeafDerivation_subst {a : Fin S.g → S.PS} (ha : HasSubst a)
    (ha0 : ∀ s, constantCoeff (a s) = 0) (f : S.PS) :
    multLeafDerivation S hgh (subst a f) = ∑ j, subst a (pderiv (R := Cp) j f) * multLeafDerivation S hgh (a j) := by
  rw [multLeafDerivation_apply]
  simp_rw [restriction_chain ha ha0, multLeafDerivation_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem multLeafDerivation_multLeafLogCoord (hds : invariantDerivationLaws S hgh) (hd : S.d = 0) (j : Fin S.g) :
    multLeafDerivation S hgh (multLeafLogCoord S hgh j) = if j = 0 then 1 else 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h1, h2, _⟩ := hds hd
  induction j using Fin.cases with
  | zero => rw [if_pos rfl]; exact h1
  | succ l => rw [if_neg (Fin.succ_ne_zero l)]; exact h2 l

theorem ainfExpMapScaled_ainfDerivation (hds : invariantDerivationLaws S hgh) (hd : S.d = 0) (n : ℕ) (x : S.Ainf) :
    ainfExpMapScaled S hgh n (ainfDerivation S n x) = multLeafDerivation S hgh (ainfExpMapScaled S hgh n x) := by
  let F : S.Ainf →+ S.PS := (restrictionRingHom S hgh n).toAddMonoidHom.comp (ainfDerivation S n)
  let H : S.Ainf →+ S.PS :=
    (multLeafDerivation S hgh).toLinearMap.toAddMonoidHom.comp (restrictionRingHom S hgh n).toAddMonoidHom
  have hFH := ainf_ext S F H (fun a f => ?_) x
  · simpa [F, H, ainfExpMapScaled_eq_restrictionRingHom] using hFH
  show restrictionRingHom S hgh n (ainfDerivation S n (S.mono a f)) = multLeafDerivation S hgh (restrictionRingHom S hgh n (S.mono a f))
  rw [← ainfExpMapScaled_eq_restrictionRingHom, ← ainfExpMapScaled_eq_restrictionRingHom, ainfDerivation_mono, ainfExpMapScaled_eq_subst_scaledLogFamily, ainfExpMapScaled_eq_subst_scaledLogFamily,
    restriction_Psi_mono, restriction_Psi_mono,
    multLeafDerivation_subst S hgh (hasSubst_scaledLogFamily S hgh n) (scaledLogFamily_const S hgh n),
    Finset.sum_eq_single (0 : Fin S.g)]
  · rw [scaledLogFamily, multLeafDerivation_C_mul, multLeafDerivation_multLeafLogCoord S hgh hds hd, if_pos rfl, mul_one,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_pderiv_exp]
    have hlin : S.lin a 0 = S.be a := by simp [W4Base.lin]
    have h2 : C ((p : Cp) ^ n) * (C (S.be a) * f + pderiv (R := Cp) 0 f) * S.expLin (S.lin a) =
        C ((p : Cp) ^ n) * (f * (C (S.lin a 0) * S.expLin (S.lin a)) +
          S.expLin (S.lin a) * pderiv (R := Cp) 0 f) := by
      rw [hlin]; ring
    rw [h2, subst_mul (hasSubst_scaledLogFamily S hgh n), subst_C]
    ring
  · intro j _ hj
    rw [scaledLogFamily, multLeafDerivation_C_mul, multLeafDerivation_multLeafLogCoord S hgh hds hd, if_neg hj, mul_zero, mul_zero]
  · simp

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
