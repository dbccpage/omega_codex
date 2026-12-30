import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.TaylorMaps.LevelChange

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

def taylorIdentityOnMonoZero (n : ℕ) : Prop :=
  ∀ f : S.PS, MvPowerSeries.map (substAlgHom (hasSubst_powMulLogFamily S hgh n)).toRingHom
    (shiftedTaylorHom S hgh n f) = mulTaylorRingHom (MvPowerSeries.subst (powMulLogFamily S hgh n) f)

theorem substAlgHom_powMulLogFamily_apply (n : ℕ) (g : S.PS) :
    (substAlgHom (hasSubst_powMulLogFamily S hgh n)).toRingHom g = MvPowerSeries.subst (powMulLogFamily S hgh n) g := by
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]

theorem levelRestrictionHom_mono0 (n : ℕ) (g : S.PS) :
    levelRestrictionHom S hgh n (S.mono 0 g) = MvPowerSeries.subst (powMulLogFamily S hgh n) g := by
  rw [← ainfExpMapScaled_eq_levelRestrictionHom, ainfExpMapScaled_mono_zero]

theorem levelRestrictionHom_m0 (n : ℕ) :
    (levelRestrictionHom S hgh n).comp (monoZeroRingHom S) = (substAlgHom (hasSubst_powMulLogFamily S hgh n)).toRingHom := by
  ext g : 1
  rw [RingHom.comp_apply, monoZeroRingHom_apply, levelRestrictionHom_mono0, substAlgHom_powMulLogFamily_apply]

theorem levelRestrictionHom_alg (n : ℕ) :
    (levelRestrictionHom S hgh n).comp (algebraMap Cp S.Ainf) = (C : Cp →+* S.PS) := by
  ext c : 1
  rw [RingHom.comp_apply, ← monoZeroRingHom_C, monoZeroRingHom_apply, levelRestrictionHom_mono0, subst_C]

theorem map_substAlgHom_mapConstCoeffSeries (n : ℕ) (g : S.PS) :
    MvPowerSeries.map (substAlgHom (hasSubst_powMulLogFamily S hgh n)).toRingHom (mapConstCoeffSeries S g) =
      mapConstCoeffSeries S g := by
  ext I : 1
  rw [coeff_map, mapConstCoeffSeries, coeff_map, substAlgHom_powMulLogFamily_apply, subst_C]

theorem mul_taylor_restricted_monomial (n : ℕ) (hID : taylorIdentityOnMonoZero S hgh n) (a : padicRationalSpace p S.h) :
    mulTaylorRingHom (restrictedMonomial S hgh n a) = C (restrictedMonomial S hgh n a) * mapConstCoeffSeries S (restrictedMonomial S hgh n a) := by
  have h := hID (S.expLin (S.lin a))
  rw [shiftedTaylorHom_exp, map_mul, map_C, map_substAlgHom_mapConstCoeffSeries, substAlgHom_powMulLogFamily_apply, ← restrictedMonomial_eq] at h
  exact h.symm

theorem k_tau (n : ℕ) (hID : taylorIdentityOnMonoZero S hgh n) (x : S.Ainf) :
    MvPowerSeries.map (levelRestrictionHom S hgh n) (levelTaylorOnQuotient S hgh n x) = mulTaylorRingHom (levelRestrictionHom S hgh n x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add y z hy hz => simp only [map_add, hy, hz]
  | single a f =>
    have h := levelTaylorOnQuotient_mono S hgh n a f
    rw [W4Base.mono] at h
    rw [h, map_mul, map_mul, map_C, monoZeroShiftedTaylor, RingHom.comp_apply, MvPowerSeries.map_map,
      MvPowerSeries.map_map, levelRestrictionHom_m0, levelRestrictionHom_alg, hID]
    have hk1 : levelRestrictionHom S hgh n (S.mono a 1) = restrictedMonomial S hgh n a := by
      rw [restrictedMonomial, ainfExpMapScaled_eq_levelRestrictionHom]
    rw [hk1, ← mapConstCoeffSeries, ← mul_taylor_restricted_monomial S hgh n hID, ← map_mul]
    congr 1
    have e1 : (Ideal.Quotient.mk (Ideal.span S.rel)) (AddMonoidAlgebra.single a f) =
        S.mono 0 f * S.mono a 1 := by
      rw [mono_mul_mono_eq, zero_add, mul_one]; rfl
    rw [e1, map_mul, levelRestrictionHom_mono0, hk1]

theorem coeff_k_tau (n : ℕ) (hID : taylorIdentityOnMonoZero S hgh n) (x : S.Ainf)
    (I : Fin S.g →₀ ℕ) :
    ainfExpMapScaled S hgh n (coeff I (levelTaylorOnQuotient S hgh n x)) = groupLawTaylorCoeff S I (ainfExpMapScaled S hgh n x) := by
  rw [ainfExpMapScaled_eq_levelRestrictionHom, ainfExpMapScaled_eq_levelRestrictionHom, ← coeff_map, k_tau S hgh n hID, coeff_mulTaylorRingHom]
  rfl

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
