import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.TaylorMaps.Defs

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem choose_fact (k j : ℕ) :
    (((k + j).choose j : ℕ) : Cp) * (1 / ((k + j).factorial : Cp)) =
      (1 / (j.factorial : Cp)) * (1 / (k.factorial : Cp)) := by
  have h1 : ((k + j).factorial : Cp) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (j.factorial : Cp) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : (k.factorial : Cp) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have key : (((k + j).choose j : ℕ) : Cp) * (k.factorial : Cp) * (j.factorial : Cp) =
      ((k + j).factorial : Cp) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k j
  have h0 : (((k + j).choose j : ℕ) : Cp) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left _ _)).ne'
  rw [← key]
  field_simp

theorem hs_exp (lam : Fin S.g → Cp) (J : Fin S.g →₀ ℕ) :
    mvHasseDerivCommRing J (S.expLin lam) = (C (coeff J (S.expLin lam)) : S.PS) * S.expLin lam := by
  ext K
  rw [coeff_hs, coeff_C_mul]
  rw [aedeca_coeff_expLin, aedeca_coeff_expLin, aedeca_coeff_expLin]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finsupp.add_apply]
  rw [show ∀ x : Cp, (((K i + J i).choose (J i) : ℕ) : Cp) * (x / ((K i + J i).factorial : Cp)) =
      x * ((((K i + J i).choose (J i) : ℕ) : Cp) * (1 / ((K i + J i).factorial : Cp))) from
      fun x => by ring, choose_fact, pow_add]
  ring

theorem addTaylorRingHom_exp (lam : Fin S.g → Cp) :
    addTaylorRingHom (S.expLin lam) = C (S.expLin lam) * mapConstCoeffSeries S (S.expLin lam) := by
  ext J : 1
  rw [coeff_addTaylorRingHom, hs_exp, coeff_C_mul, coeff_map, mul_comm]

theorem subst_mapC (n : ℕ) (f : S.PS) :
    MvPowerSeries.subst (constLogShiftFamily S hgh n) (mapConstCoeffSeries S f) =
      mapConstCoeffSeries S (MvPowerSeries.subst (powMulLogFamily S hgh n) f) := by
  rw [mapConstCoeffSeries, map_subst (hasSubst_powMulLogFamily S hgh n)]
  rfl

theorem shiftedTaylorHom_exp (n : ℕ) (lam : Fin S.g → Cp) :
    shiftedTaylorHom S hgh n (S.expLin lam) =
      C (S.expLin lam) * mapConstCoeffSeries S (MvPowerSeries.subst (powMulLogFamily S hgh n) (S.expLin lam)) := by
  rw [shiftedTaylorHom_apply, addTaylorRingHom_exp, subst_mul (hasSubst_V S hgh n), subst_C,
    subst_mapC]

theorem restrictedMonomial_eq (n : ℕ) (a : padicRationalSpace p S.h) :
    restrictedMonomial S hgh n a = MvPowerSeries.subst (powMulLogFamily S hgh n) (S.expLin (S.lin a)) := by
  rw [restrictedMonomial, ainfExpMapScaled, levelTaylor_Psi_mono, one_mul]
  rfl

theorem monomialTaylorMonoidHom_T (n : ℕ) {t : padicRationalSpace p S.h} (ht : t ∈ S.T) :
    C (S.mono t 1) * MvPowerSeries.map (algebraMap Cp S.Ainf) (restrictedMonomial S hgh n t) =
      monoZeroShiftedTaylor S hgh n (S.expLin (S.lin t)) := by
  rw [monoZeroShiftedTaylor, RingHom.comp_apply, shiftedTaylorHom_exp, map_mul, mono_one_eq_mono_zero_expLin S ht, map_C,
    monoZeroRingHom_apply, mapConstCoeffSeries, MvPowerSeries.map_map, ← restrictedMonomial_eq]
  rfl

theorem levelTaylorOnGroupAlgebra_rel (n : ℕ) : Ideal.span S.rel ≤ RingHom.ker (levelTaylorOnGroupAlgebra S hgh n) := by
  rw [Ideal.span_le]
  rintro x ⟨t, ht, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, levelTaylorOnGroupAlgebra_single, levelTaylorOnGroupAlgebra_single,
    map_one, one_mul, monomialTaylorMonoidHom_T S hgh n ht, restrictedMonomial_zero, mono_zero_one, map_one,
    map_one, mul_one, mul_one, sub_self]

def levelTaylorOnQuotient (n : ℕ) : S.Ainf →+* MvPowerSeries (Fin S.g) S.Ainf :=
  Ideal.Quotient.lift (Ideal.span S.rel) (levelTaylorOnGroupAlgebra S hgh n) fun _ hx => levelTaylorOnGroupAlgebra_rel S hgh n hx

theorem levelTaylorOnQuotient_mono (n : ℕ) (a : padicRationalSpace p S.h) (f : S.PS) :
    levelTaylorOnQuotient S hgh n (S.mono a f) =
      monoZeroShiftedTaylor S hgh n f * (C (S.mono a 1) * MvPowerSeries.map (algebraMap Cp S.Ainf)
        (restrictedMonomial S hgh n a)) := by
  rw [← levelTaylorOnGroupAlgebra_single]
  exact Ideal.Quotient.lift_mk _ _ _

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
