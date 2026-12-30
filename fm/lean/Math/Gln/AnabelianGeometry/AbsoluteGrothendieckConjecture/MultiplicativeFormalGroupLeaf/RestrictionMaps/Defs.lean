import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.ExpLogSeries

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

def baseScaledLogFamily (n : ℕ) : Fin (rankOneBase P).g → MvPowerSeries (Fin 1) Cp :=
  fun _ => MvPowerSeries.C ((p : Cp) ^ n) * logOneAddSeries

theorem hasSubst_baseScaledLogFamily (n : ℕ) : MvPowerSeries.HasSubst (baseScaledLogFamily P n) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => logOneAddSeries_smul_const _

def baseScaledLogSubst (n : ℕ) : (rankOneBase P).PS →+* MvPowerSeries (Fin 1) Cp :=
  (MvPowerSeries.substAlgHom (hasSubst_baseScaledLogFamily P n)).toRingHom

theorem baseScaledLogSubst_apply (n : ℕ) (f : (rankOneBase P).PS) :
    baseScaledLogSubst P n f = MvPowerSeries.subst (baseScaledLogFamily P n) f := by
  rw [baseScaledLogSubst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom]

def expMulLogCharacter (n : ℕ) : Multiplicative (padicRationalSpace p (rankOneBase P).h) →* MvPowerSeries (Fin 1) Cp where
  toFun a := expMulLog ((p : Cp) ^ n * (rankOneBase P).c 0 (Multiplicative.toAdd a))
  map_one' := by
    rw [toAdd_one, map_zero, mul_zero, expMulLog_zero]
  map_mul' a b := by
    rw [toAdd_mul, map_add, mul_add, expMulLog_add]

def groupAlgebraRestriction (n : ℕ) : AddMonoidAlgebra (rankOneBase P).PS (padicRationalSpace p (rankOneBase P).h) →+*
    MvPowerSeries (Fin 1) Cp :=
  AddMonoidAlgebra.liftNCRingHom (baseScaledLogSubst P n) (expMulLogCharacter P n) fun _ _ => Commute.all _ _

theorem groupAlgebraRestriction_single (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h) (f : (rankOneBase P).PS) :
    groupAlgebraRestriction P n (AddMonoidAlgebra.single a f) =
      baseScaledLogSubst P n f * expMulLogCharacter P n (Multiplicative.ofAdd a) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

instance subsingleton_fin_rankOneBase : Subsingleton (Fin (rankOneBase P).g) :=
  inferInstanceAs (Subsingleton (Fin 1))

theorem expLin_eq (t : padicRationalSpace p (rankOneBase P).h) :
    (rankOneBase P).expLin ((rankOneBase P).lin t) =
      PowerSeries.subst (MvPowerSeries.X (0 : Fin (rankOneBase P).g) : (rankOneBase P).PS)
        (PowerSeries.rescale ((rankOneBase P).c 0 t) (PowerSeries.exp Cp)) := by
  ext I
  rw [exp_coeff]
  show ∏ i : Fin 1, (rankOneBase P).lin t i ^ (I i) / ((I i).factorial : Cp) = _
  rw [Fin.prod_univ_one]
  congr 2
  show (rankOneBase P).be t = _
  show ∑ j : Fin 1, (rankOneBase P).c j t * (rankOneBase P).ta j = _
  rw [Fin.sum_univ_one]
  show _ * 1 = _
  exact mul_one _

theorem baseScaledLogSubst_expLin (n : ℕ) (t : padicRationalSpace p (rankOneBase P).h) :
    baseScaledLogSubst P n ((rankOneBase P).expLin ((rankOneBase P).lin t)) =
      expMulLog ((p : Cp) ^ n * (rankOneBase P).c 0 t) := by
  rw [baseScaledLogSubst_apply, expLin_eq, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X (0 : Fin (rankOneBase P).g)).const
      (hasSubst_baseScaledLogFamily P n)]
  simp only [MvPowerSeries.subst_X (hasSubst_baseScaledLogFamily P n)]
  rw [← PowerSeries.subst_def]
  exact subst_C_mul_logOneAddSeries_exp _ _

theorem span_rel_le_ker_groupAlgebraRestriction (n : ℕ) : Ideal.span (rankOneBase P).rel ≤ RingHom.ker (groupAlgebraRestriction P n) := by
  rw [Ideal.span_le]
  rintro y ⟨t, -, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, groupAlgebraRestriction_single, groupAlgebraRestriction_single,
    baseScaledLogSubst_expLin, map_one, ofAdd_zero, map_one, one_mul, mul_one, sub_eq_zero]
  rfl

def levelRestriction (n : ℕ) : (rankOneBase P).Ainf →+* MvPowerSeries (Fin 1) Cp :=
  Ideal.Quotient.lift _ (groupAlgebraRestriction P n) fun _ hx => RingHom.mem_ker.mp (span_rel_le_ker_groupAlgebraRestriction P n hx)

theorem levelRestriction_mono₂ (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h) (f : (rankOneBase P).PS) :
    levelRestriction P n ((rankOneBase P).mono a f) =
      expMulLog ((p : Cp) ^ n * P.ιq (a ⟨0, Nat.zero_lt_one⟩)) *
        MvPowerSeries.subst (fun _ => MvPowerSeries.C ((p : Cp) ^ n) * logOneAddSeries) f := by
  rw [W4Base.mono, levelRestriction, Ideal.Quotient.lift_mk, groupAlgebraRestriction_single, mul_comm,
    baseScaledLogSubst_apply]
  rfl

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps
