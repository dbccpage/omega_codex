import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionIdentities.Derivation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MultiplicativeFormalGroup.Basic

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG

noncomputable section

section Series

variable {Cp : Type} [Field Cp] [CharZero Cp]

theorem coeff_powerSeries_subst_X {ι : Type} [Subsingleton ι] [DecidableEq ι] (s : ι)
    (u : PowerSeries Cp) (I : ι →₀ ℕ) :
    MvPowerSeries.coeff I (PowerSeries.subst (MvPowerSeries.X s : MvPowerSeries ι Cp) u) =
      PowerSeries.coeff (I s) u := by
  rw [PowerSeries.coeff_subst_single, if_pos]
  exact Finsupp.ext fun i => by rw [Subsingleton.elim i s] <;> simp

theorem eq_substX {ι : Type} [Subsingleton ι] [DecidableEq ι] (s : ι)
    (f : MvPowerSeries ι Cp) :
    f = PowerSeries.subst (MvPowerSeries.X s : MvPowerSeries ι Cp)
      (PowerSeries.mk fun k => MvPowerSeries.coeff (Finsupp.single s k) f) := by
  ext I
  rw [coeff_powerSeries_subst_X, PowerSeries.coeff_mk]
  have hI : Finsupp.single s (I s) = I :=
    Finsupp.ext fun i => by rw [Subsingleton.elim i s] <;> simp
  rw [hI]

theorem pderiv_substX {ι : Type} [Subsingleton ι] [DecidableEq ι] (s : ι)
    (u : PowerSeries Cp) :
    CompatibilityTheory.MvPowerSeries.pderiv (R := Cp) s (PowerSeries.subst (MvPowerSeries.X s : MvPowerSeries ι Cp) u) =
      PowerSeries.subst (MvPowerSeries.X s : MvPowerSeries ι Cp)
        (CompatibilityTheory.PowerSeries.derivative Cp u) := by
  ext I
  rw [MvPowerSeries.coeff_pderiv, coeff_powerSeries_subst_X, coeff_powerSeries_subst_X,
    PowerSeries.coeff_derivative, Finsupp.add_apply, Finsupp.single_eq_same]

theorem subst_substX {ι τ : Type} (s : ι) (w : MvPowerSeries τ Cp)
    (hb : MvPowerSeries.HasSubst (fun _ : ι => w)) (u : PowerSeries Cp) :
    MvPowerSeries.subst (fun _ : ι => w)
      (PowerSeries.subst (MvPowerSeries.X s : MvPowerSeries ι Cp) u) =
      PowerSeries.subst w u := by
  rw [PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X s).const hb]
  simp only [MvPowerSeries.subst_X hb]
  rw [← PowerSeries.subst_def]

end Series

section Ds

variable {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp]

theorem powerSeries_hasSubst_X_zero : PowerSeries.HasSubst (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) Cp) :=
  PowerSeries.HasSubst.X 0

theorem mulInvariantDerivation_subst_X (u : PowerSeries Cp) :
    mulInvariantDerivation (PowerSeries.subst (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) Cp) u) =
      PowerSeries.subst (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) Cp)
        ((1 + PowerSeries.X) * CompatibilityTheory.PowerSeries.derivative Cp u) := by
  rw [mulInvariantDerivation_apply, pderiv_substX]
  conv_rhs => rw [← PowerSeries.coe_substAlgHom powerSeries_hasSubst_X_zero, map_mul, map_add, map_one,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X powerSeries_hasSubst_X_zero]

theorem mulInvariantDerivation_expMulLog (c : Cp) : mulInvariantDerivation (expMulLog c) = MvPowerSeries.C c * expMulLog c := by
  rw [expMulLog_eq, mulInvariantDerivation_subst_X, one_add_X_mul_derivative_expMulLogPowerSeries, ← PowerSeries.coe_substAlgHom powerSeries_hasSubst_X_zero, map_mul,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_C]

theorem mulInvariantDerivation_subst_C_mul_logOneAddSeries (q : Cp) (u : PowerSeries Cp) :
    mulInvariantDerivation (PowerSeries.subst (MvPowerSeries.C q * logOneAddSeries (Cp := Cp)) u) =
      MvPowerSeries.C q *
        PowerSeries.subst (MvPowerSeries.C q * logOneAddSeries (Cp := Cp)) (CompatibilityTheory.PowerSeries.derivative Cp u) := by
  have hv : PowerSeries.HasSubst (PowerSeries.C q * PowerSeries.log Cp) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [map_mul, PowerSeries.constantCoeff_log, mul_zero])
  have hw : MvPowerSeries.C q * logOneAddSeries (Cp := Cp) =
      PowerSeries.subst (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) Cp)
        (PowerSeries.C q * PowerSeries.log Cp) := by
    rw [logOneAddSeries_eq, ← PowerSeries.coe_substAlgHom powerSeries_hasSubst_X_zero, map_mul, PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
  rw [hw, ← PowerSeries.subst_comp_subst_apply hv powerSeries_hasSubst_X_zero,
    ← PowerSeries.subst_comp_subst_apply hv powerSeries_hasSubst_X_zero, mulInvariantDerivation_subst_X,
    PowerSeries.derivative_subst hv]
  have hl : CompatibilityTheory.PowerSeries.derivative Cp (PowerSeries.C q * PowerSeries.log Cp) =
      PowerSeries.C q * CompatibilityTheory.PowerSeries.derivative Cp (PowerSeries.log Cp) := by
    rw [← PowerSeries.smul_eq_C_mul, Derivation.map_smul, PowerSeries.smul_eq_C_mul]
  have key : (1 + PowerSeries.X) * ((CompatibilityTheory.PowerSeries.derivative Cp u).subst
      (PowerSeries.C q * PowerSeries.log Cp) *
        CompatibilityTheory.PowerSeries.derivative Cp (PowerSeries.C q * PowerSeries.log Cp)) =
      PowerSeries.C q * (CompatibilityTheory.PowerSeries.derivative Cp u).subst
        (PowerSeries.C q * PowerSeries.log Cp) := by
    rw [hl]
    linear_combination (PowerSeries.C q * (CompatibilityTheory.PowerSeries.derivative Cp u).subst
      (PowerSeries.C q * PowerSeries.log Cp)) * one_add_X_mul_dlog (Cp := Cp)
  rw [key, ← PowerSeries.coe_substAlgHom powerSeries_hasSubst_X_zero, map_mul, PowerSeries.coe_substAlgHom, PowerSeries.subst_C]

end Ds

section Base

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

theorem rankOneBase_be_apply (a : padicRationalSpace p (rankOneBase P).h) :
    (rankOneBase P).be a = P.ιq (a ⟨0, Nat.zero_lt_one⟩) := by
  show ∑ j : Fin 1, (rankOneBase P).c j a * (rankOneBase P).ta j = _
  rw [Fin.sum_univ_one]
  exact mul_one _

theorem levelRestriction_ainfDerivation_mono (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h) (f : (rankOneBase P).PS) :
    levelRestriction P n (ainfDerivation (rankOneBase P) n ((rankOneBase P).mono a f)) =
      mulInvariantDerivation (levelRestriction P n ((rankOneBase P).mono a f)) := by
  have hs : MvPowerSeries.HasSubst
      (fun _ : Fin (rankOneBase P).g => MvPowerSeries.C ((p : Cp) ^ n) * logOneAddSeries) :=
    hasSubst_baseScaledLogFamily P n
  obtain ⟨u, rfl⟩ : ∃ u : PowerSeries Cp,
      f = PowerSeries.subst (MvPowerSeries.X (0 : Fin (rankOneBase P).g) : (rankOneBase P).PS) u :=
    ⟨_, eq_substX _ f⟩
  rw [ainfDerivation_mono, levelRestriction_mono₂, levelRestriction_mono₂, pderiv_substX, MvPowerSeries.subst_mul hs,
    MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_C,
    MvPowerSeries.subst_C, subst_substX _ _ hs, subst_substX _ _ hs,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, mulInvariantDerivation_expMulLog, mulInvariantDerivation_subst_C_mul_logOneAddSeries, rankOneBase_be_apply,
    map_mul]
  ring

theorem levelRestriction_ainfDerivation (n : ℕ) (x : (rankOneBase P).Ainf) :
    levelRestriction P n (ainfDerivation (rankOneBase P) n x) = mulInvariantDerivation (levelRestriction P n x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | single a f => exact levelRestriction_ainfDerivation_mono P n a f

end Base

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities
