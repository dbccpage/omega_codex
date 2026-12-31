import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.TaylorMaps.Coefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.Frobenius

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem hasSubst_const_X₂ (i : Fin S.g) : HasSubst (fun _ : Fin 1 => (X i : S.PS)) :=
  hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X i

theorem multiplicativePSeries_hasSubst : HasSubst (multiplicativePSeries S) :=
  hasSubst_of_constantCoeff_zero (multiplicativePSeries_const S)

theorem logOnePlusVar_subst_multiplicativePSeries (i : Fin S.g) :
    subst (multiplicativePSeries S) (logOnePlusVar S i) = C (p : Cp) * logOnePlusVar S i := by
  have hL : (mulFormalLog (Cp := Cp)) = logOneAddSeries := rfl
  have h1 := subst_one_add_X_pow_sub_one_logOneAddSeries (Cp := Cp) p (Fact.out : p.Prime).ne_zero
  have h2 := congrArg (subst (fun _ : Fin 1 => (X i : S.PS))) h1
  rw [subst_comp_subst_apply (hasSubst_one_add_X_pow_sub_one₂ p) (hasSubst_const_X₂ S i)] at h2
  rw [logOnePlusVar, subst_comp_subst_apply (hasSubst_const_X₂ S i) (multiplicativePSeries_hasSubst S), hL]
  have h3 : (fun _ : Fin 1 => subst (multiplicativePSeries S) (X i : S.PS)) =
      fun _ : Fin 1 => subst (fun _ : Fin 1 => (X i : S.PS))
        ((1 + X (0 : Fin 1)) ^ p - 1 : MvPowerSeries (Fin 1) Cp) := by
    funext s
    rw [subst_X (multiplicativePSeries_hasSubst S), ← coe_substAlgHom (hasSubst_const_X₂ S i), map_sub,
      map_pow, map_add, map_one, substAlgHom_X]
    rfl
  rw [h3, h2, ← coe_substAlgHom (hasSubst_const_X₂ S i), map_mul, coe_substAlgHom, subst_C]

theorem multLeafLogCoord_subst_multiplicativePSeries (j : Fin S.g) :
    subst (multiplicativePSeries S) (multLeafLogCoord S hgh j) = C (p : Cp) * multLeafLogCoord S hgh j := by
  rw [multLeafLogCoord, ← coe_substAlgHom (multiplicativePSeries_hasSubst S), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, coe_substAlgHom, subst_C, logOnePlusVar_subst_multiplicativePSeries]
  ring

theorem multiplicativePSeries_iterate_succ (k : ℕ) (i : Fin S.g) :
    S.powerSeriesFamilyIterate (multiplicativePSeries S) (k + 1) i = subst (S.powerSeriesFamilyIterate (multiplicativePSeries S) k) (multiplicativePSeries S i) := rfl

theorem constantCoeff_and_hasSubst_pSeries_iterate (k : ℕ) : ∀ i, constantCoeff (S.powerSeriesFamilyIterate (multiplicativePSeries S) k i) = 0 ∧
    HasSubst (S.powerSeriesFamilyIterate (multiplicativePSeries S) k) := by
  induction k with
  | zero => exact fun i => ⟨constantCoeff_X i, HasSubst.X⟩
  | succ k ih =>
    have hs : HasSubst (S.powerSeriesFamilyIterate (multiplicativePSeries S) k) := (ih ⟨0, by simp [W4Base.g]⟩).2
    have hc : ∀ i, constantCoeff (S.powerSeriesFamilyIterate (multiplicativePSeries S) (k + 1) i) = 0 := fun i => by
      rw [multiplicativePSeries_iterate_succ, constantCoeff_subst_eq_constantCoeff₂ hs (fun s => (ih s).1), multiplicativePSeries_const]
    exact fun i => ⟨hc i, hasSubst_of_constantCoeff_zero hc⟩

theorem hasSubst_multiplicativePSeries_iterate (k : ℕ) : HasSubst (S.powerSeriesFamilyIterate (multiplicativePSeries S) k) :=
  (constantCoeff_and_hasSubst_pSeries_iterate S k ⟨0, by simp [W4Base.g]⟩).2

theorem subst_C_mul_baseSeries {σ : Type*} {a : σ → S.PS} (ha : HasSubst a) (c : Cp) (f : MvPowerSeries σ Cp) :
    subst a (C c * f) = C c * subst a f := by
  rw [subst_mul ha, subst_C]

theorem subst_pSeries_iterate_multLeafLogCoord (k : ℕ) (j : Fin S.g) :
    subst (S.powerSeriesFamilyIterate (multiplicativePSeries S) k) (multLeafLogCoord S hgh j) = C ((p : Cp) ^ k) * multLeafLogCoord S hgh j := by
  induction k with
  | zero =>
    show subst (fun i => (X i : S.PS)) (multLeafLogCoord S hgh j) = _
    rw [subst_self, pow_zero, map_one, one_mul]; rfl
  | succ k ih =>
    have h : S.powerSeriesFamilyIterate (multiplicativePSeries S) (k + 1) = fun i => subst (S.powerSeriesFamilyIterate (multiplicativePSeries S) k) (multiplicativePSeries S i) := rfl
    rw [h, ← subst_comp_subst_apply (multiplicativePSeries_hasSubst S) (hasSubst_multiplicativePSeries_iterate S k),
      multLeafLogCoord_subst_multiplicativePSeries, subst_C_mul_baseSeries S (hasSubst_multiplicativePSeries_iterate S k), ih, ← mul_assoc, ← map_mul,
      pow_succ, mul_comm ((p : Cp) ^ k)]

theorem powMulLogFamily_powerSeriesFamilyIterate (m k : ℕ) (j : Fin S.g) :
    subst (S.powerSeriesFamilyIterate (multiplicativePSeries S) k) (powMulLogFamily S hgh m j) = powMulLogFamily S hgh (m + k) j := by
  rw [powMulLogFamily, subst_C_mul_baseSeries S (hasSubst_multiplicativePSeries_iterate S k), subst_pSeries_iterate_multLeafLogCoord, ← mul_assoc,
    ← map_mul, ← pow_add]
  rfl

theorem restrictedMonomial_powerSeriesFamilyIterate (m k : ℕ) (a : padicRationalSpace p S.h) :
    subst (S.powerSeriesFamilyIterate (multiplicativePSeries S) k) (restrictedMonomial S hgh m a) = restrictedMonomial S hgh (m + k) a := by
  rw [restrictedMonomial_eq, restrictedMonomial_eq, subst_comp_subst_apply (hasSubst_powMulLogFamily S hgh m)
    (hasSubst_multiplicativePSeries_iterate S k)]
  congr 1
  funext j
  exact powMulLogFamily_powerSeriesFamilyIterate S hgh m k j

def pIterateConstFamily (k : ℕ) : Fin S.g → MvPowerSeries (Fin S.g) S.PS :=
  fun i => mapConstCoeffSeries S (S.powerSeriesFamilyIterate (multiplicativePSeries S) k i)

theorem hasSubst_Q (k : ℕ) : HasSubst (pIterateConstFamily S k) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [pIterateConstFamily, mapConstCoeffSeries, constantCoeff_map, (constantCoeff_and_hasSubst_pSeries_iterate S k i).1, map_zero]

theorem shiftedTaylorHom_powerSeriesFamilyIterate (m k : ℕ) (f : S.PS) :
    subst (pIterateConstFamily S k) (shiftedTaylorHom S hgh m f) = shiftedTaylorHom S hgh (m + k) f := by
  rw [shiftedTaylorHom_apply, shiftedTaylorHom_apply, subst_comp_subst_apply (hasSubst_V S hgh m)
    (hasSubst_Q S k)]
  congr 1
  funext j
  have h := map_subst (h := (C : Cp →+* S.PS)) (hasSubst_multiplicativePSeries_iterate S k) (powMulLogFamily S hgh m j)
  rw [powMulLogFamily_powerSeriesFamilyIterate] at h
  exact h.symm

def pIterateQuotientFamily (k : ℕ) : Fin S.g → MvPowerSeries (Fin S.g) S.Ainf :=
  fun i => MvPowerSeries.map (algebraMap Cp S.Ainf) (S.powerSeriesFamilyIterate (multiplicativePSeries S) k i)

theorem hasSubst_B (k : ℕ) : HasSubst (pIterateQuotientFamily S k) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [pIterateQuotientFamily, constantCoeff_map, (constantCoeff_and_hasSubst_pSeries_iterate S k i).1, map_zero]

theorem levelTaylorOnQuotient_add (m k : ℕ) (x : S.Ainf) :
    levelTaylorOnQuotient S hgh (m + k) x = subst (pIterateQuotientFamily S k) (levelTaylorOnQuotient S hgh m x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, ← map_zero (MvPowerSeries.C (σ := Fin S.g)
      (R := S.Ainf)), subst_C, map_zero]
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz, subst_add (hasSubst_B S k)]
  | single a f =>
    have h1 := levelTaylorOnQuotient_mono S hgh (m + k) a f
    have h2 := levelTaylorOnQuotient_mono S hgh m a f
    rw [W4Base.mono] at h1 h2
    rw [h1, h2, subst_mul (hasSubst_B S k), subst_mul (hasSubst_B S k), subst_C]
    have e1 : subst (pIterateQuotientFamily S k) (MvPowerSeries.map (algebraMap Cp S.Ainf) (restrictedMonomial S hgh m a)) =
        MvPowerSeries.map (algebraMap Cp S.Ainf) (restrictedMonomial S hgh (m + k) a) := by
      rw [← restrictedMonomial_powerSeriesFamilyIterate, map_subst (hasSubst_multiplicativePSeries_iterate S k)]
      rfl
    have e2 : subst (pIterateQuotientFamily S k) (monoZeroShiftedTaylor S hgh m f) = monoZeroShiftedTaylor S hgh (m + k) f := by
      simp only [monoZeroShiftedTaylor, RingHom.comp_apply]
      rw [← shiftedTaylorHom_powerSeriesFamilyIterate, map_subst (hasSubst_Q S k)]
      congr 1
    rw [e1, e2]

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
