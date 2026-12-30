import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.ExponentialIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.HasseDerivatives.TaylorMapComparison

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy MvPowerSeries

noncomputable section

variable {Cp : Type} [Field Cp] [CharZero Cp]

theorem expMulLog_one : expMulLog (1 : Cp) = 1 + X 0 := by
  ext t
  rw [expMulLog_coeff, map_add, coeff_one, coeff_X]
  obtain ⟨k, rfl⟩ : ∃ k, t = Finsupp.single 0 k := ⟨t 0, (oneVarExponent_apply t).symm⟩
  rw [Finsupp.single_eq_same]
  have h1 : ((descPochhammer Cp k).eval (1 : Cp)) = ((Nat.descFactorial 1 k : ℕ) : Cp) := by
    have := descPochhammer_eval_eq_descFactorial Cp 1 k
    simpa using this
  rw [h1]
  rcases k with _ | _ | k
  · simp only [Finsupp.single_zero]
    have hb : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro h
      have := congrArg (fun s : Fin 1 →₀ ℕ => s 0) h
      simp at this
    rw [if_neg hb]
    simp
  · simp
  · have h0 : Nat.descFactorial 1 (k + 2) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have ha : (Finsupp.single (0 : Fin 1) (k + 2)) ≠ 0 := by
      intro h
      have := congrArg (fun s : Fin 1 →₀ ℕ => s 0) h
      simp at this
    have hb : (Finsupp.single (0 : Fin 1) (k + 2)) ≠ Finsupp.single 0 1 := by
      intro h
      have := congrArg (fun s : Fin 1 →₀ ℕ => s 0) h
      simp at this
    rw [h0, if_neg ha, if_neg hb]
    simp

def expDivSubOne (q : Cp) : MvPowerSeries (Fin 1) Cp := expScaledSeriesOneVar q⁻¹ - 1

theorem expDivSubOne_const (q : Cp) : constantCoeff (expDivSubOne q) = 0 := by
  rw [expDivSubOne, map_sub, ← coeff_zero_eq_constantCoeff_apply, expScaledSeriesOneVar_coeff, map_one]
  simp

theorem hasSubst_v (q : Cp) : HasSubst (fun _ : Fin 1 => expDivSubOne q) :=
  hasSubst_of_constantCoeff_zero fun _ => expDivSubOne_const q

theorem hasSubst_map_C_p_pow_mul_logOneAddSeries (p : ℕ) (n : ℕ) :
    HasSubst (fun _ : Fin 1 => map (C : Cp →+* MvPowerSeries (Fin 1) Cp) (C ((p : Cp) ^ n) * logOneAddSeries)) :=
  hasSubst_of_constantCoeff_zero fun _ => by
    rw [constantCoeff_map, logOneAddSeries_smul_const, map_zero]

def scaledLogHasseExpansion (p : ℕ) (n : ℕ) :
    MvPowerSeries (Fin 1) Cp →+* MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) Cp) where
  toFun g := subst (fun _ : Fin 1 => map (C : Cp →+* MvPowerSeries (Fin 1) Cp) (C ((p : Cp) ^ n) * logOneAddSeries))
    (map (scaledLogSubst p n) (addTaylor g))
  map_one' := by
    rw [map_one, map_one,
      ← map_one (C : MvPowerSeries (Fin 1) Cp →+* MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) Cp)),
      subst_C]
  map_mul' a b := by
    rw [map_mul addTaylor a b, map_mul (map (scaledLogSubst p n)), subst_mul (hasSubst_map_C_p_pow_mul_logOneAddSeries p n)]
  map_zero' := by
    rw [map_zero, map_zero,
      ← map_zero (C : MvPowerSeries (Fin 1) Cp →+* MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) Cp)),
      subst_C, map_zero]
  map_add' a b := by
    rw [map_add, map_add, subst_add (hasSubst_map_C_p_pow_mul_logOneAddSeries p n)]

theorem scaledLogHasseExpansion_apply (p : ℕ) (n : ℕ) (g : MvPowerSeries (Fin 1) Cp) :
    scaledLogHasseExpansion p n g = subst (fun _ : Fin 1 =>
      map (C : Cp →+* MvPowerSeries (Fin 1) Cp) (C ((p : Cp) ^ n) * logOneAddSeries))
        (map (scaledLogSubst p n) (addTaylor g)) := rfl

theorem addTaylor_C₂ (a : Cp) : addTaylor (C a : MvPowerSeries (Fin 1) Cp) = C (C a) := by
  ext t : 1
  rw [addTaylor_coeff, coeff_C]
  split_ifs with h
  · subst h
    simp [seriesHasseDeriv_zero]
  · have h0 : t 0 ≠ 0 := fun h' => h (Finsupp.ext fun i => by fin_cases i; simpa using h')
    ext u
    rw [seriesHasseDeriv_coeff, coeff_C, if_neg, mul_zero, map_zero]
    intro h2
    have := congrArg (fun s : Fin 1 →₀ ℕ => s 0) h2
    simp at this
    omega

theorem scaledLogHasseExpansion_C (p : ℕ) (n : ℕ) (a : Cp) : scaledLogHasseExpansion p n (C a) = C (C a) := by
  rw [scaledLogHasseExpansion_apply, addTaylor_C₂, map_C, scaledLogSubst_C, subst_C]

theorem scaledLogSubst_ex_inv (p : ℕ) (n : ℕ) (hq : (p : Cp) ^ n ≠ 0) :
    scaledLogSubst p n (expScaledSeriesOneVar ((p : Cp) ^ n)⁻¹) = 1 + X 0 := by
  rw [scaledLogSubst_apply]
  show subst (fun _ : Fin 1 => C ((p : Cp) ^ n) * logOneAddSeries) _ = _
  rw [expScaledSeriesOneVar_subst, mul_inv_cancel₀ hq, expMulLog_one]

theorem scaledLogHasseExpansion_v (p : ℕ) (n : ℕ) (hq : (p : Cp) ^ n ≠ 0) :
    scaledLogHasseExpansion p n (expDivSubOne ((p : Cp) ^ n)) = mulGroupLawNestedSeries := by
  have hs : HasSubst (fun _ : Fin 1 => C ((p : Cp) ^ n) * (logOneAddSeries : MvPowerSeries (Fin 1) Cp)) :=
    hasSubst_of_constantCoeff_zero fun _ => logOneAddSeries_smul_const _
  have hks : (scaledLogSubst p n).comp (C : Cp →+* MvPowerSeries (Fin 1) Cp) = C :=
    RingHom.ext fun r => scaledLogSubst_C p n r
  have h2 := map_subst hs (h := (C : Cp →+* MvPowerSeries (Fin 1) Cp)) (expScaledSeriesOneVar ((p : Cp) ^ n)⁻¹)
  rw [expScaledSeriesOneVar_subst, mul_inv_cancel₀ hq, expMulLog_one] at h2
  rw [expDivSubOne, map_sub, map_one, scaledLogHasseExpansion_apply, addTaylor_ex,
    map_mul (map (scaledLogSubst p n)) (C (expScaledSeriesOneVar ((p : Cp) ^ n)⁻¹)) (map C (expScaledSeriesOneVar ((p : Cp) ^ n)⁻¹)),
    map_C, map_map, hks, subst_mul (hasSubst_map_C_p_pow_mul_logOneAddSeries p n), subst_C, ← h2, scaledLogSubst_ex_inv p n hq]
  simp only [map_add, map_one, map_X, mulGroupLawNestedSeries]
  ring

theorem scaledLogSubst_v (p : ℕ) (n : ℕ) (hq : (p : Cp) ^ n ≠ 0) (f : MvPowerSeries (Fin 1) Cp) :
    scaledLogSubst p n (subst (fun _ : Fin 1 => expDivSubOne ((p : Cp) ^ n)) f) = f := by
  rw [scaledLogSubst_apply, subst_comp_subst_apply (hasSubst_v _) (hasSubst_scaledLogFamily₂ p n)]
  have e : (fun _ : Fin 1 => subst (scaledLogFamilyOneVar p n) (expDivSubOne ((p : Cp) ^ n))) =
      (X : Fin 1 → MvPowerSeries (Fin 1) Cp) := by
    funext s
    rw [Subsingleton.elim s 0, expDivSubOne, ← coe_substAlgHom (hasSubst_scaledLogFamily₂ p n), map_sub, map_one,
      coe_substAlgHom, ← scaledLogSubst_apply, scaledLogSubst_ex_inv p n hq]
    ring
  rw [e, subst_self]
  rfl

theorem scaledLogTaylorFormula_of (p : ℕ) (hp : (p : Cp) ≠ 0)
    (hlog : ∀ n : ℕ, subst (fun _ : Fin 1 => expDivSubOne ((p : Cp) ^ n))
      (C ((p : Cp) ^ n) * (logOneAddSeries : MvPowerSeries (Fin 1) Cp)) = X 0) :
    scaledLogTaylorFormula p Cp := by
  intro n g
  have hq : (p : Cp) ^ n ≠ 0 := pow_ne_zero _ hp
  have hv := hasSubst_v ((p : Cp) ^ n)
  have key : (scaledLogHasseExpansion p n).comp (substAlgHom hv).toRingHom = hasseMulTaylor := by
    refine ringHom_ext_iteratedMulGroupLaw _ _ (fun a => ?_) ?_ De'_X_eq_T
    · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom, subst_C,
        scaledLogHasseExpansion_C, De'_C]
    · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom,
        subst_X hv, scaledLogHasseExpansion_v p n hq]
  have hg : subst (fun _ : Fin 1 => expDivSubOne ((p : Cp) ^ n)) (scaledLogSubst p n g) = g := by
    rw [scaledLogSubst_apply, subst_comp_subst_apply (hasSubst_scaledLogFamily₂ p n) hv]
    have e : (fun _ : Fin 1 => subst (fun _ : Fin 1 => expDivSubOne ((p : Cp) ^ n)) (scaledLogFamilyOneVar p (Cp := Cp) n 0)) =
        (X : Fin 1 → MvPowerSeries (Fin 1) Cp) := by
      funext s
      rw [Subsingleton.elim s 0]
      exact hlog n
    exact (congrArg (fun a => subst a g) e).trans (by rw [subst_self]; rfl)
  have h3 := congrArg (fun φ => φ (scaledLogSubst p n g)) key
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom] at h3
  rw [hg] at h3
  exact h3.symm

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps
