import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.BinomialExponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnSeries.PowerSeries

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries

noncomputable section

section Series

variable {Cp : Type} [Field Cp] [CharZero Cp]

theorem e_sub_const (c : Cp) : PowerSeries.constantCoeff (expMulLogPowerSeries c - 1) = 0 := by
  rw [map_sub, expMulLogPowerSeries_const, map_one, sub_self]

theorem hasSubst_e (c : Cp) : PowerSeries.HasSubst (expMulLogPowerSeries c - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (e_sub_const c)

theorem log_e (c : Cp) :
    (PowerSeries.log Cp).subst (expMulLogPowerSeries c - 1) = PowerSeries.C c * PowerSeries.log Cp := by
  open PowerSeries in
  have hs := hasSubst_e c
  open PowerSeries in
  have h1 : (1 + (expMulLogPowerSeries c - 1)) * (CompatibilityTheory.PowerSeries.derivative Cp (log Cp)).subst (expMulLogPowerSeries c - 1) = 1 := by
    have := congrArg (subst (expMulLogPowerSeries c - 1)) (one_add_X_mul_dlog (Cp := Cp))
    rwa [← coe_substAlgHom hs, map_mul, map_add, map_one, coe_substAlgHom, subst_X hs] at this
  have he : expMulLogPowerSeries c = 1 + (expMulLogPowerSeries c - 1) := by ring
  open PowerSeries in
  have hd : CompatibilityTheory.PowerSeries.derivative Cp (expMulLogPowerSeries c - 1) = CompatibilityTheory.PowerSeries.derivative Cp (expMulLogPowerSeries c) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero]
  open PowerSeries in
  have hl : CompatibilityTheory.PowerSeries.derivative Cp (C c * log Cp) = C c * CompatibilityTheory.PowerSeries.derivative Cp (log Cp) := by
    rw [← smul_eq_C_mul, Derivation.map_smul, smul_eq_C_mul]
  open PowerSeries in
  have key : (1 + X) * CompatibilityTheory.PowerSeries.derivative Cp ((log Cp).subst (expMulLogPowerSeries c - 1) - C c * log Cp) =
      C 0 * ((log Cp).subst (expMulLogPowerSeries c - 1) - C c * log Cp) := by
    rw [map_zero, zero_mul, map_sub, derivative_subst hs, hd, hl]
    linear_combination (CompatibilityTheory.PowerSeries.derivative Cp (log Cp)).subst (expMulLogPowerSeries c - 1) * one_add_X_mul_derivative_expMulLogPowerSeries c -
      C c * one_add_X_mul_dlog (Cp := Cp) +
      C c * (CompatibilityTheory.PowerSeries.derivative Cp (log Cp)).subst (expMulLogPowerSeries c - 1) * he + C c * h1
  open PowerSeries in
  have h0 : constantCoeff ((log Cp).subst (expMulLogPowerSeries c - 1) - C c * log Cp) = constantCoeff 0 := by
    rw [map_sub, map_mul, constantCoeff_log, mul_zero, sub_zero, map_zero]
    exact constantCoeff_subst_eq_zero (e_sub_const c) _ (constantCoeff_log (A := Cp))
  have := eq_of_one_add_X_mul_derivative_eq_C_mul 0 key (by simp) h0
  exact sub_eq_zero.mp this

theorem constantCoeff_expMulLog (c : Cp) : MvPowerSeries.constantCoeff (expMulLog c) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, expMulLog_coeff]
  simp

theorem hasSubst_E (c : Cp) :
    MvPowerSeries.HasSubst (fun _ : Fin 1 => expMulLog c - 1) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by
    rw [map_sub, constantCoeff_expMulLog, map_one, sub_self]

theorem log_subst_expMulLog_sub_one (c : Cp) :
    MvPowerSeries.subst (fun _ : Fin 1 => expMulLog c - 1) (logOneAddSeries (Cp := Cp)) =
      MvPowerSeries.C c * logOneAddSeries := by
  have hX : PowerSeries.HasSubst (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) Cp) :=
    PowerSeries.HasSubst.X 0
  have hE : expMulLog c - 1 = PowerSeries.subst (MvPowerSeries.X (0 : Fin 1)) (expMulLogPowerSeries c - 1) := by
    rw [expMulLog_eq, ← PowerSeries.coe_substAlgHom hX, map_sub, map_one]
  conv_lhs =>
    rw [logOneAddSeries_eq, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply hX.const (hasSubst_E c)]
  simp only [MvPowerSeries.subst_X (hasSubst_E c)]
  rw [← PowerSeries.subst_def, hE,
    ← PowerSeries.subst_comp_subst_apply (hasSubst_e c) hX, log_e,
    ← PowerSeries.smul_eq_C_mul, ← PowerSeries.coe_substAlgHom hX, map_smul,
    PowerSeries.coe_substAlgHom, ← logOneAddSeries_eq, MvPowerSeries.smul_eq_C_mul]

theorem expMulLog_subst_expMulLog_sub_one (c d : Cp) :
    MvPowerSeries.subst (fun _ : Fin 1 => expMulLog c - 1) (expMulLog d) = expMulLog (c * d) := by
  rw [show expMulLog d = PowerSeries.subst (logOneAddSeries (Cp := Cp))
      (PowerSeries.rescale d (PowerSeries.exp Cp)) from rfl, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply hasSubst_L.const (hasSubst_E c)]
  rw [log_subst_expMulLog_sub_one, ← PowerSeries.subst_def]
  exact subst_C_mul_logOneAddSeries_exp c d

theorem CL_E (c q : Cp) :
    MvPowerSeries.subst (fun _ : Fin 1 => expMulLog c - 1) (MvPowerSeries.C q * logOneAddSeries (Cp := Cp)) =
      MvPowerSeries.C (q * c) * logOneAddSeries := by
  rw [← MvPowerSeries.smul_eq_C_mul, ← MvPowerSeries.coe_substAlgHom (hasSubst_E c),
    map_smul, MvPowerSeries.coe_substAlgHom, log_subst_expMulLog_sub_one, MvPowerSeries.smul_eq_C_mul, ← mul_assoc,
    ← map_mul]

theorem map_expMulLog (s : Cp →+* Cp) (c : Cp) :
    MvPowerSeries.map s (expMulLog c) = expMulLog (s c) := by
  ext I
  rw [MvPowerSeries.coeff_map, expMulLog_coeff, expMulLog_coeff, map_div₀, map_natCast,
    ← Polynomial.eval₂_hom, ← Polynomial.eval_map, descPochhammer_map]

theorem map_logOneAddSeries (s : Cp →+* Cp) : MvPowerSeries.map s (logOneAddSeries (Cp := Cp)) = logOneAddSeries := by
  ext I
  rw [MvPowerSeries.coeff_map]
  show s (logOneAddSeries I) = logOneAddSeries I
  unfold logOneAddSeries
  split_ifs <;> simp

theorem constantCoeff_subst_of_constantCoeff_zero₃ {σ τ : Type} {a : σ → MvPowerSeries τ Cp} (ha : MvPowerSeries.HasSubst a)
    (ha0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) (f : MvPowerSeries σ Cp) :
    MvPowerSeries.constantCoeff (MvPowerSeries.subst a f) = MvPowerSeries.constantCoeff f := by
  have h := MvPowerSeries.constantCoeff_subst_eq_zero ha ha0
    (f := f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) (by simp)
  rw [MvPowerSeries.subst_sub ha, MvPowerSeries.subst_C, map_sub, sub_eq_zero,
    MvPowerSeries.constantCoeff_C] at h
  exact h

end Series

section Base

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

theorem levelRestriction_mono_zero_eq_logOneAddSeries (n : ℕ) :
    levelRestriction P n ((rankOneBase P).mono 0
      (MvPowerSeries.C (((p : Cp) ^ n)⁻¹) * MvPowerSeries.X 0)) = logOneAddSeries := by
  rw [levelRestriction_mono₂]
  have h0 : ((p : Cp) ^ n * P.ιq ((0 : padicRationalSpace p (rankOneBase P).h) ⟨0, Nat.zero_lt_one⟩)) = 0 := by
    rw [show ((0 : padicRationalSpace p (rankOneBase P).h) ⟨0, Nat.zero_lt_one⟩) = 0 from rfl, map_zero,
      mul_zero]
  rw [h0, expMulLog_zero, one_mul]
  show MvPowerSeries.subst (baseScaledLogFamily P n) _ = _
  rw [MvPowerSeries.subst_mul (hasSubst_baseScaledLogFamily P n), MvPowerSeries.subst_C,
    MvPowerSeries.subst_X (hasSubst_baseScaledLogFamily P n)]
  show _ * (MvPowerSeries.C ((p : Cp) ^ n) * logOneAddSeries) = _
  rw [← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)),
    map_one, one_mul]

theorem constantCoeff_levelRestriction_mono (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h) (f : (rankOneBase P).PS) :
    MvPowerSeries.constantCoeff (levelRestriction P n ((rankOneBase P).mono a f)) =
      ainfConstantTermEval (rankOneBase P) ((rankOneBase P).mono a f) := by
  rw [levelRestriction_mono₂, constantEval_mono, map_mul, constantCoeff_expMulLog, one_mul]
  exact constantCoeff_subst_of_constantCoeff_zero₃ (hasSubst_baseScaledLogFamily P n) (fun _ => logOneAddSeries_smul_const _) f

theorem constantCoeff_levelRestriction (n : ℕ) (x : (rankOneBase P).Ainf) :
    MvPowerSeries.constantCoeff (levelRestriction P n x) = ainfConstantTermEval (rankOneBase P) x := by
  have h : (MvPowerSeries.constantCoeff.comp (levelRestriction P n)) = ainfConstantTermEval (rankOneBase P) := by
    apply Ideal.Quotient.ringHom_ext
    apply AddMonoidAlgebra.ringHom_ext <;> intro _ <;>
      exact constantCoeff_levelRestriction_mono P n _ _
  exact RingHom.congr_fun h x

end Base

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities
