import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TruncatedZetaOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntegralOperatorLevel₂
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix GeneralLinearForms.GodementJacquet

theorem valued_det_maximalCompact_le_one {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) (hx : x ∈ KO v n) : Valued.v x.val.det ≤ 1 := by
  obtain ⟨x₀, rfl⟩ := hx
  have : (GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype x₀).val.det = (v.adicCompletionIntegers k).subtype x₀.val.det := by
    rw [RingHom.map_det]; rfl
  rw [this]; exact x₀.val.det.2
theorem valued_det_maximalCompact_eq_one {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) (hx : x ∈ KO v n) : Valued.v x.val.det = 1 := by
  have h1 := valued_det_maximalCompact_le_one v x hx
  have h2 := valued_det_maximalCompact_le_one v x⁻¹ ((KO v n).inv_mem hx)
  have h3 : Valued.v x.val.det * Valued.v x⁻¹.val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  refine le_antisymm h1 ?_
  calc (1 : WithZero (Multiplicative ℤ)) = Valued.v x.val.det * Valued.v x⁻¹.val.det := h3.symm
    _ ≤ Valued.v x.val.det * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

theorem extendZero_mul_left {K : Type} [NormedField K] {n : ℕ} (f : GL (Fin n) K → ℂ) (κ : GL (Fin n) K) (x : Mx n K) : ex0 f (of.symm (κ.val * of x)) = ex0 (fun y => f (κ * y)) x := by
  unfold ex0
  by_cases h : IsUnit (of x)
  · have h' : IsUnit (of (of.symm (κ.val * of x))) := κ.isUnit.mul h
    rw [dif_pos h, dif_pos h']
    congr 1
    exact Units.ext rfl
  · have h' : ¬ IsUnit (of (of.symm (κ.val * of x))) := fun hh => h ((Units.isUnit_units_mul κ _).1 hh)
    rw [dif_neg h, dif_neg h']

theorem main : AdelicAnalysis.St_bas → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.ZetaIntegrandIntegrable → IntegralOperatorLevel := by
  intro hbas hlc2 hlin _ _ hlc _ k _ _ v n μ _ t H _ j Φ Ψ _ hΨ κ hκ g
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have hL := ((hlin (v.adicCompletion k) μ _ _ (hlc2 k v μ inferInstance)).2 n n).2.2.1 κ
  have hd : ‖κ.val.det‖ = 1 := by
    have := (((hbas k).nrm v κ.val.det).2.1 0).1 (by rw [valued_det_maximalCompact_eq_one v κ hκ.1]; simp)
    simpa using this
  rw [hd] at hL
  simp only [inv_one, one_pow, ENNReal.ofReal_one, one_smul] at hL
  let T : Mx n (v.adicCompletion k) ≃ₜ Mx n (v.adicCompletion k) :=
    { toFun := fun x => of.symm (κ.val * of x)
      invFun := fun x => of.symm (κ⁻¹.val * of x)
      left_inv := fun x => by
        show of.symm (κ⁻¹.val * (κ.val * of x)) = x
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
      right_inv := fun x => by
        show of.symm (κ.val * (κ⁻¹.val * of x)) = x
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
      continuous_toFun := by
        show Continuous fun x : Matrix (Fin n) (Fin n) (v.adicCompletion k) => κ.val * x
        exact continuous_const.matrix_mul continuous_id
      continuous_invFun := by
        show Continuous fun x : Matrix (Fin n) (Fin n) (v.adicCompletion k) => κ⁻¹.val * x
        exact continuous_const.matrix_mul continuous_id }
  have hmp : MeasurePreserving T (muM μ n n) (muM μ n n) := ⟨T.continuous.measurable, hL⟩
  have := hmp.integral_comp T.measurableEmbedding (fun x => ex0 (fun y => Φ (g * j y)) x * Ψ x)
  unfold LocalMatrixIntegral
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show _ = ex0 (fun y => Φ (g * j y)) (of.symm (κ.val * of x)) * Ψ (of.symm (κ.val * of x))
  rw [extendZero_mul_left, hΨ κ hκ x]
  simp only [map_mul, mul_assoc]

end GeneralLinearForms.Proofs₂.IntegralOperatorLevel₂
