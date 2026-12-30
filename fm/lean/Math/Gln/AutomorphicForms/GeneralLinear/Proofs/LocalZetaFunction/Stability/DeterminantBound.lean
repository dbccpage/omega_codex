import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TruncatedZetaOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.StabilityDeterminantBound
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix GeneralLinearForms.GodementJacquet

theorem valued_det_le_one_of_integral {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) (hx : x ∈ KO v n) : Valued.v x.val.det ≤ 1 := by
  obtain ⟨x₀, rfl⟩ := hx
  have : (GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype x₀).val.det = (v.adicCompletionIntegers k).subtype x₀.val.det := by
    rw [RingHom.map_det]; rfl
  rw [this]; exact x₀.val.det.2
theorem valued_det_eq_one_of_integral_unit {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (x : GL (Fin n) (v.adicCompletion k)) (hx : x ∈ KO v n) : Valued.v x.val.det = 1 := by
  have h1 := valued_det_le_one_of_integral v x hx
  have h2 := valued_det_le_one_of_integral v x⁻¹ ((KO v n).inv_mem hx)
  have h3 : Valued.v x.val.det * Valued.v x⁻¹.val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  refine le_antisymm h1 ?_
  calc (1 : WithZero (Multiplicative ℤ)) = Valued.v x.val.det * Valued.v x⁻¹.val.det := h3.symm
    _ ≤ Valued.v x.val.det * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

theorem main : AdelicAnalysis.St_bas → St_stab → St_ball → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → TruncatedZetaOperatorStability := by
  intro hbas hstab hball _ _ hlc _ _ _ k _ _ v n μ _ H _ j Φ χ ρ t C R R' hχ ht ht1 hLj hC hR hR' e g
  haveI : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht
  have pos : ∀ r : ℝ, ρ ≤ ‖t‖ * r → 0 < r := fun r hr => by
    by_contra h
    push_neg at h
    have := hχ.pos
    nlinarith
  have b1 := ((hball k v n χ ρ t R hχ ht1.le (pos R hR)).2.1) hR
  have b2 := ((hball k v n χ ρ t R' hχ ht1.le (pos R' hR')).2.1) hR'
  set β : Mx n (v.adicCompletion k) → ℂ := fun x => if Valued.v (of x).det = WithZero.exp (-e) then 1 else 0 with hβ
  have hcut : ∀ Λ : Set (Mx n (v.adicCompletion k)), restrictToDetValuation e (TruncatedTraceCharacter χ Λ) = fun x => TruncatedTraceCharacter χ Λ x * β x := fun Λ => by
    funext x; simp only [restrictToDetValuation, hβ]; split_ifs <;> simp
  have hmeas : Measurable β := by
    have hset : {x : Mx n (v.adicCompletion k) | Valued.v (of x).det = WithZero.exp (-e)} = (fun x : Mx n (v.adicCompletion k) => ‖(of x).det‖) ⁻¹' {q v ^ (-e)} := by
      ext x; exact ((hbas k).nrm v _).2.1 e
    have hc : Continuous fun x : Mx n (v.adicCompletion k) => ‖(of x).det‖ := (Continuous.matrix_det continuous_id).norm
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [hset]
    exact hc.measurable (measurableSet_singleton _)
  rw [hcut, hcut]
  refine hstab k v n μ H j Φ χ ρ t _ _ C hχ ht ht1 hLj hC b1 b2 β ⟨1, fun x => ?_⟩ hmeas (fun x κ hκ => ?_) g
  · simp only [hβ]; split_ifs <;> simp
  · simp only [hβ]
    have : (of (of.symm (of x * κ.val))).det = (of x).det * κ.val.det := by rw [← Matrix.det_mul]; rfl
    rw [this, map_mul, valued_det_eq_one_of_integral_unit v κ hκ.1, mul_one]

end GeneralLinearForms.Proofs₂.StabilityDeterminantBound
