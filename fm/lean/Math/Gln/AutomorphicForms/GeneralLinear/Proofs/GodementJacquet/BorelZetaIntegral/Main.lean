import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelZetaIntegral.Unfolding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem main : St_lin → ZetaIntegrandIntegrable → BorelIwasawaIntegration → PrincipalSeriesModerateGrowth₂ := by
  intro hlin hzi hib K _ _ _ _ μ Kp Ts hL n χ hχ f hI hf
  refine ⟨lg hL hχ f hI hf, fun ν Ψ hΨ hν hR => ?_⟩
  haveI := hL.haar
  haveI := hν.prob
  obtain ⟨N, y, t, c, hN, hc, hyt, hRk⟩ := hR
  have hib' := hib K μ Kp Ts hL n
  obtain ⟨cib, hcib, hmap⟩ := hib'.2 ν hν
  choose e he using fun r => hib'.1 (y r) (t r) (hyt r).1 (hyt r).2
  obtain ⟨c0, hc0⟩ := hχ.1
  obtain ⟨σ1, hσ1⟩ := integrable_GG_of_rapid_decay hL hzi hχ f hI hf
  have hνa : ∀ᵐ κ ∂ν, ‖κ.val.det‖ = 1 := hν.ae.mono fun κ h => ((hL.cpt n).2 κ h).2.1
  have hm : Measurable (ex0 f) := (hzi K μ Kp Ts hL n 0).1 f hf
  refine ⟨(cib : ℂ)⁻¹ * (c * N), max σ1 (1 + c0), ?_, fun κ hκ s hs => ?_⟩
  · exact mul_ne_zero (inv_ne_zero (by exact_mod_cast hcib.ne')) (mul_ne_zero hc (Nat.cast_ne_zero.2 hN.ne'))
  have hΨ' : lt κ⁻¹ Ψ ∈ Ts n := (hL.dec n Ψ hΨ).2.2.2.1 κ⁻¹ (inv_mem hκ)
  have hd := hL.dec n _ hΨ'
  have hs1 : σ1 ≤ s.re := le_trans (le_max_left _ _) hs.le
  have hs2 : 1 + (c0 : ℝ) ≤ s.re := le_trans (le_max_right _ _) hs.le
  have hR' : ∀ x : Matrix (Fin n) (Fin n) K, ∫ κ', f κ' * lt κ⁻¹ Ψ (of.symm (x * κ'.val)) ∂ν =
      c * ∑ r, (∏ i : Fin n, χ i (t r i)) * lt κ⁻¹ Ψ (x * (y r * dg (t r)).val) := by
    intro x
    have h := hRk ((κ⁻¹).val * x)
    simp only [Matrix.mul_assoc] at h
    exact h
  rw [subst hL hlin f Ψ s κ hκ, core μ hχ f hI ν hνa cib hcib hmap (lt κ⁻¹ Ψ) s
    (hσ1 s hs1 _ hd.1 hd.2.1) (measurable_GG f hm _ hd.1 s) (integrable_borelZetaIntegrand hL hχ c0 hc0 s hs2 _ hd.1 hd.2.1) N y t c hyt hR' e he]
  show _ = _ * ∫ b, borelZetaIntegrand χ (lt κ⁻¹ Ψ) s b ∂_
  rw [Complex.ofReal_inv]
  ring

end GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
