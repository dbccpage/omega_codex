import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelZetaIntegral.Substitution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}
  {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)}

theorem integrable_GG_of_rapid_decay (hL : Lc μ Kp Ts) (hzi : ZetaIntegrandIntegrable) {χ : ℕ → Kˣ → ℂ} (hχ : IsModerateCharacterFamily χ) (f : GL (Fin n) K → ℂ) (hI : Ind χ f)
    (hf : Continuous f) : ∃ σ : ℝ, ∀ s : ℂ, σ ≤ s.re → ∀ Ψ : Mx n K → ℂ, Continuous Ψ →
      (∀ N : ℕ, ∃ C, ∀ x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ C) → Integrable (GG f Ψ s) (muM μ n n) := by
  obtain ⟨r, B, hB, hg⟩ := grow hL hχ f hI hf
  obtain ⟨hm, σ₀, hσ⟩ := hzi K μ Kp Ts hL n r
  refine ⟨σ₀ + (n + 1) / 2, fun s hs Ψ hΨ hd => ?_⟩
  have hz := hσ (s.re - (n + 1) / 2) (by linarith) Ψ hΨ.measurable hd
  refine (hz.norm.const_mul B).mono' (measurable_GG f (hm f hf) Ψ hΨ s).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have he : ∀ u : GL (Fin n) K, ‖f u‖ ≤ B * ‖((GodementJacquet.sz u : ℝ) : ℂ) ^ r‖ := fun u => by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [one_le_sz u])]
    exact hg u _ (one_le_sz u) (bn_sz_self u)
  have h0 : ‖ex0 f x‖ ≤ B * ‖ex0 (fun y => ((GodementJacquet.sz y : ℝ) : ℂ) ^ r) x‖ := by
    unfold ex0; split_ifs with h
    · exact he _
    · simp
  have hre : ((s - (n + 1) / 2) * (Real.log ‖(of x).det‖ : ℂ)).re = (s.re - (n + 1) / 2) * Real.log ‖(of x).det‖ := by
    simp
  unfold GG
  rw [norm_mul, norm_mul, Complex.norm_exp, hre, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : 0 ≤ ‖Ψ x‖ * Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖) := by positivity
  calc ‖ex0 f x‖ * ‖Ψ x‖ * Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖)
      = ‖ex0 f x‖ * (‖Ψ x‖ * Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖)) := by ring
    _ ≤ B * ‖ex0 (fun y => ((GodementJacquet.sz y : ℝ) : ℂ) ^ r) x‖ * (‖Ψ x‖ * Real.exp ((s.re - (n + 1) / 2) * Real.log ‖(of x).det‖)) :=
        mul_le_mul_of_nonneg_right h0 h1
    _ = _ := by ring
end

end GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
