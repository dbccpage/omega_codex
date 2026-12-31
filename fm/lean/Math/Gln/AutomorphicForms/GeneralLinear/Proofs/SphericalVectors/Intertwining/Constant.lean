import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.UnramifiedPrincipalSeries

namespace GeneralLinearForms.Proofs₂.SphericalIntertwiningConstant
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology
open GeneralLinearForms.SphericalVectors GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

theorem two_zpow (d : ℤ) (h : (2 : ℂ) ^ d = 1) : d = 0 := by
  have h2 : (2 : ℝ) ^ d = 1 := by
    have := congrArg (fun z : ℂ => ‖z‖) h
    simpa [norm_zpow] using this
  exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h2

theorem main : NumberFieldPlaces.St_q1 → LocalIntertwining.IntertwinerWhittakerCoefficient → UnramifiedGaussShellIntegrals → IntertwinerAdjacentEntries → IntertwinerUnramifiedCharacter := by
  intro h1 hNc hgs hNt k _ _ v n c μ _ hM hU A C a b t F hl h0 ht hF g
  obtain ⟨d, hd⟩ := hNc k v n c μ hM hU.1
  have hl' : (A ++ (2 : ℂ) :: 1 :: C).length = n := by
    rw [← hl]; simp
  have h0' : (0 : ℂ) ∉ A ++ (2 : ℂ) :: 1 :: C := by
    simp only [List.mem_append, List.mem_cons, not_or] at h0 ⊢
    exact ⟨h0.1, by norm_num, by norm_num, h0.2.2.2⟩
  obtain ⟨t', F', ht', hF', hW, he⟩ := hNt k v n c μ 0 hM hU.1 (hgs k v c μ hM hU) A C 2 1 hl' h0'
  have e2 := hd A C 2 1 t' F' hl' h0' ht' hF' 1
  rw [he] at e2
  have hq : (2 : ℝ) ≤ q v := (h1 k).1 v
  have hq0 : (q v : ℂ) ≠ 0 := by
    have : (q v : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have hne : (1 - 1 / ((q v : ℂ) * 2)) ≠ 0 := by
    intro hz
    have h3 : (q v : ℂ) * 2 = 1 := by field_simp at hz; linear_combination hz
    have h4 : (q v : ℝ) * 2 = 1 := by exact_mod_cast h3
    linarith
  have hd0 : d = 0 := by
    apply two_zpow
    have e3 : ((2 : ℂ) / 1) ^ d = 1 := by
      have := mul_right_cancel₀ hW e2
      have := mul_right_cancel₀ hne this
      simpa using this.symm
    simpa using e3
  have := hd A C a b t F hl h0 ht hF g
  rw [this, hd0]; simp

end GeneralLinearForms.Proofs₂.SphericalIntertwiningConstant
