import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalTestFunctions.BlockIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem polynomialGaussian_orthogonal_translates_finiteDimensional (hwl : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules) (n : ℕ) (Ψ : Mx n ℝ → ℂ) (h : Ψ ∈ PolynomialGaussianFunctions n) : Continuous Ψ ∧ (∀ N : ℕ, ∃ C, ∀ x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ C) ∧
    (fun x => Ψ fun a b => x b a) ∈ PolynomialGaussianFunctions n ∧ (∀ κ ∈ OO n, lt κ Ψ ∈ PolynomialGaussianFunctions n) ∧
    FiniteDimensional ℂ (Submodule.span ℂ {Ψ' | ∃ κ ∈ OO n, Ψ' = lt κ Ψ}) := by
  obtain ⟨P, hP⟩ := (mem_polynomialGaussianFunctions_iff Ψ).1 h
  have hΨ : Ψ = fun x => ev P x * (ga x : ℂ) := funext hP
  obtain ⟨W, hW, hB⟩ := dec_lt h
  refine ⟨?_, fun N => ?_, dec_tr h, fun κ hκ => ?_, ?_⟩
  · rw [hΨ]; exact (ev_cont P).mul (continuous_ofReal.comp continuous_ga₃)
  · obtain ⟨C, hC⟩ := decay P N
    exact ⟨C, fun x => by rw [hP]; exact hC x⟩
  · obtain ⟨B, -, hB⟩ := hB κ ((mem_OO_iff_tinv_eq hwl n κ).1 hκ)
    rw [hB]; exact (mem_polynomialGaussianFunctions_iff _).2 ⟨B, fun _ => rfl⟩
  · have hle : Submodule.span ℂ {Ψ' | ∃ κ ∈ OO n, Ψ' = lt κ Ψ} ≤ W.map (LL n) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨κ, hκ, rfl⟩
      obtain ⟨B, hBW, hB⟩ := hB κ ((mem_OO_iff_tinv_eq hwl n κ).1 hκ)
      exact ⟨B, hBW, hB.symm⟩
    exact Submodule.finiteDimensional_of_le hle

theorem main : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.St_r2 → St_lcR := by
  intro hwl hr2
  refine ⟨mem_OO_iff_tinv_eq hwl, ?_⟩
  refine
    { haar := inferInstance
      null := by simp
      scal := map_volume_mul_left_eq_smul
      int := int1
      cpt := fun n => ⟨?_, fun κ hκ => ?_⟩
      iw := fun n g C hg => ?_
      dec := polynomialGaussian_orthogonal_translates_finiteDimensional hwl
      blk := fun i l Ψ hΨ => exists_integral_bm_eq_sum_mul hΨ }
  · rw [coe_OO_eq_setOf_tinv_eq hwl]; exact (hr2 n).1
  · have h := (mem_OO_iff_tinv_eq hwl n κ).1 hκ
    exact ⟨(hr2 n).2.1 κ h, det_one hwl h, by rw [h]; exact hκ⟩
  · obtain ⟨y, t, x, hy, hx, hg, ht⟩ := (hr2 n).2.2 g C hg
    exact ⟨y, t, x, hy, (mem_OO_iff_tinv_eq hwl n x).2 hx, hg, ht⟩

end GeneralLinearForms.GodementJacquet.LocalTestFunctionsRealPlace
