import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionTransforms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierTestFunctions
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → St_chr → LocalTransformsPreserveTestFunctions → TransformOfTestFunctionIsTest := by
  intro hbas _ hchr hloc k _ _ v n μ _ Ψ hΨ
  obtain ⟨ρ, hρ⟩ := hchr k v
  obtain ⟨ϖ, hϖ⟩ := exUnif v
  have hlt : ‖ϖ.val‖ < 1 := by
    by_contra h
    push_neg at h
    have := ((((hbas k).nrm v (1 : v.adicCompletion k)).2.2 ϖ.val).1).1 (by rwa [norm_one])
    rw [map_one, hϖ] at this
    exact absurd this (not_le.2 (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)))
  exact ((hloc k v n μ ϖ.val ρ hρ ϖ.ne_zero hlt).1 Ψ hΨ).1

end GeneralLinearForms.Proofs₂.FourierTestFunctions
