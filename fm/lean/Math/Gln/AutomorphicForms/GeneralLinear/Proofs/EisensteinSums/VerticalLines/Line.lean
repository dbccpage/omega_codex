import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.RightVerticalLineSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.VerticalLineModulus
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

theorem modulus_sq₂ {k : Type} [Field k] [NumberField k] {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) : IsModulus₂ S (M ^ 2) := by
  refine ⟨by rw [Units.val_pow_eq_pow_val, map_pow, h.1, one_pow], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h.2.1 v)
  · rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, h.2.2 v hv, one_pow]

theorem main : AdelicAnalysis.St_bas → RightLineFamilyIsEisensteinSum → St_line := by
  intro _ hY k _ _ _ _ i l n c S a b Φ Φ' ω ω' hn hne hU hA hA' hω hω'
  subst hn
  obtain ⟨M, b₀, ε₀, R₀, hE, _, hW, H⟩ := hY k i l c S a b Φ Φ' ω ω' hne hU hA hA' hω hω'
  refine ⟨M ^ 2, ε₀, _, R₀, modulus_sq₂ hE.md, hW, fun R hR => ?_⟩
  obtain ⟨C, r, _, _, _, hL⟩ := H R hR
  exact ⟨C, r, _, _, hL⟩

end GeneralLinearForms.Proofs₂.VerticalLineModulus
