import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.Part07

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem level_mono_of_norm_le {v : Pl k} {H : Type} [Group H] (j : GL (Fin n) (v.adicCompletion k) →* H) {t t' : v.adicCompletion k} (h : ‖t'‖ ≤ ‖t‖) {Φ : H → ℂ} (hΦ : HasLevelAlong v j t Φ) : HasLevelAlong v j t' Φ :=
  fun κ hκ g => hΦ κ ⟨hκ.1, fun a b => (hκ.2 a b).trans h⟩ g

theorem integralOperator_linear_of_level (hfsum : TruncatedOperatorFiniteSum) {v : Pl k} (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {H : Type} [Group H] (j : GL (Fin n) (v.adicCompletion k) →* H) (Ψ : Mx n (v.adicCompletion k) → ℂ) (hΨ : Ψ ∈ TsF (v.adicCompletion k) n)
    (e : ℤ) (F F' : H → ℂ) (a : ℂ) (t t' : v.adicCompletion k) (ht : t ≠ 0) (ht' : t' ≠ 0) (hF : HasLevelAlong v j t F) (hF' : HasLevelAlong v j t' F') :
    LocalMatrixIntegral μ j (restrictToDetValuation e Ψ) (a • F + F') = a • LocalMatrixIntegral μ j (restrictToDetValuation e Ψ) F + LocalMatrixIntegral μ j (restrictToDetValuation e Ψ) F' := by
  obtain ⟨t₂, ht₂, h1, h2⟩ : ∃ t₂ : v.adicCompletion k, t₂ ≠ 0 ∧ ‖t₂‖ ≤ ‖t‖ ∧ ‖t₂‖ ≤ ‖t'‖ := by
    rcases le_total ‖t‖ ‖t'‖ with h | h
    · exact ⟨t, ht, le_rfl, h⟩
    · exact ⟨t', ht', h, le_rfl⟩
  have l1 := level_mono_of_norm_le j h1 hF
  have l2 := level_mono_of_norm_le j h2 hF'
  have l3 : HasLevelAlong v j t₂ (a • F + F') := fun κ hκ g => by
    show a • F (g * j κ) + F' (g * j κ) = a • F g + F' g
    rw [l1 κ hκ g, l2 κ hκ g]
  obtain ⟨m, -, hm⟩ := hfsum k v n μ t₂ e ht₂ Ψ hΨ
  funext g
  show _ = a • LocalMatrixIntegral μ j (restrictToDetValuation e Ψ) F g + LocalMatrixIntegral μ j (restrictToDetValuation e Ψ) F' g
  rw [hm H j _ l3 g, hm H j _ l1 g, hm H j _ l2 g]
  simp only [Finsupp.sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem act_eq_linearCombination {H : Type} [Group H] (ν : H →₀ ℂ) (F : H → ℂ) (g : H) : WhittakerRays.act ν F g = Finsupp.linearCombination ℂ (fun y => F (g * y)) ν := by
  unfold WhittakerRays.act; rw [Finsupp.linearCombination_apply]; rfl

end GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation
