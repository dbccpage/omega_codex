import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GammaFactor.EigenRelationSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGammaSpanSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.PoleOrderIdentity GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation

variable {k : Type} [Field k] [NumberField k]

theorem exists_level_and_bound_of_mem_span (hlevj : LevelIffLocalLevel) (hclsp : ClassClosedUnderSpan) [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (φ : G k f.n → ℂ) (hCl : InCuspidalClass f φ) (F : G k f.n → ℂ) (hF : F ∈ spn {v} φ) :
    (∃ t : v.adicCompletion k, t ≠ 0 ∧ HasLevelAlong v (finitePlaceEmbedding v) t F) ∧ ∃ C : ℝ, ∀ g, ‖F g‖ ≤ C := by
  by_cases h0 : F = 0
  · subst h0; exact ⟨⟨1, one_ne_zero, fun κ _ g => rfl⟩, ⟨0, fun g => by simp⟩⟩
  · have hc := hclsp k f φ F {v} hCl hF h0
    obtain ⟨hcf, -, -⟩ := id hc
    exact ⟨exists_level_of_class hlevj hc, hcf.bdd⟩

theorem integralOperator_sum_smul (hfsum : TruncatedOperatorFiniteSum) (hlevj : LevelIffLocalLevel) (hclsp : ClassClosedUnderSpan) [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) (φ : G k f.n → ℂ) (hCl : InCuspidalClass f φ)
    (Ψ : Mx f.n (v.adicCompletion k) → ℂ) (hΨ : Ψ ∈ TsF (v.adicCompletion k) f.n) (e : ℤ) {α : Type} (s : Finset α) (a : α → ℂ) (F : α → G k f.n → ℂ) (hF : ∀ x, F x ∈ spn {v} φ) :
    LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) (∑ x ∈ s, a x • F x) = ∑ x ∈ s, a x • LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) (F x) := by
  induction s using Finset.induction_on with
  | empty => simp [ioZ]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
    obtain ⟨⟨t, ht, hL⟩, -⟩ := exists_level_and_bound_of_mem_span hlevj hclsp v f φ hCl (F x) (hF x)
    obtain ⟨⟨t', ht', hL'⟩, -⟩ := exists_level_and_bound_of_mem_span hlevj hclsp v f φ hCl (∑ y ∈ s, a y • F y) (Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hF y))
    exact integralOperator_linear_of_level hfsum μ (finitePlaceEmbedding v) Ψ hΨ e _ _ (a x) t t' ht ht' hL hL'

end GeneralLinearForms.Proofs₂.LocalGammaSpanSum
