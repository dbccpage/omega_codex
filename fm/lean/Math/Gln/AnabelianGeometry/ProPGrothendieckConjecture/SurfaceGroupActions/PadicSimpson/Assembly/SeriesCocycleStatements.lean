import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.ChartSolutionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
def SeriesCocycleProperties : Prop := ForallNodalCurveLayers fun p _ _ _ Q _ _ _ h _ O x => (∀ (α : Ix h → ℂ_[p]) (R M : ℝ) (w : Ix h → PowerSeries ℂ_[p]), 0 < R → ‖α‖ * R * p ≤ 1 → (∀ i, Bd R M (w i)) → sy (dd α 1) w = 0 →
    ∃ c : Q → PowerSeries ℂ_[p], c ∘ x = w ∧ ∀ a ∈ O, Bd R M (c a) ∧ (∀ b ∈ O, c (a * b) = c a + ex (NodalCurveWithGroup.hm O x α a) * c b) ∧ ∀ δ > 0, ∀ᶠ b in 𝓝 a, Bd R δ (c b - c a)) ∧
  (∀ ψ c : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → sy (ψ ∘ x - 1) (c ∘ x) = 0) ∧
  ∀ l c₀ c₁ e₀ e₁ : Q → ℂ_[p], Z2 O l c₀ c₁ → Z2 O l e₀ e₁ → c₀ ∘ x = e₀ ∘ x → c₁ ∘ x = e₁ ∘ x → ∀ a ∈ O, c₀ a = e₀ a ∧ c₁ a = e₁ a
def CornerJetsAlongTrivialCharacterLine : Prop := ForallNodalCurveLayers fun p _ _ _ Q _ _ _ h S O x => ∀ (α : Ix h → ℂ_[p]) (U : S.SheetDatum O) (w : Ix h → PowerSeries ℂ_[p]) (M : ℝ), ‖α‖ ≤ 1 → (∀ i, Bd (p : ℝ)⁻¹ M (w i)) → sy (dd α 1) w = 0 →
  ∃ E : PowerSeries ℂ_[p], (∃ M', Bd (p : ℝ)⁻¹ M' E) ∧ (∀ z : ℂ_[p], ‖z‖ < (p : ℝ)⁻¹ → ∀ ψ c : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → (∀ i, ψ (x i) = exp (z * α i) ∧ c (x i) = sv (w i) z) →
    U.ρ * S.cv ψ c U.f U.v U.V = sv E z) ∧ ∀ c₀ c₁, Z2 O (NodalCurveWithGroup.hm O x α) c₀ c₁ → (∀ i, c₀ (x i) = (w i).coeff 0 ∧ c₁ (x i) = (w i).coeff 1) →
      E.coeff 0 = jb U (NodalCurveWithGroup.hm O x α) c₀ c₁ 0 ∧ E.coeff 1 = jb U (NodalCurveWithGroup.hm O x α) c₀ c₁ 1
end ProPGrothendieck.PadicSimpsonCocycles
