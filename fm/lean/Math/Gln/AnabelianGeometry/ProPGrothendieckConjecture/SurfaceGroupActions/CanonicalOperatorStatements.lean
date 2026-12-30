import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
def OperatorsCanonical : Prop := ∀ (p : ℕ) [Fact p.Prime] (G A : Type) [Group G] [NormedCommRing A] [MulSemiringAction G A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra ℚ_[p] A]
  (κ : G → ℤ_[p]) χ k e H 𝒩 (n m : ℕ) (θ Θ : Matrix (Fin n) (Fin n) A) (θ' Θ' : Matrix (Fin m) (Fin m) A) (b : Matrix (Fin n) (Fin m) A), p ≠ 2 → TateSenConditions p (⊤ : Subring A) κ χ k e H 𝒩 →
  (∀ x, ((∃ i j, x = θ i j ∨ x = Θ i j) ∨ ∃ i j, x = θ' i j ∨ x = Θ' i j) → ‖x‖ * p ^ 5 ≤ p ^ k ∧ ∀ s : G, s • x = x) →
  (∀ s (l : ℤ_[p]), ‖l‖ < 1 → exp (l : ℚ_[p]) = (χ s : ℤ_[p]) → exp ((κ s : ℚ_[p]) • θ) * exp ((l : ℚ_[p]) • Θ) * b.map (s • ·) = b * (exp ((κ s : ℚ_[p]) • θ') * exp ((l : ℚ_[p]) • Θ'))) →
  (∀ s : G, b.map (s • ·) = b) ∧ θ * b = b * θ' ∧ (e ≠ 0 → Θ * b = b * Θ')
def ChartBasisAndOperators : Prop := ForAllCharts₂ fun p _ X c => ∀ n S (ρ : _ → Matrix (Fin n) (Fin n) ℤ_[p]) S₀ (δ : ℝ), X.IsFixingGroupRep S ρ → X.IsUnramifiedAtPlaces S ρ (c.τ 0) c.Y0 → S₀.Finite → S₀ ⊆ c.UnramifiedElements → 0 < δ →
  ∃ (e : ℕ) (c' : AnnulusChart X), ¬ p ∣ e ∧ (∀ m, c'.τ m ^ e = c.τ m) ∧ c'.Y = c.Y ∧ c'.Y0 = c.Y0 ∧ c'.UnramifiedElements = c.UnramifiedElements ∧ ∀ M : CompletedChartRing c', ∀ᶠ k in atTop, ∃ T ⊇ S ∪ S₀, T.Finite ∧ T ⊆ c.UnramifiedElements ∧
    M.IsAdmissibleChartRing T k (p ^ k) ∧ M.IsAdmissibleChartRing (T ∪ X.ConstantField₃) k 0 ∧ ∀ (J : Subgroup c'.G) (i : J →* X.Au), J = (X.PointwiseFixingSubgroup T).subgroupOf c'.G → (∀ s, i s = s.1.1) → ∃ d θ Θ,
      IsDecompletedCocycle p (fun (s : J) (x : Matrix (Fin n) (Fin n) M.A) => x.map (s • ·)) (c'.κ ∘ i) (X.χ.comp i) (p ^ k) (fun s => (ρ (i s)).map (M.k ∘ zC p)) d θ Θ ∧
      ∀ a b, ‖(d.1 - 1) a b‖ ≤ δ ∧ ‖θ a b‖ ≤ p ^ k * δ ∧ ‖Θ a b‖ ≤ p ^ k * δ
def CanonicalOperatorImplications : Prop := (PadicExponential → Decompletion₂ → OperatorsCanonical) ∧ (PlaceValuesAndConjugacy → KummerTowerGroup → TateSenCompletion → TateSenMatrices → AbhyankarTameRoots → ChartRingLevels → UnramifiedContinuity → ChartBasisAndOperators) ∧ (PadicExponential → LA → PlaceValuesAndConjugacy → KummerTowerGroup → CompletedChartRingExists → KummerCocyclesCoboundary → ChartBasisAndOperators → SenOperatorsOnChart)
end ProPGrothendieck.SenTheoryCharts
