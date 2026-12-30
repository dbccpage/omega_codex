import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CanonicalOperatorStatements
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

def ChartBasisAndOperatorsAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun p _ X c => ∀ n S (ρ : _ → Matrix (Fin n) (Fin n) ℤ_[p]) S₀ (δ : ℝ), X.IsFixingGroupRep S ρ → X.IsUnramifiedAtPlaces S ρ (c.τ 0) c.Y0 → S₀.Finite → S₀ ⊆ c.UnramifiedElements → 0 < δ →
  ∃ (e : ℕ) (c' : AnnulusChart X), ¬ p ∣ e ∧ (∀ m, c'.τ m ^ e = c.τ m) ∧ c'.Y = c.Y ∧ c'.Y0 = c.Y0 ∧ c'.UnramifiedElements = c.UnramifiedElements ∧ ∀ M : CompletedChartRing c', ∀ᶠ k in atTop, ∃ T ⊇ S ∪ S₀, T.Finite ∧ T ⊆ c.UnramifiedElements ∧
    M.IsAdmissibleChartRing T k (p ^ k) ∧ M.IsAdmissibleChartRing (T ∪ X.ConstantField₃) k 0 ∧ ∀ (J : Subgroup c'.G) (i : J →* X.Au), J = (X.PointwiseFixingSubgroup T).subgroupOf c'.G → (∀ s, i s = s.1.1) → ∃ d θ Θ,
      IsDecompletedCocycleAtEveryPrime p (fun (s : J) (x : Matrix (Fin n) (Fin n) M.A) => x.map (s • ·)) (c'.κ ∘ i) (X.χ.comp i) (p ^ k) (fun s => (ρ (i s)).map (M.k ∘ zC p)) d θ Θ ∧
      ∀ a b, ‖(d.1 - 1) a b‖ ≤ δ ∧ ‖θ a b‖ ≤ p ^ k * δ ∧ ‖Θ a b‖ ≤ p ^ k * δ

end ProPGrothendieck.SenTheoryCharts
