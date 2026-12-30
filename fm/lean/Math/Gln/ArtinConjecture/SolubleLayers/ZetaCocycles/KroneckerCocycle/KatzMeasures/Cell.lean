import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.Moment
noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Katz
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n]
  [Nonempty n] {Z : Set (n → Af k)}

theorem cell_witt (hX : X.mixed = ∅) (hZ : X.IsFin Z) {μ t} (hμ : X.IsResidue Z μ) (ht : X.HasValues Z μ t) {γ x u}
    (h : IsCell X Z γ x u) (et : ∀ i, ∀ σ ∈ X.Φ, ‖X.ι (σ (x i))‖ ≤ ‖X.ι (σ γ)‖) :
    (∏ a : n × X.Φ, X.ι (a.2.1 γ) / X.Ω a.2) * t (cell X γ x u 0 0) ∈ Witt p :=
  have := Fact.mk hZ; h.witt hX hμ ht et

theorem cell_moment (hX : X.mixed = ∅) (hZ : X.IsFin Z) {μ t} (hμ : X.IsResidue Z μ) (ht : X.HasValues Z μ t)
    (e e' : n × X.Φ → ℕ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ γ x u, IsCell X Z γ x u →
      (∀ σ ∈ X.Φ, ‖X.ι (σ γ)‖⁻¹ ≤ η ∧ ‖X.ι (star (σ γ))‖ ≤ η) →
      (∀ a, ‖X.ι (emb X.Φ u a)‖ ≤ R ∧ ‖X.ι (star (emb X.Φ x a))‖ ≤ R) →
      ‖(∏ a : n × X.Φ, X.ι (a.2.1 γ) / X.Ω a.2) * (t (cell X γ x u e e') - (∏ a, (X.Ω a.2 * X.ι (emb X.Φ u a)) ^ e a *
        (X.Ω a.2 / X.ι (2 * π * Complex.I) * X.ι (star (emb X.Φ x a))) ^ e' a) * t (cell X γ x u 0 0))‖ ≤ ε :=
  have := Fact.mk hZ; moments hX hμ ht e e' R hε

end ArtinSoluble.Z.K.Katz
