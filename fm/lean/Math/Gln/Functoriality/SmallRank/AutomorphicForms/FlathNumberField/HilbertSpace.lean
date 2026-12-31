import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Statement
open MeasureTheory
noncomputable section
namespace LocalHarmonicAnalysis.NumberFieldFlath
open SymplecticTransfer AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
instance (priority := high) measurableSpace_adelicGL : MeasurableSpace (AutomorphicRepresentationsGL.GA K (Fin n)) := borel _
instance : BorelSpace (AutomorphicRepresentationsGL.GA K (Fin n)) := ⟨rfl⟩
structure Dat (π : Cusp K (Fin n)) where
  s : ℂ
  E : URep (AutomorphicRepresentationsGL.GA K (Fin n))
  i : π.1 →ₗ[ℂ] E.E
  inj : Function.Injective i
  dense : DenseRange i
  eqv : ∀ g (φ : π.1), i ⟨rt g φ.1, π.rinv g _ φ.2⟩ = Complex.exp (s * tG g) • E.ρ g (i φ)
  compactApproximateIdentity₂ : ∃ μ : Measure (AutomorphicRepresentationsGL.GA K (Fin n)), IsFiniteMeasureOnCompacts μ ∧ CompactApproximateIdentity (ur E) μ
  conv : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (ν : Measure X) [IsFiniteMeasure ν] (p : X → AutomorphicRepresentationsGL.GA K (Fin n)), Continuous p →
    ∀ α : X → ℂ, Continuous α → ∀ φ : π.1, ∃ ψ : π.1, (ψ.1 = fun g => ∫ x, α x * φ.1 (g * p x) ∂ν) ∧
      i ψ = ∫ x, (α x * Complex.exp (s * tG (p x))) • E.ρ (p x) (i φ) ∂ν
end LocalHarmonicAnalysis.NumberFieldFlath
