import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.CuspidalRepresentations
open NumberField MeasureTheory
noncomputable section
namespace LocalHarmonicAnalysis
open AutomorphicRepresentationsGL
def CuspIsometricEquivalent {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (π π' : Cusp K ι) : Prop :=
  ∃ (U : Submodule ℂ (GA K ι → ℂ)) (T : (GA K ι → ℂ) →ₗ[ℂ] (GA K ι → ℂ)), U ≠ ⊥ ∧ U ≤ π.1 ∧ SymplecticTransfer.IsRightInvariantSpace U ∧
    (∀ φ ∈ U, T φ ∈ π'.1 ∧ ∀ g, T (SymplecticTransfer.rt g φ) = SymplecticTransfer.rt g (T φ)) ∧
    ∀ (μ : Measure (G1 K ι)) D, μ.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K ι) D μ → ∀ φ ∈ U,
      eLpNorm (res1 (T φ)) 2 (μ.restrict D) = eLpNorm (res1 φ) 2 (μ.restrict D)
def MultiplicityOne₃ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π π' : Cusp K (Fin n)), CuspIsometricEquivalent π π' → π = π'
end LocalHarmonicAnalysis
