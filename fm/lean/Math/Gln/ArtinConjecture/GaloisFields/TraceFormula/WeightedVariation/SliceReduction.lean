import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.Reduction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4
variable {k : Fld} [NumberField k] [IsCMField k]
def PerSlice : Prop := ∀ (_ : Tree) (_ : ArtinGalois.BaseChangeIntermediate.NearPar) (_ : TrMeas) (_ : SliceN') (_ : SMa') (_ : SMb') (_ : SMc'),
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ n O, R ≤ n → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁,
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, M₀ < M → M < 2 * M₀ → ∃ K : ℝ, ∀ i,
    ∀ r ∈ Finset.Icc 1 R, ∀ (t : ValuationSlice k) (Sg : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ),
      (g.Z r).Unr Sg → (g.Z r).InPoincareClosure Sg ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) →
      (g.Z r).IsWhittakerSpectralMeasure Sg ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) ν d →
      (slice g _ r (S.Φ i 0) M t = 0 → ∫⁻ x, SpectralDataWeight T Sg r (η * M) x * ‖d x‖₊ ∂ν = 0) ∧
      ∫⁻ x, SpectralDataWeight T Sg r (η * M) x * ‖d x‖₊ ∂ν ≤ ENNReal.ofReal (K * Tw.T i.1 ^ (C * M) * Tw.X i.1 ^ O' * max 1 t.Q ^ O' *
        t.Q ^ (-(M / 2)) * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ) * (M / 2)))
def SumOverSlices : Prop := PerSlice → Core
theorem core_of (hP : ArtinGaloisProofs.a12_l4n.PerSlice) (hS : ArtinGaloisProofs.a12_l4n.SumOverSlices) : ArtinGaloisProofs.a12_l4n.Core := hS hP
end ArtinGaloisProofs.a12_l4n
