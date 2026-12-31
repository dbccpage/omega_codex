import Gln.ArtinConjecture.GaloisFields.TraceFormula.WeightedVariation.SliceReduction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l4n
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L4
variable {k : Fld} [NumberField k] [IsCMField k]
def Vanish : Prop := SMa' → ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (r : ℕ) (Z : Fix k r), 0 < r →
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ) (s : ℝ),
    Z.Unr Sg → Z.InPoincareClosure Sg 0 → Z.IsWhittakerSpectralMeasure Sg 0 ν d → ∫⁻ x, SpectralDataWeight T Sg r s x * ‖d x‖₊ ∂ν = 0
def FiniteWeightBound : Prop := ∀ (_ : Tree) (_ : ArtinGalois.BaseChangeIntermediate.NearPar) (_ : TrMeas) (_ : SliceN') (_ : SMa') (_ : SMb') (_ : SMc'),
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ n O, R ≤ n → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁,
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, M₀ < M → M < 2 * M₀ → ∃ K : ℝ, ∀ i,
    ∀ r ∈ Finset.Icc 1 R, ∀ (t : ValuationSlice k) (Sg : Finset (RamanujanSelberg.Pl k)) (ν : Measure (ArtinGalois.Pair.Dat k)) (d : ArtinGalois.Pair.Dat k → ℂ),
      (g.Z r).Unr Sg → (g.Z r).InPoincareClosure Sg ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) →
      (g.Z r).IsWhittakerSpectralMeasure Sg ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) ν d →
      ∃ f : ArtinGalois.Pair.Dat k → ENNReal, Measurable f ∧ (∀ᵐ x ∂ν, WXw T Sg r (fun c _ => CcF c.2.1 ^ (η * M)) x ≤ f x) ∧
      ∫⁻ x, f x * ‖d x‖₊ ∂ν ≤ ENNReal.ofReal (K * Tw.T i.1 ^ (C * M) *
        Tw.X i.1 ^ O' * max 1 t.Q ^ O' * t.Q ^ (-(M / 2)) * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ) * (M / 2)))
end ArtinGaloisProofs.a12_l4n
