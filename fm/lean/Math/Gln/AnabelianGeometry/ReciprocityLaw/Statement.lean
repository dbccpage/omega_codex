import Gln.AnabelianGeometry.ReciprocityLaw.Curves
import Gln.Results.Clauses.AbelianVarieties.Statements.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Filter Polynomial

section representations
variable {L : Type} [Field L] [NumberField L] {ℓ N : ℕ} [Fact ℓ.Prime]
  (ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ])

def HasWeilNumbers : Prop :=
  ∃ t : AbelianCuspForms.Rep L ℓ N, AbelianCuspForms.Semisimple t ∧
    (∀ σ, (t σ).val.charpoly = (matrixOver ρ _ σ).charpoly) ∧ AbelianCuspForms.WeilOfWeightOne t

def MatchesForms (ι : PadicAlgCl ℓ ≃+* ℂ) {r : ℕ} (π : Fin r → AbelianCuspForms.WeightForm L) : Prop :=
  ∀ᶠ w in cofinite, ∀ σ, IsFrobenius w σ →
    (matrixOver ρ _ σ).charpoly.map ι.toRingHom = AbelianCuspForms.polynomial (∑ i, (π i).α) 1 w

def IsAutomorphic : Prop := ∃ (ι : _) (r : ℕ) (π : Fin r → _), MatchesForms ρ ι π

end representations

namespace Extension
variable {K : Type} [Field K] [NumberField K] (X : Extension K)

def IsLocallyCurve : Prop :=
  NaturalDensityOne {v : Place K | X.IsCurveOver (v.adicCompletion K)} ∧
    ∃ (p : ℕ) (_ : Fact p.Prime), X.FinitelyRamified p

def HasCurveWeights : Prop :=
  {v | X.WeightsAt v}.HasDirichletDensity 1 ∧ ∃ (p : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧
    (∀ v : Place K, (p : 𝓞 K) ∈ v.asIdeal → X.WeightsAt v) ∧ X.FinitelyRamified p ∧
    ∀ (Y : X.Level) (V : Y.Layer p), ¬ HasFiniteConstituent V.ρ

def HasWeilLayers : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (Y : X.Level) (V : Y.Layer ℓ), HasWeilNumbers V.ρ

def HasAutomorphicLayers : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (Y : X.Level) (V : Y.Layer ℓ), IsAutomorphic V.ρ

structure Reciprocity : Prop where
  equivalent : [X.IsCurve, X.IsLocallyCurve, X.HasCurveWeights, X.HasWeilLayers,
    X.HasAutomorphicLayers].TFAE
  layers : ∀ R : OpenSubgroup X.E, ∃ Y : X.Level, Y.R = R ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (Y.Layer ℓ)
  enough : {v : Place ℚ | ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : 𝓞 ℚ) ∈ v.asIdeal →
    ∀ R : OpenSubgroup X.E, ∃ (Y : X.Level) (V : Y.Layer ℓ), Y.R ≤ R ∧
      (HasWeilNumbers V.ρ ∨ IsAutomorphic V.ρ)}.HasDirichletDensity 1 → X.IsCurve
  everyPlace : X.IsCurve → ∀ v : Place K, X.IsCurveOver (v.adicCompletion K) ∧ X.WeightsAt v
  everyPrime : X.IsCurve → ∀ (p : ℕ) [Fact p.Prime], X.FinitelyRamified p ∧
    ∀ (Y : X.Level) (V : Y.Layer p), ¬ HasFiniteConstituent V.ρ
  compatible : X.IsCurve → X.Compatible
  forms : X.IsCurve → ∀ Y : X.Level, ∃ (r : ℕ) (π : Fin r → AbelianCuspForms.WeightForm Y.L),
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (V : Y.Layer ℓ) ι, MatchesForms V.ρ ι π

end Extension

def ReciprocityLaw : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.Reciprocity

def BothCasesOccur : Prop :=
  ∀ g n : ℕ, 2 < 2 * g + n → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (X X' : Extension K),
    X.IsHyperbolic ∧ X.HasType g n ∧ X.IsCurve ∧ X'.IsHyperbolic ∧ X'.HasType g n ∧ ¬ X'.IsCurve

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
