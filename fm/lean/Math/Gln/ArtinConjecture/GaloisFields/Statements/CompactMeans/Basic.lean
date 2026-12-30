import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.NormalizingTranslation
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.WhittakerFamily
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def KMean0 : Prop := LocalWhittakerBounds₂ → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k]
  [Algebra F k] (G : Glob F k) (Q : QS G), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ (n : ℕ) (sp : Prop), sp →
  ∀ (hμ : Measure (grp n sp)), IsProbabilityMeasure hμ → hμ.IsMulLeftInvariant →
  ∀ t₁ : GL (Fin (2 * n + 1)) Q.x.K, t₁.val.IsDiag → ∃ c : ℂ, c ≠ 0 ∧ (SplitAdditiveCharactersUnramified G Q → t₁ = 1 → c = 1) ∧
  ∀ (ζ : Circle) (W₁ W₂ : grp n sp → Q.x.G (2 * n + 1) → ℂ) (e : grp n sp → Fin (2 * n + 1) → ℂ),
    FamHyp Q n sp t₁ ζ W₁ W₂ e → ∀ ω : Q.x.Kˣ →* ℂˣ, IsUnramifiedLocalCharacter ω → (ω Q.D.ϖ : ℂ) = ((ζ : ℂ) ^ (2 * n + 1))⁻¹ →
    ∀ g₁ g₂, Integrable (fun o => W₁ o g₁ * W₂ o g₂) hμ ∧
      Q.SplitWhittakerOfTestFunction (conjugateMaximalCompactTestFunction Q n t₁ c ω) g₁ g₂ = ∫ o, W₁ o g₁ * W₂ o g₂ ∂hμ

def MeanIdentityHeckeCombinations : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k]
  [Algebra F k] (G : Glob F k) (Q : QS G), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ (n : ℕ) (sp : Prop), sp →
  ∀ (hμ : Measure (grp n sp)), IsProbabilityMeasure hμ → hμ.IsMulLeftInvariant →
  ∀ t₁ : GL (Fin (2 * n + 1)) Q.x.K, t₁.val.IsDiag → ∀ (c : ℂ) (ζ : Circle)
    (W₁ W₂ : grp n sp → Q.x.G (2 * n + 1) → ℂ) (e : grp n sp → Fin (2 * n + 1) → ℂ),
    FamHyp Q n sp t₁ ζ W₁ W₂ e → ∀ ω : Q.x.Kˣ →* ℂˣ, IsUnramifiedLocalCharacter ω →
    (∀ g₁ g₂, Integrable (fun o => W₁ o g₁ * W₂ o g₂) hμ ∧
      Q.SplitWhittakerOfTestFunction (conjugateMaximalCompactTestFunction Q n t₁ c ω) g₁ g₂ = ∫ o, W₁ o g₁ * W₂ o g₂ ∂hμ) →
    ∀ (ν : (Bool × ℕ+) →₀ ℕ) (J : ℕ) (cc : Fin J → ℂ)
      (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k))),
      (∀ a₁ a₂ : Fin (2 * n + 1) → ℂ, (∀ b, a₁ b ≠ 0) → (∀ b, a₂ b ≠ 0) →
        ∑ j, cc j * ((l j).map fun p => sphericalHeckeEigenvalue₂ Q.w (if p.1 then a₂ else a₁) p.2).prod = symMono sp a₁ a₂ ν) →
      (∃ C : ℝ, ∀ o, ‖locMono n sp ζ ν o‖ ≤ C) ∧
      ∀ g₁ g₂, Integrable (fun o => locMono n sp ζ ν o * W₁ o g₁ * W₂ o g₂) hμ ∧
        Q.SplitWhittakerOfTestFunction (phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) J cc l) g₁ g₂ = ∫ o, locMono n sp ζ ν o * W₁ o g₁ * W₂ o g₂ ∂hμ

def WhittakerCompactMean : Prop := LocalWhittakerBounds₂ → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k]
  [Algebra F k] (G : Glob F k) (Q : QS G), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy → ∀ (n : ℕ) (sp : Prop), sp →
  ∀ (hμ : Measure (grp n sp)), IsProbabilityMeasure hμ → hμ.IsMulLeftInvariant →
  ∀ t₁ : GL (Fin (2 * n + 1)) Q.x.K, t₁.val.IsDiag → ∃ c : ℂ, c ≠ 0 ∧ (SplitAdditiveCharactersUnramified G Q → t₁ = 1 → c = 1) ∧
  ∀ (ζ : Circle) (W₁ W₂ : grp n sp → Q.x.G (2 * n + 1) → ℂ) (e : grp n sp → Fin (2 * n + 1) → ℂ),
    FamHyp Q n sp t₁ ζ W₁ W₂ e → ∀ ω : Q.x.Kˣ →* ℂˣ, IsUnramifiedLocalCharacter ω → (ω Q.D.ϖ : ℂ) = ((ζ : ℂ) ^ (2 * n + 1))⁻¹ →
    ∀ (ν : (Bool × ℕ+) →₀ ℕ) (J : ℕ) (cc : Fin J → ℂ)
      (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k))),
      (∀ a₁ a₂ : Fin (2 * n + 1) → ℂ, (∀ b, a₁ b ≠ 0) → (∀ b, a₂ b ≠ 0) →
        ∑ j, cc j * ((l j).map fun p => sphericalHeckeEigenvalue₂ Q.w (if p.1 then a₂ else a₁) p.2).prod = symMono sp a₁ a₂ ν) →
      (∃ C : ℝ, ∀ o, ‖locMono n sp ζ ν o‖ ≤ C) ∧
      ∀ g₁ g₂, Integrable (fun o => locMono n sp ζ ν o * W₁ o g₁ * W₂ o g₂) hμ ∧
        Q.SplitWhittakerOfTestFunction (phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) J cc l) g₁ g₂ = ∫ o, locMono n sp ζ ν o * W₁ o g₁ * W₂ o g₂ ∂hμ
end ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity
