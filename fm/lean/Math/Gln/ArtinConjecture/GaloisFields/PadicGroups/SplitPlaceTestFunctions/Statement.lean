import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.NormalizingTranslation
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.SatakeExpansions
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.WhittakerFamily
import Gln.ArtinConjecture.GaloisFields.Statements.CompactMeans.Basic
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.SatM
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


def KOmega : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (u : ℂ), ‖u‖ = 1 →
  ∃ ω : x.Kˣ →* ℂˣ, IsUnramifiedLocalCharacter ω ∧ (ω D.ϖ : ℂ) = u ∧ ∀ z, ‖(ω z : ℂ)‖ = 1

def BasicFunctionHeckeProperties : Prop := ∀ n : ℕ, 1 ≤ n → ∀ O₁ : ℕ, ∃ O : ℕ, ∀ (F k : Type) [Field F] [NumberField F] [Field k]
  [NumberField k] [Algebra F k] (G : Glob F k) (Q : QS G), IsCompactMeasureNormalized Q.D → IsCompactMeasureNormalized Q.Dy →
  ∀ t₁ : GL (Fin (2 * n + 1)) Q.x.K, t₁.val.IsDiag → ∃ C : ℝ, 1 ≤ C ∧ (t₁ = 1 → C = 1) ∧
  ∀ (c : ℂ) (ω : Q.x.Kˣ →* ℂˣ), IsUnramifiedLocalCharacter ω → (∀ z, ‖(ω z : ℂ)‖ = 1) →
    (t₁ = 1 → c = 1 → ∀ s, IsPrincipalCongruent s 0 → conjugateMaximalCompactTestFunction Q n t₁ c ω s = 1) ∧
    (∀ r ≤ n, ∀ b : ℕ, (t₁ = 1 ∨ ⌈C⌉₊ ≤ b) → CornerLoc (conjugateMaximalCompactTestFunction Q n t₁ c ω) r b) ∧
    (∀ s (x₁ x₂ : GL (Fin (2 * n + 1)) Q.x.K), x₁ ∈ RamanujanSelberg.KO Q.w _ → x₂ ∈ RamanujanSelberg.KO Q.w _ →
      conjugateMaximalCompactTestFunction Q n t₁ c ω ((t₁ * x₁ * t₁⁻¹).val⁻¹ * s * (t₁ * x₂ * t₁⁻¹).val) = conjugateMaximalCompactTestFunction Q n t₁ c ω s) ∧
    ∀ (L : ℝ) (J : ℕ) (cc : Fin J → ℂ) (l : Fin J → List (Bool × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k))),
      1 ≤ L → HeckeListBounded Q.w (2 * n + 1) Q.D.ϖ L J cc l (L ^ O₁) →
      Q.Test ω (phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) J cc l) ∧
      (∃ V ∈ 𝓝 (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K), ∀ h : Q.x.G (2 * n + 1), h.val ∈ V →
        (∀ s, phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) J cc l (h.val⁻¹ * s) = phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) J cc l s ∧
          phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) J cc l (s * h.val) = phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) J cc l s) ∧
        t₁⁻¹ * h * t₁ ∈ RamanujanSelberg.KO Q.w (2 * n + 1)) ∧
      ∃ (B : ℝ) (a : ℕ) (y : ℕ → ℝ), SplitLocalBounds (phiNu Q n t₁ (conjugateMaximalCompactTestFunction Q n t₁ c ω) J cc l) B a y ∧
        B ≤ C * ‖c‖ * L ^ O ∧ (Q.x.q : ℝ) ^ a ≤ C * L ^ O ∧ ∀ r, y r ≤ C * L

end ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity
