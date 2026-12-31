import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.BaseChangeLemmaOfInputs
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicAnalyticInputs
def TracePolynomials (n : ℕ) (sp : Prop) : Subalgebra ℂ (grp n sp → ℂ) :=
  Algebra.adjoin ℂ {f | ∃ m : ℕ, (f = fun g => (g.val.val ^ m).trace) ∨ f = fun g => star (g.val.val ^ m).trace}
def snocInvProd {n : ℕ} (x : Fin (2 * n) → ℂ) : Fin (2 * n + 1) → ℂ := Fin.snoc x (∏ i, x i)⁻¹
def tSp {n : ℕ} (x : Fin n → ℂ) : Fin (2 * n + 1) → ℂ := fun a => if h0 : a.val = 0 then 1 else
  if hb : a.val ≤ n then x ⟨a.val - 1, by omega⟩ else (x ⟨2 * n - a.val, by have := a.isLt; omega⟩)⁻¹
def WeylSU : Prop := ∀ (n : ℕ) (sp : Prop), sp → ∀ μ : Measure (grp n sp), IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
  ∀ F ∈ TracePolynomials n sp, ∫ g, F g ∂μ = ((2 * n + 1).factorial : ℂ)⁻¹ *
    torusMean fun x => F (mkG n sp (Matrix.diagonal (snocInvProd x))) * (‖weylNumeratorGL 0 (snocInvProd x)‖ ^ 2 : ℝ)
def WeylIntegrationSymplectic : Prop := ∀ (n : ℕ) (sp : Prop), ¬ sp → ∀ μ : Measure (grp n sp), IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
  ∀ F ∈ TracePolynomials n sp, ∫ g, F g ∂μ = ((2 ^ n * n.factorial : ℕ) : ℂ)⁻¹ *
    torusMean fun x => F (mkG n sp (Matrix.diagonal (tSp x))) * (‖weylNumeratorSp 0 x‖ ^ 2 : ℝ)
def MeanOne : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ n₀, ∀ n ≥ n₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ i (m : ℕ) (π : Fin m → Form k) (z : Fin m → ℂ), ∑ a, (base T).rank (π a) ≤ R → (∀ a, -th R / 8 < (z a).re) →
    (W0 T Tw n gc).placewiseMean i 1 (∑ a, sh ((W0 T Tw n gc).dat (π a)) (z a)) = 1
def EWeylSU : Prop := WeylSU
def WeylSymplecticInput : Prop := WeylIntegrationSymplectic
def EMeanOne : Prop := WeylSU → WeylIntegrationSymplectic → SatakeBoundAndDual → PlAx → CompactGroupMomentBounds → MeanOne
def GroupMomentLemmaOfWeylIntegration : Prop := WeylSU → WeylIntegrationSymplectic → GroupMomentLemmaReduction
def GroupMomentMeanOfWeylIntegration : Prop := WeylSU → WeylIntegrationSymplectic → GroupMomentMeanReduction
def CoefficientsOfWeylIntegration : Prop := WeylSU → WeylIntegrationSymplectic → CoefficientsOfMomentBounds
end ArtinGalois.BaseChangeLemmaOfInputs
