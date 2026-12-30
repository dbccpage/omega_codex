import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.GradedLeviReductionStatement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.AlgebraicModelStatement
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.OuterTensorDecompositionStatement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.ProductOccurrenceStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open scoped Classical
open ArithmeticGroupCohomology AutomorphicCohomology AutomorphicCohomology.ParabolicLevelStatements KosQ

def OccurrenceOnLeviFactors : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (a b : ℕ) (σ' : Finset ℕ)
    (S : Finset (AdelicSymplecticBasics.Pl E)) (m : AdelicSymplecticBasics.Pl E → ℕ) (A : (principalLevel₂ (E := E) (a + b) m).Act (TS S (a + b)))
    (l : ArtinGalois.RCt.WeightWithModels E (a + b)) (W : GLq E (a + b) →* Matrix l.δ l.δ ℂ) (θ : TS S (a + b) →ₐ[ℂ] ℂ) (k : ℕ),
    0 < a → 0 < b → (∀ v ∉ S, m v = 0) → IsSph A →
    (∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) →
    ¬LocalisationVanishes (RingHom.ker θ) (coefficientCohomology A (matRep (W.comp (standardParabolic E (a + b) (insert a (σ'.image (a + ·)))).subtype))
      ((rationalToAdelicGL₅ E (a + b)).comp (standardParabolic E (a + b) (insert a (σ'.image (a + ·)))).subtype) k) →
    ∃ (φ : TS S (a + b) →ₐ[ℂ] MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ)
      (θ' : MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ →ₐ[ℂ] ℂ)
      (aA : (principalLevel₂ (E := E) a m).Act (TS S a)) (aB : (principalLevel₂ (E := E) b m).Act (TS S b))
      (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ) (U : (κ → ℝ) → Matrix l.δ l.δ ℂ)
      (W' : GLq E a × GLq E b →* Matrix (Finset κ × l.δ) (Finset κ × l.δ) ℂ)
      (i p q : ℕ) (δ'' : Type) (_ : Fintype δ'') (_ : DecidableEq δ'') (W'' : GLq E a × GLq E b →* Matrix δ'' δ'' ℂ)
      (z : (Finset κ × l.δ → ℂ) →ₗ[ℂ] (δ'' → ℂ)) (l₁ : ArtinGalois.RCt.WeightWithModels E a) (l₂ : ArtinGalois.RCt.WeightWithModels E b)
      (W₁ : GLq E a →* Matrix l₁.δ l₁.δ ℂ) (W₂ : GLq E b →* Matrix l₂.δ l₂.δ ℂ)
      (P : Matrix (l₁.δ × l₂.δ) δ'' ℂ) (P' : Matrix δ'' (l₁.δ × l₂.δ) ℂ),
      IsSat (S := S) (a := a) (b := b) φ ∧ θ'.comp φ = θ ∧ IsSph aA ∧ IsSph aB ∧
      LeviExplicitStructureOfWeight l U W' ∧ i + p + q = k ∧ Model U W' i W'' z ∧ P * P' = 1 ∧
      (∀ γ, W₁ γ = Matrix.of (l₁.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) ∧
      (∀ γ, W₂ γ = Matrix.of (l₂.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) ∧
      (∀ g, P * W'' g = Matrix.kroneckerMap (· * ·) (W₁ g.1) (W₂ g.2) * P) ∧
      ¬LocalisationVanishes (RingHom.ker (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inl))))
        (coefficientCohomology aA (matRep (W₁.comp (standardParabolic E a ∅).subtype)) ((rationalToAdelicGL₅ E a).comp (standardParabolic E a ∅).subtype) p) ∧
      ¬LocalisationVanishes (RingHom.ker (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inr))))
        (coefficientCohomology aB (matRep (W₂.comp (standardParabolic E b σ').subtype)) ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype) q)

def CoreB1 : Prop :=
  CohIso → ModuleLyingOver₂ → PolResG → GradedProductAnnihilation → LeviStructureExists → GradedLeviReduction → ModEx → AlgRepSumOuterTensor → LeviProductOccurrence → OccurrenceOnLeviFactors

end ArtinAllFieldsProofs.P3_11
