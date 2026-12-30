import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.GradedProductAnnihilationStatement
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.HighestWeightData
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open scoped Classical
open ArithmeticGroupCohomology AutomorphicCohomology

def LeviProductOccurrence : Prop :=
  GradedProductAnnihilation → ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (S : Finset (AdelicSymplecticBasics.Pl E)) (m : AdelicSymplecticBasics.Pl E → ℕ) (a b : ℕ) (σ' : Finset ℕ)
    (aA : (principalLevel₂ (E := E) a m).Act (TS S a)) (aB : (principalLevel₂ (E := E) b m).Act (TS S b))
    (B : (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).Act
      (MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ))
    (δ₁ δ₂ : Type) [Fintype δ₁] [DecidableEq δ₁] [Fintype δ₂] [DecidableEq δ₂]
    (W₁ : GLq E a →* Matrix δ₁ δ₁ ℂ) (W₂ : GLq E b →* Matrix δ₂ δ₂ ℂ)
    (W₁₂ : GLq E a × GLq E b →* Matrix (δ₁ × δ₂) (δ₁ × δ₂) ℂ)
    (θ' : MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ →ₐ[ℂ] ℂ) (n : ℕ),
    (∀ s, B.op (MvPolynomial.rename (Prod.map id Sum.inl) s) - MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b))
      (aA.op s) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) →
    (∀ s, B.op (MvPolynomial.rename (Prod.map id Sum.inr) s) - MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _)
      (aB.op s) ∈ (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) →
    (∀ g, W₁₂ g = Matrix.kroneckerMap (· * ·) (W₁ g.1) (W₂ g.2)) →
    (∀ p ≤ n, LocalisationVanishes (RingHom.ker (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inl))))
        (coefficientCohomology aA (matRep W₁) (rationalToAdelicGL₅ E a) p) ∨
      LocalisationVanishes (RingHom.ker (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inr))))
        (coefficientCohomology aB (matRep (W₂.comp (standardParabolic E b σ').subtype)) ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype) (n - p))) →
    LocalisationVanishes (RingHom.ker θ') (coefficientCohomology B (matRep (W₁₂.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ').subtype)))
      ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype)) n)

end ArtinAllFieldsProofs.P3_11
