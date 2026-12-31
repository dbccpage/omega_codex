import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.GradedPolynomialResolutionStatement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.ExplicitLeviDataStatement
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open scoped Classical
open ArithmeticGroupCohomology AutomorphicCohomology AutomorphicCohomology.ParabolicLevelStatements KosQ

def GradedLeviReduction : Prop :=
  CohIso → PolResG → LeviStructureExists → ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (S : Finset (AdelicSymplecticBasics.Pl E)) (m : AdelicSymplecticBasics.Pl E → ℕ) (a b : ℕ)
    (σ' : Finset ℕ) (φ : TS S (a + b) →ₐ[ℂ] MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ)
    (A : (principalLevel₂ (E := E) (a + b) m).Act (TS S (a + b)))
    (B : (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).Act
      (MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ))
    (l : ArtinGalois.RCt.WeightWithModels E (a + b)) (W : GLq E (a + b) →* Matrix l.δ l.δ ℂ),
    (∀ v ∉ S, m v = 0) → IsSat (S := S) (a := a) (b := b) φ → IsSph A →
    (∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) →
    (∀ v i, B.op (MvPolynomial.X (v, .inl i)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b))
      (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin a)) (UnitaryTraceFormula.tk v.1 a (i.val + 1))) ∈
        (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) →
    (∀ v i, B.op (MvPolynomial.X (v, .inr i)) - MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _)
      (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin b)) (UnitaryTraceFormula.tk v.1 b (i.val + 1))) ∈
        (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal) →
    ∃ (ι : RefinedParabolic E a b σ' →* parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a) (pj : parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (a + b) a →* GLa E a × GLa E b)
      (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ) (π : RefinedParabolic E a b σ' →* GLq E a × standardParabolic E b σ')
      (sec : GLq E a × standardParabolic E b σ' →* RefinedParabolic E a b σ') (ad : GLq E a × standardParabolic E b σ' →* Matrix κ κ ℝ)
      (u : π.ker → κ → ℝ) (U : (κ → ℝ) → Matrix l.δ l.δ ℂ)
      (W' : GLq E a × GLq E b →* Matrix (Finset κ × l.δ) (Finset κ × l.δ) ℂ),
      (∀ q, (ι q).1 = rationalToAdelicGL₅ E (a + b) q.1) ∧ IsLeviProjection a b pj ∧
      AbPar ι ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype)) π sec pj (ParabolicPrincipalLevel₂ E a b m)
        (W.comp (RefinedParabolic E a b σ').subtype) ad u U ∧
      (∀ x, W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ').subtype) x =
        Matrix.kroneckerMap (· * ·) (LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam (ad x⁻¹).transpose)) (W.comp (RefinedParabolic E a b σ').subtype (sec x))) ∧
      ArtinGalois.RCt.IsAlgebraicRepresentationGL (W'.comp (MonoidHom.inl _ _)) ∧ ArtinGalois.RCt.IsAlgebraicRepresentationGL (W'.comp (MonoidHom.inr _ _)) ∧ LeviExplicitStructureOfWeight l U W' ∧
      ∀ (t : TS S (a + b)) (n : ℕ),
        (∀ i b', i + b' = n → ∃ (δ'' : Type) (_ : Fintype δ'') (_ : DecidableEq δ'')
          (W'' : GLq E a × GLq E b →* Matrix δ'' δ'' ℂ) (z : (Finset κ × l.δ → ℂ) →ₗ[ℂ] (δ'' → ℂ)),
          Model U W' i W'' z ∧
          ∀ x : coefficientCohomology B (matRep (W''.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ').subtype)))
            ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype)) b', φ t • x = 0) →
        ∀ x : coefficientCohomology A (matRep (W.comp (standardParabolic E (a + b) (insert a (σ'.image (a + ·)))).subtype))
          ((rationalToAdelicGL₅ E (a + b)).comp (standardParabolic E (a + b) (insert a (σ'.image (a + ·)))).subtype) n, t ^ (n + 1) • x = 0

end ArtinAllFieldsProofs.P3_11
