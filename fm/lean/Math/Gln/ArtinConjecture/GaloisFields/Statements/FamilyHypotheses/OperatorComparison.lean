import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.FibreComparison
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def ComparisonWithLeviOperators : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU) (i : ℕ),
        ∃ g : (Fin (C.rk n i) → Ql B.p) →ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i,
          (∀ x ∈ baseChangeCycles C n (chS f) i, g x = 0 ↔ x ∈ baseChangedBoundaries C n (chS f) i) ∧
          (baseChangeCycles C n (chS f) i).map g = P3 o i ∧
          (∀ (w : PlaceOutsideLevel D n) (j : Fin D.N), ∀ x ∈ baseChangeCycles C n (chS f) i,
            g (((C.opT n (T D c n w (j.val + 1)) i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (g x)) ∧
          (∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (j : ℕ), j ≤ B.b + 1 → ∀ x ∈ baseChangeCycles C n (chS f) i,
            g (((C.opL n w.1 true j i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D (o.P w j)) (g x)) ∧
          ∀ (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) (j : ℕ), j ≤ B.b → ∀ x ∈ baseChangeCycles C n (chS f) i,
            g (((C.opL n w.1 false j i).map (chS f)) *ᵥ x) = cohomologyEndomorphism i (cochainMapOfHom D (o.M w j)) (g x)

def LeviOperatorMatchOfComparison : Prop := ComparisonWithLeviOperators → CmpOpL
end ArtinGalois.Fam
