import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BernsteinTypes.ToralTypeStatements
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CountOperators
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

def SphUnr : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B), D.SatisfiesStandingConditions →
  ∀ (w : RamanujanSelberg.Pl D.K), D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ →
    ∀ σ, ArtinGalois.Aut.Loc w φ σ → (FixedVectorsOfSet σ (IntegralGeneralLinear₃ D w) ≠ ⊥ ↔ UnrAt w φ)

def UnramifiedHeckeOfSpherical : Prop := CountOps → FormPartLocalHeckeAction → HeckeLocalNonzero → SphUnr → UnramifiedHeckeAction
end ArtinGalois.Fam
