import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

def FormPartLocalHeckeOperator : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
    ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU)
      (ψ : RamifiedHeckeFunction D c W0 → (FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc))),
      (∀ h, IsTwistedHeckeOperator W0 f cc h (ψ h)) → ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w →
      ∀ h0, IsLocalHeckeFunction D c w h0 → ∀ hh : RamifiedHeckeFunction D c W0, IsLift w h0 hh → ∀ σ, ArtinGalois.Aut.Loc w φ σ →
      ∀ T : Module.End ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (Ucg (D := D) w)), IsLocT w h0 σ T →
        ((∃ z ∈ UnitPartEigenspace o D.β, cohomologyEndomorphism D.β (cochainMapOfHom D (ψ hh)) z ≠ 0) ↔ T ≠ 0)

def UnrLoc : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B), D.Neat → D.LevelSupportedAwayFromP →
  ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ u : c.O, u ≠ 0 →
  ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → ∀ σ, ArtinGalois.Aut.Loc w φ σ →
  ∀ T : Module.End ℂ (ArtinGalois.Fam.FixedVectorsOfSet σ (Ucg (D := D) w)),
    IsLocT w (fun g => if g ∈ IntegralGeneralLinear₃ D w then u else 0) σ T → (T ≠ 0 ↔ UnrAt w φ)

def UnramifiedHeckeOfLocal : Prop := FormPartLocalHeckeOperator → UnrLoc → UnramifiedHeckeAction
end ArtinGalois.Fam
