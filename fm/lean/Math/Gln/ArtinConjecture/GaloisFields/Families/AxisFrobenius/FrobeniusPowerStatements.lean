import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.FrobeniusPowerValuation
open ArtinGalois.Fam ArtinGalois.Fam.InertHeckePolyShape ArtinGalois.Fam.BlockValuations
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

def FrobPow2 : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D),
  ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, ∀ P f, Lies P w → IsFrob D.K P f → A.ω f = -1 → ∀ bl : ArtinGalois.Fam.InertHeckePolyShape.Blk A f⁻¹,
    (Function.Injective bl.x ∧ Function.Injective bl.y ∧ ∀ k k', bl.x k ≠ bl.y k' ∧ bl.x k ≠ bl.z ∧ bl.y k ≠ bl.z) →
    ∃ d : ℕ, Odd d ∧ ∀ k, ∃ φ, IsFrob (D.kF ⊔ A.M) ((A.t (bl.x k))⁻¹ • P) φ ∧
      A.xi ((A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k)) = A.xi φ ^ (-(d : ℤ))
def ValuationOfRefinedFrobeniusPower : Prop := FrobPow2 → HeckeFrob → PrimesApart → OrdAt2 → ArtinGalois.Fam.BlockValuations.CharacterValuationAtAlmostAllPlaces
end ArtinGalois.Fam.FrobeniusPowerValuation
