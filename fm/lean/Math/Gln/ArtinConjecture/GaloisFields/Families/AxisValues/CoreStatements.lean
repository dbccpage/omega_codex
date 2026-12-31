import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.CycleStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.InertHeckePolyShape
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
variable {B : Base} {D : Datum B}


def AxisValuesAtAlmostAllPlaces : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B), InHecke2 → CoefficientRingProperties → WeightRingProperties → AxisWeightMapUnique → A.ValIn c →
  ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, ∀ P f, Lies P w → IsFrob D.K P f → A.ω f = -1 → ∀ (bl : Blk A f⁻¹) (i : Fin B.b),
    (Function.Injective bl.x ∧ Function.Injective bl.y ∧ ∀ k k', bl.x k ≠ bl.y k' ∧ bl.x k ≠ bl.z ∧ bl.y k ≠ bl.z) →
    ∃ (η₁ : A.Wax →* (Ql B.p)ˣ) (E : Subfield (Ql B.p)) (v : Ql B.p → ℤ),
      (∀ n : ℕ, A.Ari (η₁ ^ n) ∧ (∃ e : A.AxisIwasawaAlgebra c →+* Ql B.p, A.EvI (η₁ ^ n) e) ∧ A.ContainsFrobeniusValues (η₁ ^ n) E) ∧
      (∀ a ∈ E, ∀ b ∈ E, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b) ∧
      (∀ k, psp A bl k ∈ E ∧ etp A bl η₁ k ∈ E) ∧
      (A.ψ ((A.t bl.z)⁻¹ * f⁻¹ * A.t bl.z)).val 0 0 ∈ E ∧ ((η₁ (A.xi ((A.t bl.z)⁻¹ * f⁻¹ * A.t bl.z)) : Ql B.p) ∈ E) ∧
      Odd (v (etp A bl η₁ i)) ∧ ∀ k, k ≠ i → v (etp A bl η₁ k) ≠ v (etp A bl η₁ i)
def FamilyValueOfAxisValues : Prop := AxisValuesAtAlmostAllPlaces → InertHeckePolyShapeImplication
def AxisValuesOfCharacterWeights : Prop := ∀ [CanP], AutomorphicInputs → ArtinGalois.Fam.DescentsExistUnique.WtPsi → AxisValuesAtAlmostAllPlaces
end ArtinGalois.Fam.InertHeckePolyShape
