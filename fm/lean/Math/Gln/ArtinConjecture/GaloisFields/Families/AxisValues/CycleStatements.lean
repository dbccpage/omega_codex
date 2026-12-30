import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.InertHeckePolyShape
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
variable {B : Base} {D : Datum B}

structure Blk (A : F0 D) (g : AbsGaloisRat) where
  z : Fin B.p
  x : Fin B.b → Fin B.p
  y : Fin B.b → Fin B.p
  hz : (A.t z)⁻¹ * g * A.t z ∈ Gal (D.kF ⊔ A.M)
  hxy : ∀ k, (A.t (x k))⁻¹ * g * A.t (y k) ∈ Gal (D.kF ⊔ A.M)
  hyx : ∀ k, (A.t (y k))⁻¹ * g * A.t (x k) ∈ Gal (D.kF ⊔ A.M)

def psp (A : F0 D) {g : AbsGaloisRat} (bl : Blk A g) (k : Fin B.b) : Ql B.p :=
  (A.ψ ((A.t (bl.x k))⁻¹ * g * A.t (bl.y k))).val 0 0 * (A.ψ ((A.t (bl.y k))⁻¹ * g * A.t (bl.x k))).val 0 0

def etp (A : F0 D) {g : AbsGaloisRat} (bl : Blk A g) (η : A.Wax →* (Ql B.p)ˣ) (k : Fin B.b) : Ql B.p :=
  (η (A.xi ((A.t (bl.x k))⁻¹ * g * A.t (bl.y k))) : Ql B.p) * η (A.xi ((A.t (bl.y k))⁻¹ * g * A.t (bl.x k)))

def Core : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B), InHecke2 → CoefficientRingProperties → WeightRingProperties → AxisWeightMapUnique → A.ValIn c →
  ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, ∀ P f, Lies P w → IsFrob D.K P f → A.ω f = -1 → ∀ (bl : Blk A f⁻¹) (i : Fin B.b),
    ∃ (η₁ : A.Wax →* (Ql B.p)ˣ) (E : Subfield (Ql B.p)) (v : Ql B.p → ℤ),
      (∀ n : ℕ, A.Ari (η₁ ^ n) ∧ (∃ e : A.AxisIwasawaAlgebra c →+* Ql B.p, A.EvI (η₁ ^ n) e) ∧ A.ContainsFrobeniusValues (η₁ ^ n) E) ∧
      (∀ a ∈ E, ∀ b ∈ E, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b) ∧
      (∀ k, psp A bl k ∈ E ∧ etp A bl η₁ k ∈ E) ∧
      (A.ψ ((A.t bl.z)⁻¹ * f⁻¹ * A.t bl.z)).val 0 0 ∈ E ∧ ((η₁ (A.xi ((A.t bl.z)⁻¹ * f⁻¹ * A.t bl.z)) : Ql B.p) ∈ E) ∧
      Odd (v (etp A bl η₁ i)) ∧ ∀ k, k ≠ i → v (etp A bl η₁ k) ≠ v (etp A bl η₁ i)

def N_join : Prop := Core → InertHeckePolyShapeImplication
def N_Core : Prop := ∀ [CanP], AutomorphicInputs → ArtinGalois.Fam.DescentsExistUnique.WtPsi → Core
end ArtinGalois.Fam.InertHeckePolyShape
