import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.CoreStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.BlockValuations
open ArtinGalois.Fam ArtinGalois.Fam.InertHeckePolyShape
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

def Shape {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (τ0 : D.F →+* Ql B.p) : Prop :=
  (∃ (j : WeightGroup D →* A.Wax) (χ : Arith D), A.IsWeightToAxisArtinMap j ∧ χ.μ = η.comp j ∧ ∀ τ, χ.m τ = if τ = τ0 then 1 else 0) ∧
  ∃ (σ : Qb →+* Ql B.p) (P : Ideal Zb), DworkFamily.St.Ind σ P ∧ ArtinGalois.Data.LieOverSamePlace A.Gv P A.Pv ∧ (∀ x ∈ B.E, σ x = B.jp x) ∧
    σ.comp (algebraMap D.F Qb) = τ0

def VIn {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (E : Subfield (Ql B.p)) : Prop :=
  (∀ (P : Ideal Zb) (f : AbsGaloisRat), P.IsMaximal → (B.p : Zb) ∉ P → IsFrob (D.kF ⊔ A.M) P f →
     (A.ψ f⁻¹).val 0 0 ∈ E ∧ (η (A.xi f⁻¹) : Ql B.p) ∈ E) ∧
  ∀ (P : Ideal Zb) (f : AbsGaloisRat) (m : ℤ) (j : Fin B.p), P.IsMaximal → (B.p : Zb) ∉ P → IsFrob D.K P f →
     (A.t j)⁻¹ * f ^ m * A.t j ∈ Gal (D.kF ⊔ A.M) →
     (A.ψ ((A.t j)⁻¹ * f ^ m * A.t j)).val 0 0 ∈ E ∧ (η (A.xi ((A.t j)⁻¹ * f ^ m * A.t j)) : Ql B.p) ∈ E

def WeightMinusOneCharacterExists : Prop := ∀ [CanP], AutomorphicInputs → ArtinGalois.Fam.DescentsExistUnique.WtPsi → ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B),
  InHecke2 → CoefficientRingProperties → WeightRingProperties → AxisWeightMapUnique → A.ValIn c →
  ∃ (η : A.Wax →* (Ql B.p)ˣ) (τ0 : D.F →+* Ql B.p),
    (∀ n : ℕ, A.Ari (η ^ n) ∧ ∃ e : A.AxisIwasawaAlgebra c →+* Ql B.p, A.EvI (η ^ n) e) ∧ Shape A η τ0

def NField : Prop := ∀ [CanP], AutomorphicInputs → ArtinGalois.Fam.DescentsExistUnique.WtPsi → ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B),
  InHecke2 → CoefficientRingProperties → WeightRingProperties → AxisWeightMapUnique → A.ValIn c →
  ∀ η : A.Wax →* (Ql B.p)ˣ, A.Ari η → ∃ E : Subfield (Ql B.p), FiniteDimensional ℚ E ∧ VIn A η E

def CharacterValuationAtAlmostAllPlaces : Prop := ∀ [CanP], AutomorphicInputs → ArtinGalois.Fam.DescentsExistUnique.WtPsi → ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B),
  InHecke2 → CoefficientRingProperties → WeightRingProperties → AxisWeightMapUnique → A.ValIn c →
  ∀ (η : A.Wax →* (Ql B.p)ˣ) (τ0 : D.F →+* Ql B.p) (E : Subfield (Ql B.p)),
    A.Ari η → Shape A η τ0 → FiniteDimensional ℚ E → VIn A η E →
  ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, ∀ P f, Lies P w → IsFrob D.K P f → A.ω f = -1 → ∀ (bl : ArtinGalois.Fam.InertHeckePolyShape.Blk A f⁻¹) (i : Fin B.b),
    (Function.Injective bl.x ∧ Function.Injective bl.y ∧ ∀ k k', bl.x k ≠ bl.y k' ∧ bl.x k ≠ bl.z ∧ bl.y k ≠ bl.z) →
    ∃ v : Ql B.p → ℤ, (∀ a ∈ E, ∀ b ∈ E, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b) ∧
      Odd (v (η (A.xi ((A.t (bl.x i))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x i))))) ∧
      ∀ k, k ≠ i → v (η (A.xi ((A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k)))) ≠
        v (η (A.xi ((A.t (bl.x i))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x i))))



def N_join : Prop := WeightMinusOneCharacterExists → NField → CharacterValuationAtAlmostAllPlaces → ArtinGalois.Fam.InertHeckePolyShape.AxisValuesOfCharacterWeights
end ArtinGalois.Fam.BlockValuations
