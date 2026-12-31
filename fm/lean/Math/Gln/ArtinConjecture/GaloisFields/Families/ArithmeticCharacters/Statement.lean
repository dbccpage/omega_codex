import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.ShapeStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.ArithmeticCharacterExtension
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

def CharacterWithExponentExists : Prop := ∀ (B : Base) (D : Datum B) (τ0 : D.F →+* Ql B.p) (v0 : RamanujanSelberg.Pl D.F), v0 ∈ D.P → Ind τ0 v0 →
  ∃ μ : WeightGroup D →* (Ql B.p)ˣ, ∀ n : ℕ, ∃ χ : Arith D, χ.μ = μ ^ n ∧ ∀ τ, χ.m τ = if τ = τ0 then n else 0

def WeightCharacterExtends : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (j : WeightGroup D →* A.Wax), Continuous j → Function.Injective j →
  j.range.FiniteIndex → ∀ μ : WeightGroup D →* (Ql B.p)ˣ, Continuous (fun x => (μ x : Ql B.p)) →
  ∃ η : A.Wax →* (Ql B.p)ˣ, Continuous (fun g => (η g : Ql B.p)) ∧ η.comp j = μ

def PEv : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D) (c : Coef B), CoefficientRingProperties →
  ∀ η : A.Wax →* (Ql B.p)ˣ, Continuous (fun g => (η g : Ql B.p)) → ∃ e : A.AxisIwasawaAlgebra c →+* Ql B.p, A.EvI η e

def N_join : Prop := CharacterWithExponentExists → PEv → ArtinGalois.Fam.BlockValuations.WeightMinusOneCharacterExists
end ArtinGalois.Fam.ArithmeticCharacterExtension
