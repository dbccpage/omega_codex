import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.DescentsToralLevelZero
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

def DatumHasNeatLevel : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D), D.SatisfiesStandingConditions → D.S0p →
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1), (D.noR K1 h.1.1).Neat

def DescentLocalProperties : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties → AxisWeightMapUnique → DescentsExistUnique →
  ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1) φ1, A.IsDescE η K1 φ1 →
    (∀ w, Toral w φ1) ∧ (∀ w, ¬ (D.noR K1 h.1.1).LiesAbovePlaceSet₂ D.P w → UnrAt w φ1) ∧ (η = 1 → ∀ w, UnrAt w φ1) ∧
    ∀ j (χ : Arith (D.noR K1 h.1.1)), A.IsWeightToAxisArtinMap j → χ.μ = η.comp j →
      ∀ (v : (D.noR K1 h.1.1).P) (w : RamanujanSelberg.Pl K1), PlaceLiesAbove w v.1 → Ord (D := D.noR K1 h.1.1) (lamOf χ) v.1 (χ.χ v) w φ1

def PWt : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties → AxisWeightMapUnique → DescentsExistUnique →
  ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1) φ1, A.IsDescE η K1 φ1 →
    ∀ j (χ : Arith (D.noR K1 h.1.1)), A.IsWeightToAxisArtinMap j → χ.μ = η.comp j → HasWt (D := D.noR K1 h.1.1) (lamOf χ) φ1

def DescentGaloisInvariant : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties → AxisWeightMapUnique → DescentsExistUnique →
  ∀ (B : Base) (D : Datum B) (A : F0 D) η, A.Ari η → D.SatisfiesStandingConditions → D.S0p →
  ∀ (K1 : Fld) [NumberField K1] (h : A.Mid K1) φ1, A.IsDescE η K1 φ1 →
    (D.noR K1 h.1.1).IsGal → IsInv (D := D.noR K1 h.1.1) φ1

def DescentLocalPropertiesOfWeights : Prop := ArtinGalois.Fam.DescentsExistUnique.WtPsi → DescentLocalProperties
def DescentWeightOfCharacterWeights : Prop := ArtinGalois.Fam.DescentsExistUnique.WtPsi → PWt
def N_join : Prop := DatumHasNeatLevel → DescentLocalProperties → PWt → DescentGaloisInvariant → FamilyFormImplication
end ArtinGalois.Fam.DescentsToralLevelZero
