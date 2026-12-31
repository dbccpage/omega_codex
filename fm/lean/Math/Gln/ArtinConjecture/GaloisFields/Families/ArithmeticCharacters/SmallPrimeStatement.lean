import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.Statements
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.TotallyComplexComposite
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Defs
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam.HeckeFrobeniusValues
open ArtinGalois.Fam ArtinGalois.Fam.FrobeniusPowerValuation ArtinGalois.Fam.BlockValuations
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam.GaloisReciprocityTransfer (compositeField)

instance numberField_compositum {B : Base} {D : Datum B} (A : F0 D) : NumberField (compositeField A) := ArtinGaloisProofs.InertiaFiniteIndex.nf_G A


def SmallJ : Prop := AutomorphicInputs → ∀ (B : Base) (D : Datum B) (A : F0 D) (j : WeightGroup D →* A.Wax), A.IsWeightToAxisArtinMap j →
  ∀ P : Ideal Zb, P.IsMaximal → LieOverSamePlace A.Gv P A.Pv →
  ∃ v : D.P, P.under (𝓞 D.F) = v.1.asIdeal ∧ ∀ (hP : P.IsMaximal) (ho : P.under (𝓞 D.F) = v.1.asIdeal)
    (g : AbsGaloisRat) (hg : g ∈ WeilDeligneTheory.WW D.F P) (x : (v.1.adicCompletionIntegers D.F)ˣ),
    ((x : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F) =
      (WeilDeligneTheory.weilReciprocityMap ⟨D.F, inferInstance, v.1, P, hP, ho⟩ ⟨g, hg⟩ : v.1.adicCompletion D.F) →
    j (QuotientGroup.mk (atv v x)) = A.xi g

def SmallVal : Prop := SmallJ → AutomorphicInputs → ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)
  (τ0 : D.F →+* Ql B.p), A.Ari η → Shape A η τ0 →
  ∃ (σ : Qb →+* Ql B.p) (P0 : Ideal Zb), P0.IsMaximal ∧ LieOverSamePlace A.Gv P0 A.Pv ∧
  ∀ (P : Ideal Zb) (hP : P.IsMaximal) (w : RamanujanSelberg.Pl (compositeField A)) (hw : P.under (𝓞 (compositeField A)) = w.asIdeal),
    LieOverSamePlace A.Gv P A.Pv → ∀ (g : AbsGaloisRat) (hg : g ∈ WeilDeligneTheory.WW (compositeField A) P) (y : 𝓞 (CompositumField₂ A)),
    Valued.v (((y : compositeField A) : w.adicCompletion (compositeField A))) = 1 →
    (WeilDeligneTheory.weilReciprocityMap ⟨compositeField A, inferInstance, w, P, hP, hw⟩ ⟨g, hg⟩ : w.adicCompletion (compositeField A)) = ((y : compositeField A) : w.adicCompletion (compositeField A)) →
    ∃ ζ : Ql B.p, IsOfFinOrder ζ ∧
      (η (A.xi g) : Ql B.p) = ζ * (if w.asIdeal = P0.under (𝓞 (compositeField A)) then (σ ((y : compositeField A) : Qb))⁻¹ else 1)


def N_join : Prop := SmallJ → SmallVal → ArtinGalois.Fam.FrobeniusPowerValuation.HeckeFrob
end ArtinGalois.Fam.HeckeFrobeniusValues
