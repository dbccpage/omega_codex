import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.F8T_form
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false

def ToralFormBaseChangeSetting {B : Base} {D D' : Datum B} (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ)
    (φ' : RamanujanSelberg.G D'.K D'.N → ℂ) : Prop :=
  IsOfFinOrder χ.μ ∧ IsForm n χ φ ∧ (∀ w, Toral w φ) ∧ IsCuspidalBaseChange₃ φ φ'

def Pull {B : Base} {D D' : Datum B} (L : DatumLiesOver D D') (χ : Arith D) (χ' : Arith D') : Prop :=
  (∀ g, (χ'.μ g.1 : Ql B.p) * χ'.δ g.2 = χ.μ (L.ν g).1 * χ.δ (L.ν g).2) ∧ ∀ τ, χ'.m τ = 0

def BaseChangeOrdinary : Prop := ∀ (B : Base) (D D' : Datum B) (L : DatumLiesOver D D'), ContainsBadPlacesAbove D D' → D.SatisfiesStandingConditions → D'.SatisfiesStandingConditions → AutomorphicInputs → WeightRingProperties →
  BaseChangeTowerProperties → ∀ᶠ n in NatHyperfilter₂ ⊔ pure 0, ∀ (χ : Arith D) φ φ' (χ' : Arith D'), ToralFormBaseChangeSetting n χ φ φ' → Pull L χ χ' →
    ∀ (v : D'.P) (w : RamanujanSelberg.Pl D'.K), PlaceLiesAbove w v.1 → Ord (lamOf χ') v.1 (χ'.χ v) w φ'

def BaseChangeTwoBlocks : Prop := ∀ (B : Base) (D D' : Datum B) (L : DatumLiesOver D D'), ContainsBadPlacesAbove D D' → D.SatisfiesStandingConditions → D'.SatisfiesStandingConditions → AutomorphicInputs → WeightRingProperties →
  BaseChangeTowerProperties → ∀ᶠ n in NatHyperfilter₂ ⊔ pure 0, ∀ (χ : Arith D) φ φ' (χ' : Arith D'), ToralFormBaseChangeSetting n χ φ φ' → Pull L χ χ' →
    χ.Lev n → ∀ (i : Fin D'.r) (w : RamanujanSelberg.Pl D'.K), n ≠ 0 → PlaceLiesAbove w (D'.q i n) → Blk χ' i n w φ'

def BaseChangeUniformLevel : Prop := ∀ (B : Base) (D D' : Datum B) (L : DatumLiesOver D D'), ContainsBadPlacesAbove D D' → D.SatisfiesStandingConditions → D'.SatisfiesStandingConditions → AutomorphicInputs → WeightRingProperties →
  BaseChangeTowerProperties → ∃ nn hnn, nn ≤ D'.nn ∧ (D'.lv nn hnn).SatisfiesStandingConditions ∧ ∀ᶠ n in NatHyperfilter₂ ⊔ pure 0, ∀ (χ : Arith D) φ φ',
    ToralFormBaseChangeSetting n χ φ φ' → HasLevelFixedVector (D'.lv nn hnn) φ'

def BaseChangeInvariant : Prop := ∀ (B : Base) (D D' : Datum B), DatumLiesOver D D' → ContainsBadPlacesAbove D D' → AutomorphicInputs → BaseChangeTowerProperties →
  ∀ (φ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), IsCuspidalBaseChange₃ φ φ' → D.IsGal → D'.IsGal → IsInv φ → IsInv φ'

variable {B : Base}



def N_join : Prop := BaseChangeOrdinary → BaseChangeTwoBlocks → BaseChangeUniformLevel → BaseChangeInvariant → FormImplication
end ArtinGalois.Fam.F8T_form
