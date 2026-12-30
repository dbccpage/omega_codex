import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.Statement
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGalois.Fam.TwistedLimitPoints
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime ArtinGalois.Fam.HeckeAlgebraTwist
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb)

def Off {B : Base} (D1 : Datum B) (n : ℕ) (φ : RamanujanSelberg.G D1.K D1.N → ℂ) : Prop :=
  ∀ w : RamanujanSelberg.Pl D1.K, ¬ D1.LiesAbovePlaceSet₂ (D1.P ∪ D1.AuxiliaryPlaceSet₂ n) w → UnrAt w φ

def IsTwist {B : Base} (D1 : Datum B) (n : ℕ) (η : Gal D1.K →* ℂˣ) (φ φ' : RamanujanSelberg.G D1.K D1.N → ℂ) : Prop :=
  IsAlmostSphericalCuspForm φ' ∧ (∀ e P, HasEmbeddingParameter e φ P → HasEmbeddingParameter e φ' P) ∧
    (∀ w : RamanujanSelberg.Pl D1.K, D1.LiesAbovePlaceSet₂ (D1.P ∪ D1.AuxiliaryPlaceSet₂ n) w → ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V,
      ArtinGalois.Aut.HasFiniteLocalParameter r w φ' V ↔ ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) ∧
    ∀ w : RamanujanSelberg.Pl D1.K, ¬ D1.LiesAbovePlaceSet₂ (D1.P ∪ D1.AuxiliaryPlaceSet₂ n) w → ∀ (P : Ideal Zb) (f : Gal D1.K), Lies P w → IsFrob D1.K P f.1 →
      ∀ a', SatAt w φ' a' ↔ ∃ a, SatAt w φ a ∧ a' = a.map (· * (((η f)⁻¹ : ℂˣ) : ℂ))

def TwSat : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (A : F0 D) φ0, Seed A c φ0 →
  ∀ (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (l : ℕ), l.Prime →
  ArtinGalois.Data.CycExt l K1 K2 →
  ∀ η : Gal K1 →* ℂˣ, IsOpen (η.ker : Set (Gal K1)) → (∀ g : Gal K1, g.1 ∈ Gal K2 → η g = 1) →
    (∀ g, η g ^ (Gal D.K).relIndex (Gal K1) = 1) →
  ∀ (n : ℕ) (χ : Arith (D.sub K1 h1 (h12.trans h2))) (φ : RamanujanSelberg.G K1 B.p → ℂ), n ≠ 0 → IsOfFinOrder χ.μ →
    IsForm n χ φ → Off (D.sub K1 h1 (h12.trans h2)) n φ →
  ∃ φ', IsTwist (D.sub K1 h1 (h12.trans h2)) n η φ φ'

def TwForm : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (A : F0 D) φ0, Seed A c φ0 →
  ∀ (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (l : ℕ), l.Prime →
  ArtinGalois.Data.CycExt l K1 K2 →
  ∀ η : Gal K1 →* ℂˣ, IsOpen (η.ker : Set (Gal K1)) → (∀ g : Gal K1, g.1 ∈ Gal K2 → η g = 1) →
    (∀ g, η g ^ (Gal D.K).relIndex (Gal K1) = 1) →
  ∀ (n : ℕ) (χ : Arith (D.sub K1 h1 (h12.trans h2))) (φ : RamanujanSelberg.G K1 B.p → ℂ), n ≠ 0 → IsOfFinOrder χ.μ →
    IsForm n χ φ → Off (D.sub K1 h1 (h12.trans h2)) n φ →
  ∀ φ', IsTwist (D.sub K1 h1 (h12.trans h2)) n η φ φ' → IsForm n χ φ'
def N_join : Prop := TwSat → TwForm → ArtinGalois.Fam.HeckeAlgebraTwist.TwistMapsLimitPoints
end ArtinGalois.Fam.TwistedLimitPoints
