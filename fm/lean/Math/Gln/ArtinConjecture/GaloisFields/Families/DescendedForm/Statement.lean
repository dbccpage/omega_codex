import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.LimitStatement
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGalois.Fam.DescendedFormExistence
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

def arithCharTransfer {B : Base} (D : Datum B) (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2)
    (h2 : K2 ≤ D.K) (χ : Arith (D.sub K2 (h1.trans h12) h2)) : Arith (D.sub K1 h1 (h12.trans h2)) :=
  ⟨χ.μ, χ.δ, χ.cμ, χ.cδ, χ.fδ, χ.χ, χ.fχ, χ.m, χ.m0, χ.eq⟩

def DescForm : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → BaseChangeTowerProperties → DescendedOldformExists → SatPow →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (A : F0 D) φ0, Seed A c φ0 →
  ∀ (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (l : ℕ), l.Prime →
  ArtinGalois.Data.CycExt l K1 K2 → Sol K2 D.K →
  ∀ (φ1 : RamanujanSelberg.G K1 D.N → ℂ) (φ2 : RamanujanSelberg.G K2 D.N → ℂ), A.IsDesc K1 φ1 → A.IsDesc K2 φ2 → IsCuspidalBaseChange₃ φ1 φ2 →
  ∀ χ : Arith (D.sub K2 (h1.trans h12) h2), IsOfFinOrder χ.μ →
  ∀ᶠ n in NatHyperfilter₂, ∀ (Φ : RamanujanSelberg.G K2 D.N → ℂ) (φ : RamanujanSelberg.G K1 D.N → ℂ), IsForm n χ Φ → ArtinGalois.Aut.Sph Φ →
    (∀ w : RamanujanSelberg.Pl K2, ¬ (D.sub K2 (h1.trans h12) h2).LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → UnrAt w Φ) → IsCuspidalBaseChange₃ φ Φ →
    ∃ φ' : RamanujanSelberg.G K1 D.N → ℂ, IsCuspidalBaseChange₃ φ' Φ ∧ IsForm n (arithCharTransfer D K1 K2 h1 h12 h2 χ) φ' ∧ ArtinGalois.Aut.Sph φ' ∧
      (∀ w : RamanujanSelberg.Pl K1, ¬ (D.sub K1 h1 (h12.trans h2)).LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → UnrAt w φ') ∧
      ∀ (w' : PlaceOutsideLevel (D.sub K2 (h1.trans h12) h2) n) (w : PlaceOutsideLevel (D.sub K1 h1 (h12.trans h2)) n) e a',
        LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 Φ a' → ∃ a, SatAt w.1 φ' a ∧ a' = a.map (· ^ e)

def FormHasUniqueHeckePoint : Prop := AutomorphicInputs → WeightRingProperties → ∀ (B : Base) (D : Datum B) (c : Coef B) (n : ℕ) (χ : Arith D)
  (φ : RamanujanSelberg.G D.K D.N → ℂ), IsForm n χ φ → ArtinGalois.Aut.Sph φ ∧ ∃! f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, EvF n χ φ f

def SolDown : Prop := ∀ (K1 K2 K : Fld) [NumberField K1] [NumberField K2] (l : ℕ), l.Prime →
  ArtinGalois.Data.CycExt l K1 K2 → Sol K2 K → Sol K1 K

def N_join : Prop := DescForm → ArtinGalois.Fam.DescentMinimalPrime.LimitOfDescentsAboveSimpleLimit
end ArtinGalois.Fam.DescendedFormExistence
