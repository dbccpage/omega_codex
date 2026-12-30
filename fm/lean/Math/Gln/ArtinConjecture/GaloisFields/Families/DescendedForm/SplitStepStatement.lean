import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.Statement
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGalois.Fam.DescendedForm
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescendedFormExistence
open DworkFamily.St (Fld Ql AbsGaloisRat Gal DecompositionGroupAt Zb)

def OrdDown1 : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties →
  ∀ (B : Base) (D : Datum B) (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2)
    (h2 : K2 ≤ D.K) (l : ℕ), l.Prime → ArtinGalois.Data.CycExt l K1 K2 →
  ∀ (χ : Arith (D.sub K2 (h1.trans h12) h2)) (φ : RamanujanSelberg.G K1 D.N → ℂ) (Φ : RamanujanSelberg.G K2 D.N → ℂ), IsCuspidalBaseChange₃ φ Φ →
  ∀ (v : D.P) (w : RamanujanSelberg.Pl K1), PlaceLiesAbove w v.1 → (∀ P : Ideal Zb, Lies P w → DecompositionGroupAt P ⊓ Gal K1 ≤ Gal K2) → Toral w φ →
    (∀ w' : RamanujanSelberg.Pl K2, PlaceLiesAbove w' w → Ord (D := D.sub K2 (h1.trans h12) h2) (lamOf χ) v.1 (χ.χ v) w' Φ) →
    Ord (D := D.sub K1 h1 (h12.trans h2)) (lamOf (arithCharTransfer D K1 K2 h1 h12 h2 χ)) v.1 ((arithCharTransfer D K1 K2 h1 h12 h2 χ).χ v) w φ

def BlkDown1 : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties →
  ∀ (B : Base) (D : Datum B) (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2)
    (h2 : K2 ≤ D.K) (l : ℕ), l.Prime → ArtinGalois.Data.CycExt l K1 K2 →
  ∀ (χ : Arith (D.sub K2 (h1.trans h12) h2)) (φ : RamanujanSelberg.G K1 D.N → ℂ) (Φ : RamanujanSelberg.G K2 D.N → ℂ), IsCuspidalBaseChange₃ φ Φ →
  ∀ (i : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl K1), n ≠ 0 → PlaceLiesAbove w (D.q i n) →
    (∀ P : Ideal Zb, Lies P w → DecompositionGroupAt P ⊓ Gal K1 ≤ Gal K2) → Toral w φ →
    (∀ w' : RamanujanSelberg.Pl K2, PlaceLiesAbove w' w → Blk (D := D.sub K2 (h1.trans h12) h2) χ i n w' Φ) →
    Blk (D := D.sub K1 h1 (h12.trans h2)) (arithCharTransfer D K1 K2 h1 h12 h2 χ) i n w φ

def N_join : Prop := OrdDown1 → BlkDown1 → ArtinGalois.Fam.DescendedFormExistence.DescForm
end ArtinGalois.Fam.DescendedForm
