import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.Statements
set_option autoImplicit false
open Filter Polynomial
noncomputable section
namespace ArtinGalois.Fam.HidaVanishing
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation
open DworkFamily.St (Ql)

def IsArithmeticPoint {B : Base} {D : Datum B} {c' : Coef B} (x' : WeightIwasawaAlgebra D c' →+* Ql B.p) : Prop :=
  (∀ o : c'.O, x' (algebraMap c'.O _ o) = o) ∧ ∀ g : WeightGroup D, IsOfFinOrder (x' (ArtinSoluble.Iwasawa.of c'.O g))

def AboveB {B : Base} {D : Datum B} {c : Coef B} (b : FiniteOrderDiamondBase D c) (x' : WeightIwasawaAlgebra D b.c' →+* Ql B.p)
    (y'' : bT D c →+* Ql B.p) : Prop :=
  ∀ f, b.IsTo f → ∀ u z, IsLimS D c u z → y'' (levelwiseAlgebraMap D c u) = x' (f z)

def PDn : Prop := WeightRingProperties → FinOrderCharsZariskiDense → ∀ (B : Base) (D : Datum B) (c' : Coef B) (g : WeightIwasawaAlgebra D c'), g ≠ 0 →
  ∃ x' : WeightIwasawaAlgebra D c' →+* Ql B.p, IsArithmeticPoint x' ∧ x' g ≠ 0

def PRx : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  AllF fun B D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn →
    ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → Cap 𝓕 Z Zn χ y Fs → ∀ s P, SeparatesAtPoint 𝓕 Z Zn y s P →
      (P.map (y.comp Z.bB)).eval (y (Z.bT (𝓕.π s))) = 0

def RootsAreHeckeValues : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  AllF fun B D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn →
    ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → Cap 𝓕 Z Zn χ y Fs → ∀ s P, SeparatesAtPoint 𝓕 Z Zn y s P →
    ∃ h : WeightIwasawaAlgebra D b.c', h ≠ 0 ∧ ∀ x' : WeightIwasawaAlgebra D b.c' →+* Ql B.p, IsArithmeticPoint x' → x' h ≠ 0 → ∀ r, (P.map x').IsRoot r →
      ∃ y'' : bT D c →+* Ql B.p, 𝔊.occ _ y'' ∧ AboveB b x' y'' ∧ y'' s = r

def PCo : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  AllF fun B D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → ∀ s : bT D c,
    (∀ y' : bT D c →+* Ql B.p, 𝔊.occ _ y' → (∀ f, b.IsTo f → ∀ u z, IsLimS D c u z → y' (levelwiseAlgebraMap D c u) = y (Z.bB (f z))) →
      y' s = y (Z.bT (𝓕.π s)) → y' = y.comp (Z.bT.comp 𝓕.π)) →
    ∃ (Q : Polynomial (WeightIwasawaAlgebra D b.c')) (h : WeightIwasawaAlgebra D b.c'), h ≠ 0 ∧ (Q.map (y.comp Z.bB)).eval (y (Z.bT (𝓕.π s))) ≠ 0 ∧
      ∀ x' : WeightIwasawaAlgebra D b.c' →+* Ql B.p, IsArithmeticPoint x' → x' h ≠ 0 → ∀ y'' : bT D c →+* Ql B.p, 𝔊.occ _ y'' → AboveB b x' y'' →
        (Q.map x').eval (y'' s) = 0 ∨
          ∃ z : Z.Z →+* Ql B.p, z.comp (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z) = x' ∧ z.comp (Z.ρ.comp 𝓕.π) = y''

def N_join : Prop := RootsAreHeckeValues → PCo → ArtinGalois.Fam.HidaExistenceSeparation.SeparatingPolynomialVanishes
end ArtinGalois.Fam.HidaVanishing
