import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.HidaExistenceSeparation
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section defs
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  (𝓕 : FamilyThroughAnchor 𝔊 φ0) {b : FiniteOrderDiamondBase D c} (Z : Over b 𝓕.A) (Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n))

def Cap (χ : Arith D) (y : Z.bar →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ᶠ n in NatHyperfilter₂, ∃! yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn

def SeparatesAtPoint (y : Z.bar →+* Ql B.p) (s : bT D c) (P : Polynomial (WeightIwasawaAlgebra D b.c')) : Prop :=
  P.Monic ∧ y ((derivative P).eval₂ Z.bB (Z.bT (𝓕.π s))) ≠ 0 ∧
    (∀ i, IsIwasawaUltralimit B.p (fun n => (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).coeff i) (P.coeff i)) ∧
    (∀ᶠ n in NatHyperfilter₂, (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z ∧
      P.natDegree = Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z) ∧
    ∀ y' : bT D c →+* Ql B.p, 𝔊.occ _ y' → (∀ f, b.IsTo f → ∀ u z, IsLimS D c u z → y' (levelwiseAlgebraMap D c u) = y (Z.bB (f z))) →
      y' s = y (Z.bT (𝓕.π s)) → y' = y.comp (Z.bT.comp 𝓕.π)
end defs

def HidaFamilyExistence : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  AllF fun _ D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → ∃ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n),
      ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn ∧ Cap 𝓕 Z Zn χ y Fs

def SeparatingElementExists₄ : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  AllF fun _ D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn →
    ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → Cap 𝓕 Z Zn χ y Fs → ∃ s P, SeparatesAtPoint 𝓕 Z Zn y s P

def SeparatingPolynomialVanishes : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  AllF fun _ D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn →
    ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → Cap 𝓕 Z Zn χ y Fs → ∀ s P, SeparatesAtPoint 𝓕 Z Zn y s P →
      P.eval₂ Z.bB (Z.bT (𝓕.π s)) = 0

def HidaFamilyIndependentOfPoint : Prop := HidaFamilyExistence → SeparatingElementExists₄ → SeparatingPolynomialVanishes → ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent →
  ArtinGalois.Fam.F11_one.PDense → AllF fun _ D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn →
    ∀ χ y Fs χ' y' Fs', 𝓕.ZAppr Z χ y Fs → 𝓕.ZAppr Z χ' y' Fs' → Cap 𝓕 Z Zn χ y Fs → Cap 𝓕 Z Zn χ' y' Fs'

def N_join : Prop := SimplePointLimitEigensystem → SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense → SeparatingElementExists₄ → SeparatingPolynomialVanishes → HidaFamilyIndependentOfPoint → ArtinGalois.Fam.F11_one.SeparatedHidaFamiliesExist
end ArtinGalois.Fam.HidaExistenceSeparation
