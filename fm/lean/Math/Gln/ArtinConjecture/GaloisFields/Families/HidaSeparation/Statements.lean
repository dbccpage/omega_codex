import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.PolynomialStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.PointSeparation
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation
open DworkFamily.St (Ql)

def HeckeElementSeparatesFibre : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  AllF fun B D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z → ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs →
    ∃ s : bT D c, ∀ y' : bT D c →+* Ql B.p, 𝔊.occ _ y' →
      (∀ f, b.IsTo f → ∀ u z, IsLimS D c u z → y' (levelwiseAlgebraMap D c u) = y (Z.bB (f z))) →
      y' s = y (Z.bT (𝓕.π s)) → y' = y.comp (Z.bT.comp 𝓕.π)

def ApproximantValuesConverge : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  AllF fun B D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn →
    ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → Cap 𝓕 Z Zn χ y Fs → ∀ (s : bT D c) (r : ℕ → Ql B.p),
    (∀ᶠ n in NatHyperfilter₂, ∃ yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn ∧ r n = yn ((Zn n).bT (prT D c n s))) →
    Tendsto r NatHyperfilter₂ (𝓝 (y (Z.bT (𝓕.π s))))

def ApproximantUniqueInFibre : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  AllF fun B D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn →
    ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → Cap 𝓕 Z Zn χ y Fs → ∀ s : bT D c, (∀ y' : bT D c →+* Ql B.p, 𝔊.occ _ y' →
      (∀ f, b.IsTo f → ∀ u z, IsLimS D c u z → y' (levelwiseAlgebraMap D c u) = y (Z.bB (f z))) →
      y' s = y (Z.bT (𝓕.π s)) → y' = y.comp (Z.bT.comp 𝓕.π)) →
    ∀ v : ℕ → Ql B.p, Tendsto v NatHyperfilter₂ (𝓝 (y (Z.bT (𝓕.π s)))) →
    ∀ᶠ n in NatHyperfilter₂, ∀ z : (Zn n).Z →+* Ql B.p, z.comp (algebraMap (WeightIwasawaAlgebra D b.c') (Zn n).Z) = y.comp Z.bB →
      z ((Zn n).ρ (prT D c n s)) = v n → ∀ yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn →
      z = yn.comp (algebraMap (Zn n).Z (Zn n).bar)

def EtaleAtApproximantPoint : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  AllF fun B D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn →
    ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → Cap 𝓕 Z Zn χ y Fs → ∀ᶠ n in NatHyperfilter₂, ∀ yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn →
    ∀ (Q : Ideal (Zn n).Z) [Q.IsPrime], Q = RingHom.ker (yn.comp (algebraMap (Zn n).Z (Zn n).bar)) →
      Algebra.IsEtaleAt (WeightIwasawaAlgebra D b.c') Q

def PointSeparationOfFibreProperties : Prop := HeckeElementSeparatesFibre → ApproximantUniqueInFibre → EtaleAtApproximantPoint → ArtinGalois.Fam.HidaExistenceSeparation.SeparatingElementExists₄
end ArtinGalois.Fam.PointSeparation
