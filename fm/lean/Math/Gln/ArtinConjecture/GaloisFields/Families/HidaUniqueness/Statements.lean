import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam.PointUniqueness
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation
open DworkFamily.St (Ql)

def HidaFamilyCarriesNearbyApproximants : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  HidaFamilyExistence → SeparatingElementExists₄ → SeparatingPolynomialVanishes → AllF fun _ D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn →
    ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → Cap 𝓕 Z Zn χ y Fs →
      ∃ e : Z.bar, y e ≠ 0 ∧ ∀ χ' y' Fs', 𝓕.ZAppr Z χ' y' Fs' → y' e ≠ 0 → Cap 𝓕 Z Zn χ' y' Fs'

def HidaFamilySequenceUnique : Prop := ∀ [CanP], ArtinGalois.Fam.F11_one.Hyps → ArtinGalois.Fam.SimplePointLimitEigensystem → ArtinGalois.Fam.SimplePointUniqueComponent → ArtinGalois.Fam.F11_one.PDense →
  HidaFamilyExistence → SeparatingElementExists₄ → SeparatingPolynomialVanishes → AllF fun _ D c 𝔊 _ 𝓕 => ∀ (b : FiniteOrderDiamondBase D c) (Z : Over b 𝓕.A), 𝓕.IsGoodComponent Z →
    ∀ Zn Zn' : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n), ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn → ArtinGalois.Fam.F11_one.C1 (𝔊 := 𝔊) Zn' →
    ∀ χ y Fs, 𝓕.ZAppr Z χ y Fs → Cap 𝓕 Z Zn χ y Fs → Cap 𝓕 Z Zn' χ y Fs →
    ∀ χ' y' Fs', 𝓕.ZAppr Z χ' y' Fs' → Cap 𝓕 Z Zn' χ' y' Fs' → Cap 𝓕 Z Zn χ' y' Fs'



def N_join : Prop := HidaFamilyCarriesNearbyApproximants → ArtinGalois.Fam.HidaExistenceSeparation.HidaFamilyIndependentOfPoint
end ArtinGalois.Fam.PointUniqueness
