import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGalois.Fam.LocalArtinImage
open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld)

def GalTrans : Prop := ∀ (k : Fld), FiniteDimensional ℚ k → ∀ P P' : Ideal Zb, P.IsMaximal → P'.IsMaximal →
  P.under (𝓞 k) = P'.under (𝓞 k) → ∃ τ ∈ Gal k, τ • P = P'

def EmbSame : Prop := ∀ (F : Fld) [NumberField F] (v : RamanujanSelberg.Pl F) (i i' : Qb →+* (LocalCorrespondence.lf v).Kb),
  RegularReciprocity.St.Over v i → RegularReciprocity.St.Over v i' → ∃ τ ∈ Gal F, ∀ z, i' z = i (τ z)

def PowNbhd : Prop := ∀ (F : Fld) [NumberField F] (v : RamanujanSelberg.Pl F) (n : ℕ), 0 < n →
  ∃ U ∈ nhds (1 : (v.adicCompletionIntegers F)ˣ), ∀ y ∈ U, ∃ z : (v.adicCompletionIntegers F)ˣ, z ^ n = y

def LocalGaloisImage {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} (i : Qb →+* (LocalCorrespondence.lf v).Kb) : Set AbsGaloisRat :=
  {g | ∃ α : (LocalCorrespondence.lf v).Kb ≃ₐ[(LocalCorrespondence.lf v).K] (LocalCorrespondence.lf v).Kb, ∀ z, i (g z) = α (i z)}

def LocalArtinKernel : Prop := ∀ (F : Fld) [NumberField F] (v : RamanujanSelberg.Pl F) (ar : LocalCorrespondence.ArtinMapFamily), LocalCorrespondence.IsArt ar →
  ∀ (i : Qb →+* (LocalCorrespondence.lf v).Kb), RegularReciprocity.St.Over v i → ∀ N : Subgroup AbsGaloisRat, IsOpen (N : Set AbsGaloisRat) →
    (∀ g ∈ LocalGaloisImage i, ∀ m ∈ N, g * m * g⁻¹ ∈ N) → (∀ g ∈ LocalGaloisImage i, ∀ g' ∈ LocalGaloisImage i, g * g' * g⁻¹ * g'⁻¹ ∈ N) →
    ∃ n : ℕ, 0 < n ∧ ∀ (w : (LocalCorrespondence.lf v).W) (g : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i w g →
      (∃ y : (LocalCorrespondence.lf v).Kˣ, ar (LocalCorrespondence.lf v) w = y ^ n) → g ∈ N

def SplitE : Prop := ∀ (B : ArtinGalois.Fam.Base) (P : Ideal Zb), P.IsMaximal → (B.p : Zb) ∈ P → ∀ τ : AbsGaloisRat,
  (τ • P).under (𝓞 B.E) = P.under (𝓞 B.E) → τ ∈ Gal B.E

def N_LocWd : Prop := GalTrans → EmbSame → PowNbhd → LocalArtinKernel → ArtinGalois.Fam.AxisClassFieldTheory.LocWd
def N_LocTot : Prop := GalTrans → EmbSame → PowNbhd → LocalArtinKernel → ArtinGalois.Fam.AxisClassFieldTheory.LocTot
end ArtinGalois.Fam.LocalArtinImage
