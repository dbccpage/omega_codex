import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.Statements
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.NormAndCentralCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.F8k_fwd
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal)
open LocalCorrespondence (lf)

def HeckeCharOfGaloisChar : Prop := ∀ (K : Fld) [NumberField K] [IsTotallyComplex K] (η : Gal K →* ℂˣ),
  IsOpen (η.ker : Set (Gal K)) →
  ∃ c : (RamanujanSelberg.Ad K)ˣ →* Circle, ArtinGalois.Fam.F8B_hk2.IsUnitaryHeckeCharacter₆ c ∧
    (∀ (w : InfinitePlace K) (hw : w.IsComplex) (z : ℂˣ), c (ArtinGalois.Fam.F8B_hk2.uC w hw z) = 1) ∧
    ∀ (v : RamanujanSelberg.Pl K) (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 K) = v.asIdeal) (w : WeilDeligneTheory.WW K P) (g : Gal K),
      (g : AbsGaloisRat) = w → (c (ArtinGalois.Fam.F8B_hk2.uF v (WeilDeligneTheory.weilReciprocityMap ⟨K, inferInstance, v, P, hP, ho⟩ w)) : ℂ) = η g

def LocalGlobalArtinCompatibility₂ : Prop := ∀ (K : Fld) [NumberField K] (v : RamanujanSelberg.Pl K) (ar : LocalCorrespondence.ArtinMapFamily), LocalCorrespondence.LLC → LocalCorrespondence.IsArt ar →
  ∀ i : Qb →+* (lf v).Kb, RegularReciprocity.St.Over v i →
  ∃ (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 K) = v.asIdeal),
    ∀ (w : (lf v).W) (g : AbsGaloisRat), g ∈ Gal K → RegularReciprocity.St.IsWeilGroupImage i w g →
      ∃ hg : g ∈ WeilDeligneTheory.WW K P, ((ar (lf v) w : (lf v).Kˣ) : v.adicCompletion K) =
        ((WeilDeligneTheory.weilReciprocityMap ⟨K, inferInstance, v, P, hP, ho⟩ ⟨g, hg⟩ : (v.adicCompletion K)ˣ) : v.adicCompletion K)
end ArtinGaloisProofs.F8k_fwd
