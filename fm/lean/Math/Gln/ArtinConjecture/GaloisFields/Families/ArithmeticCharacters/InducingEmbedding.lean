import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticCharacters.SmallPrimeStatement
import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.HodgeTateWeight
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.CMField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SmallPlaceValue
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine)
open ArtinGalois.Data (LieOverSamePlace)

theorem p_mem_of {B : Base} {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {P : Ideal Zb}
    (hv : P.under (𝓞 F) = v.asIdeal) (hp : ArtinGalois.Data.Over B.p P) : (B.p : 𝓞 F) ∈ v.asIdeal := by
  rw [← hv, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hp.2

theorem exists_ind {B : Base} {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) (P : Ideal Zb) (hP : P.IsMaximal)
    (hv : P.under (𝓞 F) = v.asIdeal) (hp : (B.p : 𝓞 F) ∈ v.asIdeal) : ∃ j : Qb →+* Ql B.p, DworkFamily.St.Ind j P := by
  let pt : WeilDeligneTheory.Pt := WeilDeligneTheory.Pt.mk F inferInstance v P hP hv
  let x : LocalCorrespondence.LF := LocalCorrespondence.lf v
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (RingEquiv.refl x.K : pt.K ≃+* x.K) := LocalCorrespondence.model_aux_statement_holds x x (RingEquiv.refl _) continuous_id
  obtain ⟨ι, hι⟩ := LocalCorrespondence.dw4.1 x pt (RingEquiv.refl x.K) tp
  obtain ⟨-, hloc⟩ := RegularReciprocity.LocalGlobal₂.locSan
  obtain ⟨-, -, -, -, hpl⟩ := hloc F v
  obtain ⟨j, P', hS, -, -⟩ := hpl B.p ι (fun b => hι.alg b) hp
  have e : P' = P := Ideal.ext fun z => (hS.2 z).trans (hι.ind z).symm
  exact ⟨j, e ▸ hS.1⟩

end ArtinGaloisProofs.SmallPlaceValue

open ArtinGalois.Fam in
theorem ArtinGaloisProofs.SmallPlaceValue.smallJ : ArtinGalois.Fam.HeckeFrobeniusValues.SmallJ := by
  unfold ArtinGalois.Fam.HeckeFrobeniusValues.SmallJ
  intro ins B D A j hj P hP hs
  obtain ⟨_, _, -, -, -, -, hO, -, -⟩ := ArtinGalois.Fam.GaloisReciprocityTransfer.compositumCMStructure_holds B D A
  have hOP := hO P hP hs
  obtain ⟨v, hv⟩ := ArtinGaloisProofs.ConjugateHodgeTateWeights.mem_P A hOP hs
  refine ⟨v, hv, fun hP' ho g hg x hx => ?_⟩
  obtain ⟨j', hj'⟩ := ArtinGaloisProofs.SmallPlaceValue.exists_ind v.1 P hP' ho (ArtinGaloisProofs.SmallPlaceValue.p_mem_of hv hOP)
  exact ArtinGaloisProofs.ConjugateHodgeTateWeights.bridge ins.llc A j hj v P hP' ho hs j' hj' ⟨g, hg⟩ x hx
