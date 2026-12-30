import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.Statements
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.EmbeddingRange
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.StatementComparison
set_option autoImplicit false
noncomputable section
open NumberField
namespace ArtinGaloisProofs.ArtinMapComparison
open DworkFamily.St (Fld Qb AbsGaloisRat Gal)

theorem localLanglands_artin_eq_reciprocity {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {K : Fld} [NumberField K] (v : RamanujanSelberg.Pl K) (i : Qb →+* (LocalCorrespondence.lf v).Kb) (hi : RegularReciprocity.St.Over v i)
    (w : (LocalCorrespondence.lf v).W) (g : AbsGaloisRat) (himg : RegularReciprocity.St.IsWeilGroupImage i w g) :
    ∃ (P : Ideal DworkFamily.St.Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 K) = v.asIdeal)
      (w' : (WeilDeligneTheory.Pt.mk K inferInstance v P hP ho).W) (τ : AbsGaloisRat), τ ∈ Gal K ∧ (w' : AbsGaloisRat) = τ⁻¹ * g * τ ∧
      ((a (LocalCorrespondence.lf v) w : (LocalCorrespondence.lf v).Kˣ) : (LocalCorrespondence.lf v).K) = (WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk K inferInstance v P hP ho) w' : _) := by
  obtain ⟨P, hP, ho⟩ := AutomorphyLifting.SplitPrimesAndLiftingRestatement.ex_over (F := K) v
  let pt : WeilDeligneTheory.Pt := WeilDeligneTheory.Pt.mk K inferInstance v P hP ho
  let x : LocalCorrespondence.LF := LocalCorrespondence.lf v
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso (RingEquiv.refl x.K : pt.K ≃+* x.K) := LocalCorrespondence.model_aux_statement_holds x x (RingEquiv.refl _) continuous_id
  obtain ⟨ι, hι⟩ := LocalCorrespondence.dw4.1 x pt (RingEquiv.refl x.K) tp
  let M : LocalCorrespondence.LocalFieldModel x := hι.toModel₂ LocalCorrespondence.Fin0.dw3
  have ag := LocalCorrespondence.Fin0.artin_reciprocity_aux_holds WeilDeligneDictionary.Fin1.ovFact a hL.1 x M
  have ov : RegularReciprocity.St.Over v ι := fun b => hι.alg b
  obtain ⟨τ, hτ, hτe⟩ := ArtinGalois.Fam.LocalArtinImage.embSame_holds K v i ι hi ov
  have key : (M.θ w : AbsGaloisRat) = τ⁻¹ * g * τ := by
    apply AlgEquiv.ext
    intro z
    have e1 : ι ((M.θ w : AbsGaloisRat) z) = w.1.1 (ι z) := M.eq w z
    rw [hτe, hτe, ← himg (τ z)] at e1
    have e2 := i.injective e1
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← e2]
    exact (AlgEquiv.symm_apply_apply τ _).symm
  exact ⟨P, hP, ho, M.θ w, τ, hτ, key, ag w⟩

end ArtinGaloisProofs.ArtinMapComparison
