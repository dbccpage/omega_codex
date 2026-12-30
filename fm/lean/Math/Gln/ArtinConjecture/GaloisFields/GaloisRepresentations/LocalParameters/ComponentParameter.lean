import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.WeilDeligneSatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SplitPlaces.WeakBaseChange
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.ComponentParameter

section
variable {k : DworkFamily.St.Fld} [NumberField k]

theorem placeEquiv_refl (v : RamanujanSelberg.Pl k) : AutomorphicRepresentationsGL.plE (RingEquiv.refl k) v = v :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => AutomorphicRepresentationsGL.over_placeTransport (RingEquiv.refl k).symm v a)

theorem cEq_alg' {v' v : RamanujanSelberg.Pl k} (h : v' = v) (a : k) :
    RegularReciprocity.WeilDeligneComparison₂.adicCompletionEquivOfEq h (algebraMap k (v'.adicCompletion k) a) = algebraMap k (v.adicCompletion k) a := by
  subst h; rfl

theorem finiteParameter_of_component {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {v : RamanujanSelberg.Pl k} {n : ℕ}
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hI : AutomorphicRepresentationsGL.IsIsomorphicRep (RegularReciprocity.WeilDeligneComparison₂.underlyingRep₂ σ) (π.loc v)) :
    WeilDeligneDictionary.FinPar (RingEquiv.refl k) v (r _ n σ) (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneDictionary.ptOf (RingEquiv.refl k) v) π) := by
  have hv' : (WeilDeligneDictionary.ptOf (RingEquiv.refl k) v).v = v := placeEquiv_refl v
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf v) (WeilDeligneDictionary.ptOf (RingEquiv.refl k) v) (RegularReciprocity.WeilDeligneComparison₂.adicCompletionEquivOfEq hv') (RegularReciprocity.WeilDeligneComparison₂.transport_of_place_eq hv')
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  set M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v) := ⟨_, RegularReciprocity.WeilDeligneComparison₂.adicCompletionEquivOfEq hv', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩ with hM
  have h1 : M.par (r _ n σ) = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneDictionary.ptOf (RingEquiv.refl k) v) π := by
    rw [(LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r hL _ M).2.2 n σ]
    exact (RegularReciprocity.WeilDeligneComparison₂.recI (WeilDeligneDictionary.ptOf (RingEquiv.refl k) v) n π _ (RegularReciprocity.WeilDeligneComparison₂.riso_pull_adicCompletionEquivOfEq hv' (fun u => π.loc u) (RegularReciprocity.WeilDeligneComparison₂.underlyingRep₂ σ) hI)).symm
  have hx : WeilDeligneDictionary.Ext' (RingEquiv.refl k) M := fun a b hab => by
    have e : a = b := Subtype.ext hab
    subst e
    exact cEq_alg' hv' a
  have H := WeilDeligneDictionary.gOne WeilDeligneDictionary.indep WeilDeligneDictionary.Fin1.ovFact WeilDeligneDictionary.Fin1.pRes k k (RingEquiv.refl k) v n (r _ n σ) M rfl hx
  rw [← h1]
  exact H
end

theorem finiteParameter_of_iso {k : DworkFamily.St.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {σ : k ≃+* K} {v : RamanujanSelberg.Pl K}
    {n : ℕ} {V U : LocalCorrespondence.WD (LocalCorrespondence.lf v) n} {φ : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v)} (hV : WeilDeligneDictionary.FinPar σ v V φ) (hI : V.Iso U) :
    WeilDeligneDictionary.FinPar σ v U φ :=
  ((((ArtinGaloisProofs.InducedSatakeParameters.gex k K σ v n).2 V).2 φ hV).2.2 U).2 hI

theorem dim_eq_of_finiteParameter {k : DworkFamily.St.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {σ : k ≃+* K} {v : RamanujanSelberg.Pl K}
    {n : ℕ} {V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n} {φ : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v)} (hV : WeilDeligneDictionary.FinPar σ v V φ) : SymmetricPowerDeduction.Loc.parameterDim φ = n :=
  (((ArtinGaloisProofs.InducedSatakeParameters.gex k K σ v n).2 V).2 φ hV).1

end ArtinGaloisProofs.ComponentParameter
