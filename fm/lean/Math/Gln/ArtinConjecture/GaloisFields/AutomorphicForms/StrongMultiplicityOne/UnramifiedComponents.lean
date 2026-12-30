import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.StrongMultiplicityOneSatake₂
open DworkFamily.St (Fld)
open LocalCorrespondence (lf)
open RegularReciprocity.WeilDeligneComparison₂ (underlyingRep₂ adicCompletionEquivOfEq transport_of_place_eq riso_pull_adicCompletionEquivOfEq)

variable {F : Fld} [NumberField F] {n : ℕ}

theorem rec_unr {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {v : RamanujanSelberg.Pl F}
    (σ : LocalCorrespondence.Irr (lf v) n) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) (hI : AutomorphicRepresentationsGL.IsIsomorphicRep (underlyingRep₂ σ) (π.loc v)) :
    ((r _ n σ).Unr ↔ (π.loc v).Sph) ∧
      ((π.loc v).Sph → ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → ((r _ n σ).ρ Φ).charpoly.roots = RamanujanSelberg.satR π v) := by
  have hv' : (WeilDeligneTheory.ptV F v).v = v := rfl
  obtain ⟨⟨pt', c', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩, h, hc⟩ :=
    LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf v) (WeilDeligneTheory.ptV F v) (adicCompletionEquivOfEq hv') (transport_of_place_eq hv')
  dsimp only at h
  subst h
  dsimp only at hc
  subst hc
  set M : LocalCorrespondence.LocalFieldModel (LocalCorrespondence.lf v) := ⟨_, adicCompletionEquivOfEq hv', tp', ι', alg', ind', θ', eq', deg', q', sm'⟩ with hM
  have h1 : M.par (r _ n σ) = AutomorphicRepresentationsGL.rec' (WeilDeligneTheory.ptV F v) (Fin n) (π.loc v) := by
    rw [(LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r hL _ M).2.2 n σ]
    exact (RegularReciprocity.WeilDeligneComparison₂.recI (WeilDeligneTheory.ptV F v) n π _ (riso_pull_adicCompletionEquivOfEq hv' (fun u => π.loc u) (underlyingRep₂ σ) hI)).symm
  have pU := WeilDeligneDictionary.Fin1.pUnr (LocalCorrespondence.lf v) M n (r _ n σ)
  have good := (RamanujanSelberg.satakeLocalComponentProperties_holds F n π v).1
  have cas := AutomorphicRepresentationsGL.LocalGLRepresentationTheorems.cas (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (WeilDeligneTheory.ptV F v) (Fin n) (π.loc v) good
  rw [h1] at pU
  refine ⟨pU.1.trans cas.symm, fun hs Φ hΦ => ?_⟩
  rw [pU.2 (pU.1.2 (cas.1 hs)) Φ hΦ]
  obtain ⟨α, hα⟩ := ((RamanujanSelberg.satakeLocalComponentProperties_holds F n π v).2.2.1).1 hs
  exact (AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (x := WeilDeligneTheory.ptV F v) good hα).2.trans
    ((RamanujanSelberg.satakeLocalComponentProperties_holds F n π v).2.2.2 α hα).symm

end ArtinGaloisProofs.StrongMultiplicityOneSatake₂
