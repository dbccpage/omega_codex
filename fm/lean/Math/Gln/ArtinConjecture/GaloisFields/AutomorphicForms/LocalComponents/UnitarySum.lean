import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SmallParameterRegular
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalParameters.SumParameterComparison
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.Isomorphism
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ConjugateTransport.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.Rationality.FactorInverse
import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.WeilNormUnderExtension
import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.InductionOfTwists
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalParameterDataExistence
open ArtinGalois.Aut

theorem core (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hC : WeilDeligneDictionary.Checks) (hR : ArtinGalois.AutomorphicHeckeAnalysis.SmallParameterRegular.RegSmall) {k : Type} [Field k] [NumberField k]
    (u : RamanujanSelberg.Pl k) (r' : ℕ) (St : RamanujanSelberg.RealIsobaricSum k) (Sg : Finset (RamanujanSelberg.Pl k)) (x : ArtinGalois.Pair.Dat k)
    (hX : ArtinGalois.AdelicMeasuresSpectralDensities.IsDatumOfIsobaricSum Sg (r' + 1) St x) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) :
    ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf u) (r' + 1), IsobaricHasFiniteParameter rr u St (rr _ (r' + 1) σ) ∧ σ.Generic ∧ ArtinGalois.EllipticWhittakerLocal.HasExponentsBelowHalf σ := by
  obtain ⟨hS, hrk, -, -⟩ := hX
  have hsph : ∀ i, Sph (St.f i).φ := hS.2
  obtain ⟨⟨φ, hφ⟩, hall⟩ := hT.comp a ε rr hL k St hsph
  have hn : φ.n = r' + 1 := (hall φ hφ).1.trans hrk
  have hsm : ArtinGalois.Par.SmallF (φ.fin u) := (hT.small a ε rr hL k St φ hS hφ).1 u
  have hsp : IsobaricHasFiniteParameter rr u St (φ.fin u) := (ArtinGalois.BrauerParameterFamilies.sumParameterComponentOfInputs_holds hT a ε rr hL k St φ hsph hφ u).1
  have key : ∀ (m : ℕ) (V : LocalCorrespondence.WD (LocalCorrespondence.lf u) m), m = r' + 1 → IsobaricHasFiniteParameter rr u St V → ArtinGalois.Par.SmallF V →
      ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf u) (r' + 1), IsobaricHasFiniteParameter rr u St (rr _ (r' + 1) σ) ∧ σ.Generic ∧ ArtinGalois.EllipticWhittakerLocal.HasExponentsBelowHalf σ := by
    intro m V hm hV hVs
    subst hm
    obtain ⟨σ, hσ⟩ := hL.2.2.surj (LocalCorrespondence.lf u) (r' + 1) V
    have hsi := ArtinGaloisProofs.a12.iso_symm hσ
    have hsm' : ArtinGalois.Par.SmallF (rr _ (r' + 1) σ) := ArtinGaloisProofs.a12.smallF_iso hVs hsi
    refine ⟨σ, ?_, ?_, ?_⟩
    · obtain ⟨U, hU, hs⟩ := hV
      exact ⟨U, hU, ArtinGaloisProofs.a12.isSum_iso hs hsi⟩
    · exact ((hC a ε rr hL).2 (LocalCorrespondence.lf u) (r' + 1) σ).2 (hR _ _ _ hsm')
    · intro a' ε' rr' hL'
      obtain ⟨kk, d, W, t, ht, hs1, -⟩ := hsm'
      refine ⟨kk, d, W, fun i => (t i : ℂ), fun i => (ht i).1, fun i => ?_, ?_⟩
      · simpa using (ht i).2
      · exact ArtinGaloisProofs.a12.isSum_iso hs1 (hT.llc.2.2.2.2.2.1 a ε rr a' ε' rr' hL hL' _ _ σ)
  exact key φ.n (φ.fin u) hn hsp hsm

end ArtinGaloisProofs.LocalParameterDataExistence
