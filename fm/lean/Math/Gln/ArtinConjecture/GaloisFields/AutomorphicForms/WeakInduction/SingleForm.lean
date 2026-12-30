import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.SplitAbelianField
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AbelianCharacters.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld)

theorem main_of (hP2 : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → MinkowskiUnramifiedCharacter r) (hM : Main) (hB : Base) (hO : Ops) (hUnramifiedParameterMatch : UnramifiedParameterMatch)
    (hA01 : ArtinGalois.FieldTowers.A01') (L₀ K₀ : Fld) [NumberField K₀] (hHyp : ArtinGalois.FieldTowers.InducibilityHypothesisPrimeRank L₀ K₀) (σ : RamanujanSelberg.Form K₀)
    (hσ : Sph σ.φ) (hT : HasTowerBaseChanges σ) : ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd σ S := by
  obtain ⟨a, ε, r, hL⟩ := hM.llc.2.2.1
  have H : ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.CorrespondenceInputs a ε r := ⟨hM, hB, hO, hL⟩
  have hR := ArtinGalois.FamilyRanksAndTraces.nRanks_holds hM.llc
  have hW := ArtinGalois.EL.weilRepFirstReduction_holds hM.llc
  have hSC := ArtinGalois.AbelianExtensionCharacters.nStepChars_holds hM hB hO
    (ArtinGalois.ArtinFamilyInduction.artinInductionReduction_holds hM.llc (ArtinGalois.InducedFamilyCharacter.nIndTr_holds hM.llc) hR hW) hR hW
  have hR1 := ArtinGalois.EL.rankOneReduction_holds hM hB.nearPar hB.hk hB.tw
  have hDeg := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hM.llc
  obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.fam H σ hσ
  obtain ⟨φ₀, hφ₀⟩ := (hO.1 a ε r hL ℚ K₀).2.1 φ
  have hZf : {l : RamanujanSelberg.Pl ℚ | ¬ (φ₀.fin l).Unr}.Finite := Filter.eventually_cofinite.1 φ₀.unr
  have hdφ : HasDat φ (cuspFormDatum σ) := by
    have e := (hO.1 a ε r hL K₀ K₀).2.2.2.2.2 σ φ
    have := ((hM.comp a ε r hL K₀ (single σ) fun _ => hσ).2 φ (e.2 hφ)).2.1
    rwa [show isobaricSumDatum (single σ) = cuspFormDatum σ from funext₂ (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.isobaricDatum_single_apply σ)] at this
  have hdφ₀ := ((hO.2.1 a ε r hL ℚ K₀).1 φ φ₀ hφ₀).2.2.2 _ hdφ
  obtain ⟨U, hU, hUd⟩ := exists_isobaric_sum_ae_eq_data H hR hZf hdφ₀ fun T hTf =>
    exists_abelian_field_data_split_at H hR hW hSC hR1 hDeg (hP2 a ε r hL) hUnramifiedParameterMatch hA01 L₀ K₀ hHyp σ hσ hT φ hφ φ₀ hφ₀ hZf T hTf
  exact ⟨U, ((hB.dict ℚ K₀).1 σ U hσ hU).2 hUd⟩

end ArtinGaloisProofs.WeakInductionTransitivity
