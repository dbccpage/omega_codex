import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.InductionFinitePlaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.InductionInfinitePlaces
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinLocalFactors
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.DeterminantInduction
set_option autoImplicit false
open NumberField
namespace ArtinGaloisProofs.DeterminantOfInduction
open ArtinGalois.Par

theorem trivR (m : ℕ) : detReal (Multiset.replicate m ((Sum.inl (false, 0) : SymmetricPowerDeduction.RI), (0 : ℝ))) = (1, 0) := by
  unfold detReal; simp

theorem complexDet_replicate_zero (m : ℕ) : detComplex (Multiset.replicate m ((0 : ℤ), (0 : ℂ))) = 0 := by
  unfold detComplex; simp

theorem detInd_of (hLoc : ArtinGalois.DeligneLocalConstants.Loc) (hM : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (hDeg : ArtinGalois.AbelianUnramifiedComparison.Deg) (hSum : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor)
    (hOne : ArtinGalois.InducedDeterminant.DetOne) (hRk1 : ArtinGalois.InducedDeterminant.DetRk1) (hGrp : ArtinGalois.InducedDeterminant.DetGrp) (hTruncatedSeriesSplitting : ArtinGalois.InducedDeterminant.IndSplit) :
    ArtinGalois.BaseChangeIntermediate.DetInd := by
  intro a ε r hL F K _ _ _ _ _ φ' φ hI hdet
  obtain ⟨S', ω', hS', hOf', hfin', hre', hco'⟩ := hdet
  obtain ⟨T1', T1, hT1n, hT1ρ, hyp299, hyp295, hI1, hD1⟩ := hOne a ε r hL F K ω'.n
  obtain ⟨Tm', Tm, hTmn, hTmρ, hTmre, hTmco, hIm, hDm⟩ := hOne a ε r hL F K φ'.n
  obtain ⟨θ, hIθ, hDθ⟩ := hRk1 a ε r hL F K S' ω' hS' hOf'
  have hSan : LocalCorrespondence.LocalDataNonempty := hM.llc.2.1
  refine hGrp a ε r hL F φ Tm θ T1 hDm hDθ hD1 ?_ ?_ ?_
  · intro v g
    exact fin_eq hL hLoc.1 hLoc.2.1 hSan hDeg hTruncatedSeriesSplitting hSum φ' ω' T1' Tm' φ θ T1 Tm hT1n hTmn
      (fun u g => (hT1ρ u).2 g) (fun u g => (hTmρ u).2 g) hI hIθ hI1 hIm hfin' v g
  · intro w hw
    exact re_eq φ' ω' T1' Tm' φ θ T1 Tm hT1n hTmn hI hIθ hI1 hIm hre' hco'
      (fun w hw => by rw [hyp299]; exact trivR _) (fun w hw => by rw [hTmre]; exact trivR _)
      (fun w hw => by rw [hyp295]; exact complexDet_replicate_zero _) (fun w hw => by rw [hTmco]; exact complexDet_replicate_zero _) w hw
  · intro w hw
    exact co_eq φ' ω' T1' Tm' φ θ T1 Tm hI hIθ hI1 hIm hco'
      (fun w hw => by rw [hyp295]; exact complexDet_replicate_zero _) (fun w hw => by rw [hTmco]; exact complexDet_replicate_zero _) w hw

theorem detInd_main : ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.BaseChangeIntermediate.Base → ArtinGalois.InducedDeterminant.DetOne → ArtinGalois.InducedDeterminant.DetRk1 →
    ArtinGalois.InducedDeterminant.DetGrp → ArtinGalois.InducedDeterminant.IndSplit → ArtinGalois.BaseChangeIntermediate.DetInd := fun hLoc hM _ hOne hRk1 hGrp hTruncatedSeriesSplitting =>
  detInd_of hLoc hM (ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hM.llc) (ArtinGalois.WeilDeligneLocalFacts.nLoc3_holds hM.llc (ArtinGalois.EL.weilRepFirstReduction_holds hM.llc)).2.1
    hOne hRk1 hGrp hTruncatedSeriesSplitting
end ArtinGaloisProofs.DeterminantOfInduction

theorem ArtinGalois.ConditionalReductions.nDetInd_holds : ArtinGalois.ConditionalReductions.NDetInd := by
  unfold ArtinGalois.ConditionalReductions.NDetInd ArtinGalois.LocalConstantInductionReductions.NDetInd
  intro hOne hRk1 hGrp hTruncatedSeriesSplitting hLoc hM hB
  exact ArtinGaloisProofs.DeterminantOfInduction.detInd_main hLoc hM hB hOne hRk1 hGrp hTruncatedSeriesSplitting
