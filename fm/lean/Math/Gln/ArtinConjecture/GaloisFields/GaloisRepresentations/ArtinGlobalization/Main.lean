import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinGlobalization.InducedCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.Globalization
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistsAndDuals.Main
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_glob
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)

theorem glob_of (hX : OpsEx) (hKr : ArtinGalois.LocalGlobalisation.KrasnerGlobalisation) (hHk : ArtinGalois.LocalGlobalisation.HkExt) (hLB : ArtinGalois.LocalGlobalisation.LocalBrauerInduction) : ArtinGalois.ComparisonReductions.GlobalizationOfLocalGlobal := by
  unfold ArtinGalois.ComparisonReductions.GlobalizationOfLocalGlobal ArtinGalois.LocalConstantInductionReductions.GlobalizationOfLocalConstants
  intro hL2 hLoc hLent _ hCFT _ hConstantBaseChangeExists
  have hLLC : LocalCorrespondence.LLC := hLent.fn.1.1
  obtain ⟨a, ε, r, hL⟩ := hLLC.2.2.1
  have hR : ArtinGalois.FamilyRanksAndTraces.Ranks := ArtinGalois.FamilyRanksAndTraces.nRanks_holds hLLC
  have hAI : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility :=
    ArtinGalois.ArtinFamilyInduction.artinInductionReduction_holds hLLC (ArtinGalois.InducedFamilyCharacter.nIndTr_holds hLLC) hR (ArtinGalois.EL.weilRepFirstReduction_holds hLLC)
  have hC1 : CompOne := (ArtinGalois.ComparisonReductions.nCompTw_holds hL2 hLoc hLent hConstantBaseChangeExists).2
  intro F _ v n V hfin
  obtain ⟨k, c, H, μ, hprop, hform⟩ := hLB (lf v) n V hfin
  have hgi := fun i => good_ind hL hLLC hKr hHk hCFT hC1 hX hAI v (H i) (μ i) (hprop i).1 (hprop i).2.1
    (hprop i).2.2.1 (hprop i).2.2.2
  choose y e m d U T hIm hm htr hind hgood using hgi
  have hV := hform y e m d U T hIm hm htr hind
  have hAdd : ∀ φ ψ : Fam F, ∃ η, Add φ ψ η := fun φ ψ => ((hX a ε r hL F F).1 φ ψ).2.2.1
  obtain ⟨m1, m2, ρ, ρ', A, A', h1, h2, h3, h4, h5⟩ := good_sum hR hAdd c (fun i => (T i).tr) hgood
  refine ⟨m1, m2, ρ, ρ', A, A', h1, h2, h3, h4, ?_⟩
  rw [show V.tr = fun w => ∑ i, (c i : ℂ) * (T i).tr w from funext hV]
  exact h5

end ArtinGaloisProofs.e_glob

theorem ArtinGalois.ConditionalReductions.nGlob_holds : ArtinGalois.ConditionalReductions.GlobalizationOfKrasner := by
  unfold ArtinGalois.ConditionalReductions.GlobalizationOfKrasner
  exact ArtinGaloisProofs.e_glob.glob_of
