import Gln.ArtinConjecture.GaloisFields.LFunctions.StripIdentity.FromRootBounds
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.StripIdentityRank
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory
open scoped Classical

theorem ArtinGalois.AutomorphicHeckeAnalysis.StripIdentityDualRank.xStripId9b_holds : ArtinGalois.AutomorphicHeckeAnalysis.StripIdentityDualRank.XStripId9b := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.StripIdentityDualRank.XStripId9b
  intro hPG hGU hRP hRB hEI hB41
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalValueStripIdentity.StripId9 ArtinGalois.AutomorphicHeckeAnalysis.L10.ForLargeStandardSystems ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hBF g R
  refine ⟨R + 1, fun n hn O => ⟨0, fun M₀ _ => ⟨0, fun κ _ Tw _ S M _ _ _ r hr => ?_⟩⟩⟩
  have hr' := Finset.mem_Icc.1 hr
  have hSR : ∀ π : (ArtinGalois.PW.base T).Form, (ArtinGalois.PW.base T).rank ((ArtinGalois.PW.base T).star π) = (ArtinGalois.PW.base T).rank π :=
    fun π => ((hB41 k k' L K hS T gc hBF).2 π).2.1
  have hprob : ∀ w, IsProbabilityMeasure ((ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).hμ w) := by
    intro w
    have e : (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).hμ w = if h : ∃ μ : Measure (ArtinGalois.AW.grp n ((ArtinGalois.PW.places k).split w)),
        IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant then h.choose else 0 := rfl
    rw [e, dif_pos (ArtinGaloisProofs.CompactGroupHaarGrading.haar_exists _ _)]
    exact (Classical.choose_spec (ArtinGaloisProofs.CompactGroupHaarGrading.haar_exists _ _)).1
  exact ArtinGaloisProofs.StripRatioFactors.strip_body hPG hGU hRP hRB hEI T gc g R n O κ Tw S r hr'.2 (by omega) (by omega) hSR hprob
