import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.NoMonodromyDescent
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalParameters.SumParameterComparison
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Filter
noncomputable section
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.BoundedStepLemmas ArtinGaloisProofs.locBdJ ArtinGaloisProofs.LocalBoundGaloisDescent

theorem ArtinGalois.StepBoundSupport.localBoundGaloisDescent_holds : ArtinGalois.StepBoundSupport.LocalBoundOfFamilyStepBound := by
  unfold ArtinGalois.StepBoundSupport.LocalBoundOfFamilyStepBound
  intro htemperedMember hBN hSB hSE hTS hIns k k' L K _ _ _ _ hS T Tw hBF hd
  obtain ⟨K'', hK, hNF, htow, C, hC⟩ := hTS hIns k k' L K hS T Tw hBF hd
  obtain ⟨e₁, he₁⟩ := hC 0
  refine ⟨e₁, fun e he t ht SK hsph hbc a ε r hL u hu m V hV => ?_⟩
  have hkK : k ≤ K := hS.le1.trans hS.le2
  have hSK : IsSum SK := ⟨unitary_of_isBaseChange_of_norm_eq_one hkK t (htemperedMember k Tw e t ht.1) SK hbc, hsph⟩
  have htop : DescentProperty hkK SK (fun v => v ∈ Tw.S ∨ v ∈ T.Sig) r K'' := by
    intro hKF _ B hB hae φ hφ w hw
    exact (he₁ e he t ht SK hsph hbc B hB hae a ε r hL φ hφ w hw).1
  have hdsc := descendF hL hSB hSE hIns.2.1.comp hkK hK htow SK _ htop
  obtain ⟨φ, hφ⟩ := (hIns.2.1.comp a ε r hL K SK hsph).1
  have hae : (letI := ArtinGalois.alg (le_refl K); EqAtAlmostAllPlaces (isobaricSumDatum SK) (res K (isobaricSumDatum SK))) := by
    rw [res_self]; exact ae_self _
  have hb := hdsc (le_refl K) SK hSK hae φ hφ u hu
  obtain ⟨hm, hiso⟩ := (ArtinGalois.BrauerParameterFamilies.sumParameterComponentOfInputs_holds hIns.1 a ε r hL K SK φ hsph hφ u).2 m V hV
  subst hm
  have hbV := bounded_of_iso hiso hb
  exact ⟨hBN _ _ V hbV, hbV⟩
