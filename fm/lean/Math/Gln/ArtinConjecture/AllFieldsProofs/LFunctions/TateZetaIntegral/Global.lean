import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.GlobalIdentity
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical

theorem ArtinAllFieldsProofs.Z.X.headTateGlobalOf_holds : ArtinAllFieldsProofs.Z.X.HeadTateGlobalOf := by
  unfold ArtinAllFieldsProofs.Z.X.HeadTateGlobalOf
  intro hU hFE _ _ hP hI
  intro p _ ι E _ _ ιE _ K _ _ _ S lev Uw U hUo hm hout A hA hbij n u hu χ k hc hk
  exact ArtinAllFieldsLemmas.FiniteOrderTateZeta.global hU hFE hP hI lev Uw U hUo hm hout A
    (fun a ha w hw => by rw [← ArtinAllFieldsLemmas.FiniteOrderTateZeta.det_cpt, hA a ha w hw, map_one]) hbij _ hu χ k hc hk
