import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryDescent.OrdinaryAtPlace
import Gln.ArtinConjecture.GaloisFields.Families.OccurringSystems.FiniteOrderExponents
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.CyclicDescentOldform.ordinarityDescends_holds : ArtinGalois.Fam.CyclicDescentOldform.OrdinarityDescends := by
  unfold ArtinGalois.Fam.CyclicDescentOldform.OrdinarityDescends
  intro _ hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 _ _ _ _ hspl _ g Q _ _ _ _ S h hq _ _ χ' x' φ' hanc _ _ _ _
    φ _ hbc htor
  have hI : ArtinGalois.Fam.AutomorphicInputs := hyp.2.1
  have hTow : ArtinGalois.Fam.BaseChangeTowerProperties := hyp.2.2.2.2.2.2.1
  have hfin := hanc.2.2.1
  have hm := ArtinGaloisProofs.IsobaricFromComparison.m_eq_zero χ' hfin
  have hd : ∀ v, (ArtinGaloisProofs.SplitPlaceOrdinarity.eF Y.L v).deg = 1 := fun v =>
    ArtinGaloisProofs.SplitPlaceOrdinarity.deg_one Y.L.hF (ArtinGaloisProofs.SplitPlaceOrdinarity.ov_sel Y.L v) (ArtinGaloisProofs.SplitPlaceOrdinarity.decomposition_inf_gal_le_of_split Y hspl v.2) _ (ArtinGaloisProofs.SplitPlaceOrdinarity.eOv_eF Y.L v)
  exact ⟨ArtinGaloisProofs.SplitPlaceOrdinarity.mu Y.L hd χ', ArtinGaloisProofs.SplitPlaceOrdinarity.mu_fin Y.L hd χ' hfin, ArtinGaloisProofs.SplitPlaceOrdinarity.mu_range Y.L hd χ',
    fun v w hw => ArtinGaloisProofs.SplitPlaceOrdinarity.ord_at hI hTow Y hspl χ' hm φ' (fun v' w' hw' => hanc.2.1.1.2.2.2.2.2.1 v' w' hw')
      φ hbc htor hd v w hw⟩
