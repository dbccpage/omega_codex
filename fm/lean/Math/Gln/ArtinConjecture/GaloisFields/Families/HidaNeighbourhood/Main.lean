import Gln.ArtinConjecture.GaloisFields.Families.HidaNeighbourhood.PointUniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.NearbyPoints
open DworkFamily.St (Ql)

theorem ArtinGalois.Fam.NearbyPoints.n_join_holds : ArtinGalois.Fam.NearbyPoints.N_join := by
  unfold ArtinGalois.Fam.NearbyPoints.N_join
  intro h1 h2
  unfold ArtinGalois.Fam.PointUniqueness.HidaFamilyCarriesNearbyApproximants
  intro _ hH hL hO hD hA hS1 hS2 B D c 𝔊 φ0 𝓕 b Z hZ Zn hC χ y Fs hy hcap
  obtain ⟨s, P, hsep⟩ := hS1 hH hL hO hD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC χ y Fs hy hcap
  have hP0 := hS2 hH hL hO hD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC χ y Fs hy hcap s P hsep
  have polarization_condition : IsSeparatingPolynomial 𝓕 Z Zn s P := ⟨hsep.1, hP0, hsep.2.2.1, hsep.2.2.2.1⟩
  obtain ⟨e, hye, he⟩ := h1 hH hL hO hD hA hS1 hS2 B D c 𝔊 φ0 𝓕 b Z hZ Zn hC χ y Fs hy hcap s P hsep polarization_condition
  refine ⟨e * (derivative P).eval₂ Z.bB (Z.bT (𝓕.π s)), ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hye hsep.2.1
  · intro χ' y' Fs' hy' hne
    rw [map_mul] at hne
    have hsep' := he χ' y' Fs' hy' (left_ne_zero_of_mul hne)
    have hex := h2 hH hL hO hD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC s P polarization_condition χ' y' Fs' hy' (right_ne_zero_of_mul hne) hsep'
    have huq := ArtinGaloisProofs.NearbyPoints.nearUq hH hL hO hD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC s P polarization_condition χ' y' Fs' hy'
      (right_ne_zero_of_mul hne)
    filter_upwards [hex, huq] with n k1 k2
    obtain ⟨yn, hyn⟩ := k1
    exact ⟨yn, hyn, fun yn' h => k2 _ _ h hyn⟩
