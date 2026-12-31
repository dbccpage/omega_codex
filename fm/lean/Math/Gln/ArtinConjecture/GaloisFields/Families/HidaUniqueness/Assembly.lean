import Gln.ArtinConjecture.GaloisFields.Families.HidaUniqueness.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PointUniqueness
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.PointUniqueness
open DworkFamily.St (Ql)

theorem join (hN : HidaFamilyCarriesNearbyApproximants) (hU : HidaFamilySequenceUnique) : HidaFamilyIndependentOfPoint := by
  unfold HidaFamilyIndependentOfPoint
  intro hA hS1 hS2 _ hH h13 h13o hD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs χ' y' Fs' hy hy' hcap
  obtain ⟨Zn', hC1', hcap'⟩ := hA hH h13 h13o hD B D c 𝔊 φ0 𝓕 b Z hZ χ' y' Fs' hy'
  obtain ⟨e, he, hne⟩ := hN hH h13 h13o hD hA hS1 hS2 B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hy hcap
  obtain ⟨e', he', hne'⟩ := hN hH h13 h13o hD hA hS1 hS2 B D c 𝔊 φ0 𝓕 b Z hZ Zn' hC1' χ' y' Fs' hy' hcap'
  have h0 : e ≠ 0 := fun h => he (by rw [h, map_zero])
  have h0' : e' ≠ 0 := fun h => he' (by rw [h, map_zero])
  obtain ⟨χ'', y'', Fs'', hy'', hval⟩ := hD hH B D c 𝔊 φ0 𝓕 b Z hZ (e * e') (mul_ne_zero h0 h0')
  rw [map_mul] at hval
  exact hU hH h13 h13o hD hA hS1 hS2 B D c 𝔊 φ0 𝓕 b Z hZ Zn Zn' hC1 hC1' χ'' y'' Fs'' hy''
    (hne χ'' y'' Fs'' hy'' (left_ne_zero_of_mul hval)) (hne' χ'' y'' Fs'' hy'' (right_ne_zero_of_mul hval))
    χ' y' Fs' hy' hcap'

end ArtinGaloisProofs.PointUniqueness
