import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.Statement
import Gln.ArtinConjecture.GaloisFields.Families.FamilyComparison.SingleBaseFamily
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.F12_three ArtinGaloisProofs.F12_three

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.F12_three.n_join2_holds : ArtinGalois.Fam.F12_three.SeparatingHeckeElementOfParts := by
  intro inst K Lv Pl Sp hUp hIns hO hS hF h101 B D c A 𝔊 φ0 𝓕 a hseed u
  obtain ⟨l, hl, hsep⟩ := Sp B D c A 𝔊 φ0 𝓕 a hseed u
  obtain ⟨H, C, h𝔊, hC0, -⟩ := hUp.spec B D c 𝔊 hseed.1 𝓕.can
  subst h𝔊
  obtain ⟨-, ⟨ls, -, hls⟩, -⟩ := hS B D c
  obtain ⟨𝒬, m, -, hQall, hm, hQs⟩ := Pl B D c A H C φ0 𝓕 a hseed hC0 ls hls l (fun e he => (hl e he).1) hsep
  refine ⟨∏ Q ∈ 𝒬, m Q, l, Polynomial.monic_prod_of_monic _ _ (fun Q hQ => (hm Q hQ).1), hl, ?_⟩
  intro c' hc 𝔊' φ0' 𝓕0 hseed0
  exact comparison_single_seed_family hUp hF K Lv hC0 𝓕 hseed ls hls l 𝒬 m hQall (fun Q hQ => (hm Q hQ).2) hQs c' hc 𝔊' φ0' 𝓕0 hseed0
