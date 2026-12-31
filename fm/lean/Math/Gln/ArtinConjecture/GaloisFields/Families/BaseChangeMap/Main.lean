import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.Kernel
set_option autoImplicit false
open scoped Classical

theorem ArtinGalois.Fam.CyclicDescentHeckeAlgebra.n_join_holds : ArtinGalois.Fam.CyclicDescentHeckeAlgebra.N_join := by
  unfold ArtinGalois.Fam.CyclicDescentHeckeAlgebra.N_join ArtinGalois.Fam.CyclicDescentUnramified.BaseChangeMapOfLevel
  intro h1 h3 _ hH B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hY hk g Q hg hQ hQa hgQ S h hq hS hμ χ' x' φ'
    hanc happ hQx hx' hint φ hφ hbc' hunr nn hnn hok hχ hnnS 𝔊1 hcan 𝓕
  obtain ⟨t, ht, hb, hker⟩ := h1 hH B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hY hk g Q hg hQ hQa hgQ S h hq
    hS hμ χ' x' φ' hanc happ hQx hx' hint φ hφ hbc' hunr nn hnn hok hχ hnnS 𝔊1 hcan 𝓕
  have hQt := ArtinGaloisProofs.CyclicDescentHeckeAlgebra.baseChange_kernel_holds hH B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hY hk g Q hg hQ hQa hgQ S h hq
    hS hμ χ' x' φ' hanc happ hQx hx' hint φ hφ hbc' hunr nn hnn hok hχ hnnS 𝔊1 hcan 𝓕 t ht hb hker
  exact ⟨t, ht, hQt, h3 hH B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hY hk g Q hg hQ hQa hgQ S h hq
    hS hμ χ' x' φ' hanc happ hQx hx' hint φ hφ hbc' hunr nn hnn hok hχ hnnS 𝔊1 hcan 𝓕 t ht hb hker hQt, hb⟩
