import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.NormParameters
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
noncomputable section
open ArtinGaloisProofs.F8B_hk2 ArtinGalois.Fam.F8B_hk2

theorem ArtinGalois.Fam.F8B_hk2.n_j4_holds : ArtinGalois.Fam.F8B_hk2.CentralCharLanglandsOfHeckeCharFacts := by
  unfold ArtinGalois.Fam.F8B_hk2.CentralCharLanglandsOfHeckeCharFacts ArtinGalois.Fam.CentralCharacterOfLocalLanglands ArtinGalois.Fam.CentralCharacterRankOneForm
  intro _ hCP hP1 _ hS K _ _ n φ hn hφ
  obtain ⟨c, hk, hc⟩ := cen_exists hφ.1
  have hcs := centralCharacter_of_mem_formSpace hS hn hφ hc
  refine ⟨toG c, ⟨isCuspForm_characterForm hk, spherical_characterForm hk⟩, fun z g => ?_, fun e P hP => embeddingParameter_characterForm_sum hCP hP1 hn hk hcs e P hP,
    fun w a h => satakeAt_characterForm_prod hk hcs h, fun ar ε r hL w V hV => exists_finiteParameter_characterForm_det hk hcs hL hV⟩
  rw [toG_dia_one_eq]; exact hc z g

theorem ArtinGalois.Fam.F8B_hk2.n_j2_holds : ArtinGalois.Fam.F8B_hk2.N_j2 := by
  unfold ArtinGalois.Fam.F8B_hk2.N_j2 ArtinGalois.Fam.NormCompositionOfLocalLanglands ArtinGalois.Fam.HeckeCharNormCompositionExact
  intro hT hCP hP1 hNA hLLC K K' _ _ _ h χ hχ
  obtain ⟨N, hNc, hNp, hex, hloc, hinf⟩ := hNA K K' h
  obtain ⟨c, hk, hc⟩ := cen_exists hχ.1
  have hcs := rig1 hT hχ.1 hχ.2 hk hc
  have hk' : IsUnitaryHeckeCharacter₆ (c.comp N) := heckeCharacter_comp_norm hk hNc hNp
  refine ⟨toG (c.comp N), ⟨hχ.1, isCuspForm_characterForm hk', hχ.2, spherical_characterForm hk',
    Eventually.of_forall fun w' w f a hO hs => sat_pull hex hloc hχ.1 hc hO hs⟩,
    fun e' P hP => embeddingParameter_comp_norm hCP hP1 hinf hk hcs hk' e' P hP,
    fun ar ε r hL w w' e V V' he hV hR => finiteParameter_comp_norm hLLC (fun v v' e he => (hloc v v' e he).1) hcs hk' hL e he hV hR⟩
