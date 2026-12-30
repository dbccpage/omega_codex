import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.AlgebraicCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ProPProjection.HodgeTateWeights

set_option autoImplicit false

open DworkFamily.St

theorem ArtinGalois.BNodes14.proPProjection_holds : ArtinGalois.BNodes14.TwistHasProPImage := by
  unfold ArtinGalois.BNodes14.TwistHasProPImage
  intro p _ E Mf j w ν hFD hA
  obtain ⟨hI, hine, hcc, hloc⟩ := hA
  obtain ⟨m, hm0, hmc, hmn⟩ := ArtinGaloisProofs.CharacterProPProjection.exists_m hI
  have H : ArtinGaloisProofs.CharacterProPProjection.Hyp Mf ν m := ⟨hI, hm0, hmc, hmn⟩
  refine ⟨ArtinGaloisProofs.CharacterProPProjection.proPPartChar m ν, ArtinGaloisProofs.CharacterProPProjection.isRep_proPPartChar H, fun g hg => ArtinGaloisProofs.CharacterProPProjection.norm_proPPartChar_sub_one_lt_one H hg, ?_, ?_, ?_⟩
  · intro P hP hpP g hg
    obtain ⟨n, _, hnc, hνn⟩ := hine P hP hpP g hg
    exact ArtinGaloisProofs.CharacterProPProjection.proPPartChar_eq_one_of_pow_eq_one H (Subgroup.mem_inf.1 hg).2 hnc hνn
  · intro c hc g hg
    exact ArtinGaloisProofs.CharacterProPProjection.proPPartChar_conj_eq_inv H hg (hcc c hc g hg)
  · intro P hP j' hj' hE
    obtain ⟨F', hMF, hFD', hcop, hcr, hht⟩ := hloc P hP j' hj' hE
    exact ArtinGaloisProofs.CharacterProPProjection.local_psi H hj' F' hMF hFD' hcop hcr hht
