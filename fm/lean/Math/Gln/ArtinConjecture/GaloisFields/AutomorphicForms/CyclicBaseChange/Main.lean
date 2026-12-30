import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.Fibres
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Filter

theorem ArtinGalois.Fam.cyclic_baseChange_holds : ArtinGalois.Fam.CyclicBaseChangeImplication := by
  unfold ArtinGalois.Fam.CyclicBaseChangeImplication
  intro _ _ _ _
  refine ⟨fun K K' _ _ _ h l σ η hl hc hs hs' hη n hn => ?_, fun K K' _ _ _ h l σ η hl hc hs hs' hη n hn φ hφ => ?_⟩
  · exact ⟨fun φ hφ => ArtinGaloisProofs.CyclicPrimeBaseChange₂.part1 η hη hl hc n hn φ hφ,
      fun φ' hφ hC => ArtinGaloisProofs.CyclicPrimeBaseChange₂.part2 hl hc hs hs' n hn φ' hφ hC,
      fun φ₁ φ₂ φ' h1 h2 => ArtinGaloisProofs.CyclicPrimeBaseChange₂.part3 hl hc hs hs' η hη n hn φ₁ φ₂ φ' h1 h2,
      fun φ' hφ hC => ArtinGaloisProofs.CyclicPrimeBaseChange₂.part4 hl hc hs hs' n hn φ' hφ hC⟩
  · exact ArtinGaloisProofs.CyclicPrimeBaseChange₂.iso hl hc n hn φ hφ
