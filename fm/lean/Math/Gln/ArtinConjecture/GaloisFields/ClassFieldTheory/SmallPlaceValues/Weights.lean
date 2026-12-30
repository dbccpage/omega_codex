import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.SmallPlaceValues.WeightsAtInfinity
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.SmallPlaceValues.WeightSum
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField
open DworkFamily.St (Ql)
open ArtinGalois.Fam

theorem ArtinGalois.Fam.HeckeValueAtP.compositumHeckeCharacterWeights_holds : ArtinGalois.Fam.HeckeValueAtP.CompositumHeckeCharacterWeights := by
  unfold ArtinGalois.Fam.HeckeValueAtP.CompositumHeckeCharacterWeights
  intro _ hI _ _ B D A η hη _ _ hnf χ hχ hb k hk
  exact ArtinGaloisProofs.HeckeWeightsAtInfinity.main hI B D A η hη hnf χ hχ hb k hk

theorem ArtinGalois.Fam.HeckeValueAtP.sumSmall_holds : ArtinGalois.Fam.HeckeValueAtP.SumSmall := by
  unfold ArtinGalois.Fam.HeckeValueAtP.SumSmall
  intro _ _ _ B D A η _ _ _ _ w' _ hsm K1 _ h w e he hc j χa hj hμ k hk s hs
  refine ArtinGaloisProofs.HeckeWeightsAtInfinity.sum_eq w' w e he (fun τ => s ((B.iC : Ql B.p →+* ℂ).comp τ))
    (fun ι => (lamOf χa).a (rs (D.noR K1 h.1.1).hFK ι) (lastIndex₂ (D.noR K1 h.1.1))) fun σ => ?_
  rw [ArtinGaloisProofs.HeckeWeightsAtInfinity.pt A hk hs (ArtinGaloisProofs.HeckeWeightsAtInfinity.toD χa) hj hμ hsm (ArtinGaloisProofs.PlaceEmbeddingCount.cres_induces_place _),
    ArtinGaloisProofs.HeckeWeightsAtInfinity.a_last]
  exact congrArg (fun t => -((B.b : ℤ) * B.κ) - (χa.m t : ℤ)) (RingHom.ext fun x => congrArg σ.1 (hc x))
