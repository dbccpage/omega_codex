import Gln.ArtinConjecture.GaloisFields.LFunctions.PairingSeries.PairingTerms
set_option autoImplicit false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.PW
open DworkFamily.St ArtinGalois.FieldTowers

theorem pairingContinuationsAgree_holds : ArtinGalois.PW.PairingContinuationsAgree := by
  unfold ArtinGalois.PW.PairingContinuationsAgree
  intro k k' L K _ _ _ _ hS T _
  have hφ : (base T).φ = fun p : (places k).P => inducedTwistDatum T (wOf p) (ArtinGalois.AW.Places.deg p) / ArtinGaloisProofs.brA.sqrtDegMulNormPow p := by
    funext p
    unfold base inducedTwistDatum ArtinGaloisProofs.brA.sqrtDegMulNormPow
    dsimp only
    split_ifs
    · exact (zero_div _).symm
    · rfl
  have hd : ∀ π : (base T).Form, (base T).dat π =
      fun p : (places k).P => rootD π.out.1 (wOf p) (ArtinGalois.AW.Places.deg p) / ArtinGaloisProofs.brA.sqrtDegMulNormPow p := fun _ => rfl
  refine ⟨fun G => ?_, fun π G => ?_⟩
  · unfold ArtinGalois.HankelTransformContinuation.Cont ArtinGalois.Pair.Cont
    refine and_congr Iff.rfl (forall_congr' fun z => imp_congr_right fun _ => ?_)
    rw [ArtinGalois.AW.Places.D, hφ]
    exact Iff.of_eq (congrArg (fun x => G z = cexp x) (ArtinGaloisProofs.brA.pairing_eq_pairSeries (inducedTwistDatum T) (inducedTwistDatum T) z))
  · unfold ArtinGalois.HankelTransformContinuation.Cont ArtinGalois.Pair.Cont
    refine and_congr Iff.rfl (forall_congr' fun z => imp_congr_right fun _ => ?_)
    rw [ArtinGalois.AW.Places.D, hφ, hd]
    exact Iff.of_eq (congrArg (fun x => G z = cexp x) (ArtinGaloisProofs.brA.pairing_eq_pairSeries (inducedTwistDatum T) (rootD π.out.1) z))

end ArtinGalois.PW
