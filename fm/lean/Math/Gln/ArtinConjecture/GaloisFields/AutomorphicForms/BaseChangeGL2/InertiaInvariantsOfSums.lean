import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ConverseTheorem
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricExponents.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.TemperedMembers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.UnitarySums
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.SumOfFamilies
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConverse.IrreducibleTensorInvariants
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.InertiaInvariantVector
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BaseChangeRankTwo
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (lf WD)

theorem small_add {F : Type} [Field F] [NumberField F] {φ ψ η : Fam F} (h : Add φ ψ η)
    (hφ : ArtinGalois.Par.Small φ) (hψ : ArtinGalois.Par.Small ψ) : ArtinGalois.Par.Small η := by
  refine ⟨fun v => ArtinGaloisProofs.e_small.smallF_sum (h.1 v) (fun b => ?_), fun w hw => ?_, fun w hw => ?_⟩
  · cases b
    · exact hψ.1 v
    · exact hφ.1 v
  · rw [h.2.1 w hw]
    have := ArtinGaloisProofs.e_small.smallR_sum (fun b : Bool => cond b (φ.re w hw) (ψ.re w hw))
      (fun b => by cases b; exacts [hψ.2.1 w hw, hφ.2.1 w hw])
    simpa [Fintype.sum_bool] using this
  · rw [h.2.2 w hw]
    have := ArtinGaloisProofs.e_small.smallC_sum (fun b : Bool => cond b (φ.co w hw) (ψ.co w hw))
      (fun b => by cases b; exacts [hψ.2.2 w hw, hφ.2.2 w hw])
    simpa [Fintype.sum_bool] using this

theorem inv_add {x : LocalCorrespondence.LF} {n : ℕ} {d : Bool → ℕ} {V : ∀ b, WD x (d b)} {U : WD x n}
    (h : WD.IsSum V 0 U) (hV : ∀ b, (V b).inv = ⊥) : U.inv = ⊥ := by
  have h2 := ArtinGaloisProofs.AbelianParameterLocalExtension.isSum_two h
  refine ArtinGaloisProofs.InertiaInvariantVector.inv_eq_bot_of_inverse_lFactor_eq_one (Φ := 1) fun s => ?_
  rw [ArtinGaloisProofs.e_loc3.inverse_lFactor_directSum _ _ h2 1 s]
  exact Finset.prod_eq_one fun i _ => ArtinGaloisProofs.LocalConverseTensorDual.inverseLFactor_eq_one_of_inv_eq_bot _ _ (hV _) s

end ArtinGaloisProofs.BaseChangeRankTwo
