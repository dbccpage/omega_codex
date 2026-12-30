import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.ConjugationHomeomorphism

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem liftTrivialNearIdentity_main : LiftTrivialNearIdentity := by
  intro H k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l x z W Wc D e hr eb O _ G io R hctx U hUn hUo
  obtain ⟨hB, hAA, hAlg, hD, -, hio, -⟩ := hctx
  obtain ⟨⟨-, -, -, -, -, hl, hlk, -⟩, -⟩ := hD
  have hCont : LiftActionContinuous := H.2.2.2.2.2.1
  haveI : IsGalois F (twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))) :=
    twT_isGalois A F AA l _
  let Φ := GenericPointGroupIso e R
  let U' : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))) :=
    U.comap Φ.symm.toMulEquiv.toMonoidHom
  have hU'n : U'.Normal := Subgroup.Normal.comap hUn _
  have hU'o : IsOpen (U' : Set (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L))))) :=
    hUo.preimage Φ.symm.continuous
  obtain ⟨V, hVo, hV⟩ := hCont k L A F AA l hB hAA hAlg hl hlk ∅ Set.finite_empty io hio U' hU'n hU'o
  refine ⟨V, hVo, fun si hsi g hg => ?_⟩
  obtain ⟨τ, hτ, hτU⟩ := hV si hsi
  have hK : KeepsBaseField (K := F) τ := keepsBaseField_of_isTowerLift hB.2.2.2.2.2.2 io hio si τ hτ
  let C := GaloisConjHomeo τ hK
  refine ⟨(Φ.trans C).trans Φ.symm, ⟨τ, fun y => hτ.1 y (g y) (hg y), hτ.2, fun x' m => ?_⟩,
    fun x' => ?_⟩
  · show _ = τ _
    simp [Φ, C, galoisConjHomeo_apply]
  · have hc : twIsConj τ (Φ x') (Φ (((Φ.trans C).trans Φ.symm) x')) := fun m => by
      show _ = τ _
      simp [Φ, C, galoisConjHomeo_apply]
    have h3 : Φ.symm (Φ (((Φ.trans C).trans Φ.symm) x') * (Φ x')⁻¹) ∈ U := hτU _ _ hc
    rw [map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply,
      ContinuousMulEquiv.symm_apply_apply] at h3
    exact h3

end G
end PadicSections
