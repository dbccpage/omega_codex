import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.StabilizerTransport

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (ist : Idx X.J X.t) (b : ℕ)
  (rd : ∀ κ, Gt.A (κ + 1) →+* Kt)
  (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
  (hu : ∀ κ, Idx X.J X.t → (Gt.A κ)ˣ) (κ : ℕ) [IsLocalRing (Wkk X om (κ + 1))]
  [Algebra (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt]
  (hq : qq X = Nat.card (IsLocalRing.ResidueField (Wkk X om (κ + 1))))
  (hL : ((IntermediateField.adjoin (IsLocalRing.ResidueField (Wkk X om (κ + 1)))
      {rd κ (Gt.D (κ + 1)).y} : IntermediateField _ Kt) : Set Kt) =
      (IntermediateField.adjoin X.k {yt} : IntermediateField X.k Kt))
  (D0 : Polynomial (Wkk X om (κ + 1)))
  (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)

def ScalingAutomorphismEquiv (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu)
    (hr : Set.range (algebraMap (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt) =
      Set.range (algebraMap X.k Kt)) : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).DeP ≃ ScalingGaloisElements X Kt yt ht where
  toFun de := ⟨GaloisEquivOfCarrierEq _ _ hL de.1, (coverLevelData_mem_iff_mem_scalingGaloisElements X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG hr de.1).mp de.2⟩
  invFun de := ⟨(GaloisEquivOfCarrierEq _ _ hL).symm de.1, (coverLevelData_mem_iff_mem_scalingGaloisElements X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG hr _).mpr
    (by rw [MulEquiv.apply_symm_apply]; exact de.2)⟩
  left_inv de := by ext x; rfl
  right_inv de := by ext x; rfl

theorem coverLevelData_galoisSumAction_eq (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu)
    (hr : Set.range (algebraMap (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt) =
      Set.range (algebraMap X.k Kt)) {n : ℕ} (i : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).DeP → Fin n → (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Wk) (a : Gt.A (κ + 1)) :
    groupRingAction X om Gt Kt yt ht act κ (fun de => i ((ScalingAutomorphismEquiv X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG hr).symm de)) a =
      (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).galoisSumAction i a := by
  funext c
  unfold groupRingAction FrobeniusLevelData.galoisSumAction
  rw [← finsum_comp_equiv (ScalingAutomorphismEquiv X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG hr)]
  refine finsum_congr fun de => ?_
  have h := Equiv.symm_apply_apply (ScalingAutomorphismEquiv X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG hr) de
  exact congrArg (fun d => (act (κ + 1)) (GaloisEquivOfCarrierEq _ _ hL de.1) a *
    algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1)) (i d c)) h

end Hzk
end G
end PadicSections
