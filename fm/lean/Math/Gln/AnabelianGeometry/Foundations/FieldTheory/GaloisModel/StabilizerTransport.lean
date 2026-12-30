import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.Defs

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

theorem coverLevelData_hb_eq (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) (j : Fin (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).t) : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).hb j = ht ((IndexEquivFin X).symm j) :=
  ((hG κ).2.2.2.2.2.2.2.2.2.2.1 _).2

theorem coverLevelData_monomial_eq (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) (x0 : Idx X.J X.t → ℕ) :
    (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).hpow (fun j => x0 ((IndexEquivFin X).symm j)) = hpt X Kt ht x0 := by
  unfold FrobeniusLevelData.hpow hpt
  refine Fintype.prod_equiv (IndexEquivFin X).symm _ _ fun j => ?_
  exact congrArg (· ^ _) (coverLevelData_hb_eq X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG j)

theorem coverLevelData_mem_iff_mem_scalingGaloisElements (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) (hr : Set.range (algebraMap (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt) =
      Set.range (algebraMap X.k Kt)) (de : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).LevelGaloisGroup) :
    de ∈ (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).DeP ↔ GaloisEquivOfCarrierEq _ _ hL de ∈ ScalingGaloisElements X Kt yt ht := by
  have key : ∀ z w : Kt, (∃ c : IsLocalRing.ResidueField (Wkk X om (κ + 1)), z = algebraMap _ Kt c * w) ↔
      (∃ c : X.k, z = algebraMap X.k Kt c * w) := by
    intro z w
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨c', hc'⟩ : algebraMap _ Kt c ∈ Set.range (algebraMap X.k Kt) := hr ▸ Set.mem_range_self c
      exact ⟨c', by rw [hc', hc]⟩
    · rintro ⟨c, hc⟩
      obtain ⟨c', hc'⟩ : algebraMap X.k Kt c ∈ Set.range (algebraMap (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt) :=
        hr.symm ▸ Set.mem_range_self c
      exact ⟨c', by rw [hc', hc]⟩
  constructor
  · intro h i
    have := h (IndexEquivFin X i)
    have hb' : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).hb (IndexEquivFin X i) = ht i :=
      (coverLevelData_hb_eq X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG (IndexEquivFin X i)).trans (by rw [Equiv.symm_apply_apply])
    rw [hb'] at this
    exact (key _ _).mp this
  · intro h j
    have := h ((IndexEquivFin X).symm j)
    have hb' : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).hb j = ht ((IndexEquivFin X).symm j) := coverLevelData_hb_eq X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG j
    rw [hb']
    exact (key _ _).mpr this

end Hzk
end G
end PadicSections
