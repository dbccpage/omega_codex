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

theorem coverLevelData_cusp_iff_isCuspValuation (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) (hy : rd κ (Gt.D (κ + 1)).y = yt) (hyD : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).yD = LinearFactorProduct₃ yt Fs)
    (v : ValuationSubring Kt) : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Cusp v ↔ IsCuspValuation X Kt yt Fs ht v := by
  unfold FrobeniusLevelData.Cusp IsCuspValuation
  rw [hyD]
  have hy' : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).red (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Dt.y = yt := hy
  rw [hy']
  constructor
  · rintro ⟨h1, h2, h3, i, hi⟩
    refine ⟨h1, h2, h3, (IndexEquivFin X).symm i, ?_⟩
    have hb' : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).hb i = ht ((IndexEquivFin X).symm i) := coverLevelData_hb_eq X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG i
    rw [hb'] at hi
    exact hi
  · rintro ⟨h1, h2, h3, i, hi⟩
    refine ⟨h1, h2, h3, IndexEquivFin X i, ?_⟩
    have hb' : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).hb (IndexEquivFin X i) = ht i :=
      (coverLevelData_hb_eq X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG (IndexEquivFin X i)).trans (by rw [Equiv.symm_apply_apply])
    rw [hb']
    exact hi

theorem coverLevelData_good_of_isGoodExponent (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu)
    (hr : Set.range (algebraMap (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt) =
      Set.range (algebraMap X.k Kt)) (hy : rd κ (Gt.D (κ + 1)).y = yt) (hyD : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).yD = LinearFactorProduct₃ yt Fs)
    (n0 : ℕ) (x0 : Idx X.J X.t → ℕ) (hg : IsGoodExponent (p := p) X Kt yt Fs ht ist b κ n0 x0) :
    (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Good n0 (fun j => x0 ((IndexEquivFin X).symm j)) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
  have hq' : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).q = qq X := hq.symm
  have hp' : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).hpow (fun j => x0 ((IndexEquivFin X).symm j)) = hpt X Kt ht x0 :=
    coverLevelData_monomial_eq X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG x0
  unfold FrobeniusLevelData.Good
  rw [hq', hp']
  refine ⟨fun i => g1 _, g2, fun de hde => ?_, fun de hde z => ?_, fun v hv u => ?_, ?_⟩
  · exact g3 _ ((coverLevelData_mem_iff_mem_scalingGaloisElements X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG hr de).mp hde)
  · exact g4 _ (fun h => hde ((coverLevelData_mem_iff_mem_scalingGaloisElements X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG hr de).mpr h)) z
  · exact g5 v ((coverLevelData_cusp_iff_isCuspValuation X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG hy hyD v).mp hv) u
  · show x0 ((IndexEquivFin X).symm (IndexEquivFin X ist)) < _
    rw [Equiv.symm_apply_apply]
    exact g6

end Hzk
end G
end PadicSections
