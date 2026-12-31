import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.RingAxioms
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.FieldAxioms
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.ResidueField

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

theorem coverLevelData_ax (hX : SrcAx p X) (hR1 : R1) (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) (hGt : Gt.IsGeometricModel)
    (hres : ∀ c, algebraMap (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt (IsLocalRing.residue _ c) =
      rd κ (algebraMap _ (Gt.A (κ + 1)) c))
    (hr : Set.range (algebraMap (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt) =
      Set.range (algebraMap X.k Kt)) (hy : rd κ (Gt.D (κ + 1)).y = yt)
    (hD0 : rd κ ((D0.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y) =
      ∏ a ∈ Fs, (yt - algebraMap X.k Kt a)) (hmon : D0.Monic) (hc0 : IsUnit (D0.coeff 0))
    [FiniteDimensional (IntermediateField.adjoin X.k {yt}) Kt]
    [IsGalois (IntermediateField.adjoin X.k {yt}) Kt] (hfun : B.IsFunField X.k Kt)
    (hSS : ∀ v ∈ NonUnitPlacesOfTranslates X.k yt Fs, Nat.card (IsLocalRing.ResidueField v) = qq X) :
    (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).IsFrobeniusLevelData := by
  haveI : Finite X.k := hX.1
  haveI : CharP X.k p := hX.2.1
  obtain ⟨eq⟩ := nonempty_residueField_truncatedWitt_equiv X hX om hR1 κ
  have hyD := coverLevelData_yD_eq_Ey X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs hy hD0
  have hfg := finiteDimensional_and_isGalois_adjoin_reduction X om Gt Kt yt rd κ hL
  have hsi := coverLevelData_si_sub_pow_mem_pA X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG
  refine ⟨Nat.le_add_left 1 κ, maximalIdeal_truncatedWitt_eq_span_p X hX om hR1 κ,
    coverLevelData_pk_pow_eq_zero X om Gt Kt yt ist b rd act hu κ hq hL D0,
    Finite.of_equiv _ eq.symm.toEquiv,
    charP_of_injective_ringHom (f := eq.symm.toRingHom) (fun a b h => eq.symm.injective h) p,
    (Fact.out : p.Prime), coverLevelData_torsion_eq_pow_smul X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG,
    (hG κ).2.2.2.2.2.2.1, hGt.1 (κ + 1), hsi.1, hsi.2, fun c => (hres c).symm,
    coverLevelData_ker_red X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG, hfg.1, hfg.2,
    isFunField_residueField₂ X om Kt κ hr hfun, hmon, hc0, ?_,
    coverLevelData_reduction_action X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG,
    coverLevelData_distinguished_eq_coordinate_pow X om Gt Kt yt ist b rd act hu κ hq hL D0 Fs ht hG, ?_⟩
  · rw [hyD]
    exact range_eq_integralClosure_div_pow X om Gt Kt yt ist b rd act hu κ Fs ht hG hr hy
  · intro v hv hv2 hlt
    rw [show (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).q = qq X from hq.symm]
    exact card_residueField_eq_of_valuation_lt_one X om Gt Kt yt rd κ D0 Fs hy hD0 hSS v hv hv2 hlt

end Hzk
end G
end PadicSections
