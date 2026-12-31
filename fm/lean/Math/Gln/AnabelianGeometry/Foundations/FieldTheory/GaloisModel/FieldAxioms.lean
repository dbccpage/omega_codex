import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.Defs
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.IntermediateFieldEquiv
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.CuspPolynomial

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

include hL in
theorem finiteDimensional_and_isGalois_adjoin_reduction [FiniteDimensional (IntermediateField.adjoin X.k {yt}) Kt]
    [IsGalois (IntermediateField.adjoin X.k {yt}) Kt] :
    FiniteDimensional (IntermediateField.adjoin (IsLocalRing.ResidueField (Wkk X om (κ + 1))) {rd κ (Gt.D (κ + 1)).y}) Kt ∧ IsGalois (IntermediateField.adjoin (IsLocalRing.ResidueField (Wkk X om (κ + 1))) {rd κ (Gt.D (κ + 1)).y}) Kt :=
  finiteDimensional_and_isGalois_of_carrier_eq (E := Kt) _ (IntermediateField.adjoin X.k {yt}) hL

theorem isFunField_residueField₂ (hr : Set.range (algebraMap (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt) =
      Set.range (algebraMap X.k Kt)) (hfun : B.IsFunField X.k Kt) : B.IsFunField (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt :=
  isFunField_of_range_eq hr hfun

theorem coverLevelData_yD_eq_Ey (hy : rd κ (Gt.D (κ + 1)).y = yt)
    (hD0 : rd κ ((D0.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y) =
      ∏ a ∈ Fs, (yt - algebraMap X.k Kt a)) : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).yD = LinearFactorProduct₃ yt Fs := by
  show rd κ (Gt.D (κ + 1)).y * rd κ ((D0.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y) = _
  rw [hy, hD0]; rfl

theorem range_eq_integralClosure_div_pow (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu)
    (hr : Set.range (algebraMap (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt) =
      Set.range (algebraMap X.k Kt)) (hy : rd κ (Gt.D (κ + 1)).y = yt)
 :
    Set.range (rd κ) = {z | ∃ o ∈ integralClosure (Algebra.adjoin
      (IsLocalRing.ResidueField (Wkk X om (κ + 1))) {rd κ (Gt.D (κ + 1)).y}) Kt, ∃ m : ℕ, z = (o : Kt) / LinearFactorProduct₃ yt Fs ^ m} := by
  rw [(hG κ).2.2.2.2.1, hy]
  ext z
  simp only [Set.mem_ofPred_eq]
  have hS := algebra_adjoin_coe_eq_of_range_eq hr {yt}
  constructor
  · rintro ⟨o, ho, m, rfl⟩
    exact ⟨o, (mem_integralClosure_iff_of_coe_eq _ _ hS.symm o).mp ho, m, rfl⟩
  · rintro ⟨o, ho, m, rfl⟩
    exact ⟨o, (mem_integralClosure_iff_of_coe_eq _ _ hS o).mp ho, m, rfl⟩

theorem card_residueField_eq_of_valuation_lt_one [Finite X.k] (hy : rd κ (Gt.D (κ + 1)).y = yt)
    (hD0 : rd κ ((D0.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y) =
      ∏ a ∈ Fs, (yt - algebraMap X.k Kt a))
    (hSS : ∀ v ∈ NonUnitPlacesOfTranslates X.k yt Fs, Nat.card (IsLocalRing.ResidueField v) = qq X) :
    ∀ v : ValuationSubring Kt, v ≠ ⊤ → rd κ (Gt.D (κ + 1)).y ∈ v →
      v.valuation (rd κ ((D0.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y)) < 1 →
      Nat.card (IsLocalRing.ResidueField v) = qq X := by
  intro v hv _ hlt
  apply hSS
  apply mem_cuspPlaces_of_valuation_prod_lt_one X.k yt Fs v hv
  rw [← hD0]
  exact hlt

end Hzk
end G
end PadicSections
