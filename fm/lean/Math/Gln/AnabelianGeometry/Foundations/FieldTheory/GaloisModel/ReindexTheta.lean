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

theorem coverLevelData_card_eq : (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).q = qq X := hq.symm

theorem coverLevelData_multiplier_eq (hH : ∀ i, Gt.H (κ + 1) i = (hu (κ + 1) i : Gt.A (κ + 1)) ^ (qq X ^ κ))
    (j : Fin (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).t) :
    (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).H j = Gt.H (κ + 1) ((IndexEquivFin X).symm j) := by
  rw [hH]
  show ((hu (κ + 1) ((IndexEquivFin X).symm j) : Gt.A (κ + 1))) ^
    (Nat.card (IsLocalRing.ResidueField (Wkk X om (κ + 1))) ^ κ) = _
  rw [← hq]

theorem coverLevelData_theta_eq_levelThetaOperator (hH : ∀ i, Gt.H (κ + 1) i = (hu (κ + 1) i : Gt.A (κ + 1)) ^ (qq X ^ κ))
    (n0 : ℕ) (x0 : Idx X.J X.t → ℕ) (i : ℕ) (a : Gt.A (κ + 1)) :
    (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).ThetaOperator₂ n0 (fun j => x0 ((IndexEquivFin X).symm j)) i a =
      LevelThetaOperator X om Gt ist κ n0 x0 i a := by
  unfold FrobeniusLevelData.ThetaOperator₂ LevelThetaOperator
  simp only [coverLevelData_multiplier_eq X om Gt Kt yt ist b rd act hu κ hq hL D0 hH]
  haveI : NeZero (Nat.card (IsLocalRing.ResidueField (Wkk X om (κ + 1)))) := ⟨hq ▸ NeZero.ne _⟩
  erw [castFrobeniusData_psi_iterate hq]
  congr 2
  refine Fintype.prod_equiv (IndexEquivFin X).symm _ _ fun j => ?_
  congr 1
  change Function.update (fun j => x0 ((IndexEquivFin X).symm j)) (IndexEquivFin X ist) i j =
    Function.update x0 ist i ((IndexEquivFin X).symm j)
  rw [Function.update_apply, Function.update_apply]
  by_cases hj : j = IndexEquivFin X ist
  · subst hj; simp
  · have : (IndexEquivFin X).symm j ≠ ist := fun h => hj (by rw [← h]; simp)
    rw [if_neg hj, if_neg this]

end Hzk
end G
end PadicSections
