import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.ReindexTheta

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

theorem coverLevelData_thetaFixedPoints_eq (hH : ∀ i, Gt.H (κ + 1) i = (hu (κ + 1) i : Gt.A (κ + 1)) ^ (qq X ^ κ))
    (n0 : ℕ) (x0 : Idx X.J X.t → ℕ) :
    (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).LevelThetaFixedPoints n0 (fun j => x0 ((IndexEquivFin X).symm j)) = ThetaFixedPoints X om Gt ist κ n0 x0 := by
  ext et
  show (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).ThetaOperator₂ n0 (fun j => x0 ((IndexEquivFin X).symm j))
    (x0 ((IndexEquivFin X).symm (IndexEquivFin X ist))) et = et ↔ LevelThetaOperator X om Gt ist κ n0 x0 (x0 ist) et = et
  rw [Equiv.symm_apply_apply]
  exact Iff.of_eq (congrArg (· = et) (coverLevelData_theta_eq_levelThetaOperator X om Gt Kt yt ist b rd act hu κ hq hL D0 hH n0 x0 (x0 ist) et))

theorem coverLevelData_wordOperator_eq_reindex (hH : ∀ i, Gt.H (κ + 1) i = (hu (κ + 1) i : Gt.A (κ + 1)) ^ (qq X ^ κ))
    (u : List (Fin (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).t → ℕ)) (a : Gt.A (κ + 1)) :
    PsiSemilinearData.PsiWordAction (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Dt (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).H u a =
      TwI X om Gt κ (u.map (fun d i => d (IndexEquivFin X i))) a := by
  haveI : NeZero (Nat.card (IsLocalRing.ResidueField (Wkk X om (κ + 1)))) := ⟨hq ▸ NeZero.ne _⟩
  induction u generalizing a with
  | nil => rfl
  | cons d u ih =>
    show PsiSemilinearData.PsiWordAction (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Dt (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).H u (PsiSemilinearData.T (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).Dt (CoverLevelData X om Gt Kt yt ist b rd act hu κ hq hL D0).H d a) =
      TwI X om Gt κ (u.map (fun d i => d (IndexEquivFin X i)))
        (PsiSemilinearData.psi (Gt.D (κ + 1)) ((∏ j, Gt.H (κ + 1) j ^ (d (IndexEquivFin X j))) * a))
    refine (ih _).trans ?_
    congr 1
    unfold PsiSemilinearData.T
    erw [psi_castFrobeniusData hq]
    congr 2
    refine Fintype.prod_equiv (IndexEquivFin X).symm _ _ fun j => ?_
    refine (congrArg (· ^ d j) (coverLevelData_multiplier_eq X om Gt Kt yt ist b rd act hu κ hq hL D0 hH j)).trans ?_
    show Gt.H (κ + 1) ((IndexEquivFin X).symm j) ^ d j = Gt.H (κ + 1) ((IndexEquivFin X).symm j) ^ d (IndexEquivFin X ((IndexEquivFin X).symm j))
    rw [Equiv.apply_symm_apply]

end Hzk
end G
end PadicSections
