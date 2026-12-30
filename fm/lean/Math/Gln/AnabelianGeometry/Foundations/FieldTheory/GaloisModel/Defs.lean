import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisModel.DataTransport

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K))

def IndexEquivFin : Idx X.J X.t ≃ Fin (Fintype.card (Idx X.J X.t)) := Fintype.equivFin _

def CoverLevelData (yt : Kt) (ist : Idx X.J X.t) (b : ℕ) (rd : ∀ κ, Gt.A (κ + 1) →+* Kt)
    (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
    (hu : ∀ κ, Idx X.J X.t → (Gt.A κ)ˣ) (κ : ℕ) [IsLocalRing (Wkk X om (κ + 1))]
    [Algebra (IsLocalRing.ResidueField (Wkk X om (κ + 1))) Kt]
    (hq : qq X = Nat.card (IsLocalRing.ResidueField (Wkk X om (κ + 1))))
    (hL : ((IntermediateField.adjoin (IsLocalRing.ResidueField (Wkk X om (κ + 1)))
      {rd κ (Gt.D (κ + 1)).y} : IntermediateField _ Kt) : Set Kt) =
      (IntermediateField.adjoin X.k {yt} : IntermediateField X.k Kt))
    (D0 : Polynomial (Wkk X om (κ + 1))) : FrobeniusLevelData where
  Wk := Wkk X om (κ + 1)
  nz := ⟨by rw [← hq]; exact NeZero.ne _⟩
  pk := Ideal.Quotient.mk _ (p : WittRingOfSource X om)
  κ := κ + 1
  p := p
  b := b
  A := Gt.A (κ + 1)
  Dt := CastFrobeniusData hq (Gt.D (κ + 1))
  K := Kt
  red := rd κ
  D0 := D0
  act := (act (κ + 1)).comp (GaloisEquivOfCarrierEq _ _ hL).toMonoidHom
  t := Fintype.card (Idx X.J X.t)
  h := fun i => hu (κ + 1) ((IndexEquivFin X).symm i)
  ist := IndexEquivFin X ist

end Hzk
end G
end PadicSections
