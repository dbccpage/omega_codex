import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def IsGaloisCoverData (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
    (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
    (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)
    (ist : Idx X.J X.t) (b : ℕ) (rd : ∀ κ, Gt.A (κ + 1) →+* Kt)
    (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
    (hu : ∀ κ, Idx X.J X.t → (Gt.A κ)ˣ) : Prop :=
  ∀ κ,
    (∀ a, rd κ (Gt.red (κ + 1) a) = rd (κ + 1) a) ∧ rd κ (Gt.D (κ + 1)).y = yt ∧
    (∀ (w : WittRingOfSource X om) (a : X.k), (w : PadicAlgCl p) = om.om (algebraMap X.k (AlgebraicClosure X.k) a) →
      rd κ (algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1)) (Ideal.Quotient.mk _ w)) = algebraMap X.k Kt a) ∧
    (∀ a, rd κ a = 0 ↔ a ∈ Ideal.span {algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1))
      (Ideal.Quotient.mk _ (p : WittRingOfSource X om))}) ∧
    Set.range (rd κ) = {z | ∃ o ∈ integralClosure (Algebra.adjoin X.k {yt}) Kt, ∃ m : ℕ,
      z = (o : Kt) / LinearFactorProduct₃ yt Fs ^ m} ∧
    (∀ (i : ℕ) (a : Gt.A (κ + 1)), (algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1))
        (Ideal.Quotient.mk _ (p : WittRingOfSource X om))) ^ i * a = 0 →
      ∃ c, a = (algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1))
        (Ideal.Quotient.mk _ (p : WittRingOfSource X om))) ^ (κ + 1 - i) * c) ∧
    IsUnit (Gt.D (κ + 1)).y ∧ (Gt.D (κ + 1)).si (Gt.D (κ + 1)).y = (Gt.D (κ + 1)).y ^ qq X ∧
    (∀ a, (Gt.D (κ + 1)).si a - a ^ qq X ∈
      Ideal.span {algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1)) (Ideal.Quotient.mk _ (p : WittRingOfSource X om))}) ∧
    (∀ de, act (κ + 1) de (Gt.D (κ + 1)).y = (Gt.D (κ + 1)).y ∧
      (∀ a, act (κ + 1) de ((Gt.D (κ + 1)).si a) = (Gt.D (κ + 1)).si (act (κ + 1) de a)) ∧
      (∀ a, rd κ (act (κ + 1) de a) = de (rd κ a)) ∧
      ∀ a, Gt.red κ (act (κ + 1) de a) = act κ de (Gt.red κ a)) ∧
    (∀ i, Gt.H (κ + 1) i = (hu (κ + 1) i : Gt.A (κ + 1)) ^ (qq X ^ κ) ∧ rd κ (hu (κ + 1) i) = ht i) ∧
    (hu (κ + 1) ist : Gt.A (κ + 1)) = (Gt.D (κ + 1)).y ^ (p ^ b)

def ExistsGaloisCoverData (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
    (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
    (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)
    (ist : Idx X.J X.t) (b : ℕ) : Prop :=
  ∃ rd act hu, IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu

end Hzk
end G
end PadicSections
