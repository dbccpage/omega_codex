import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ExistenceStatement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

abbrev Wkk (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) : Type := PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ

def IsGeometricModelInclusion (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
    (Gu Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X)) : Prop :=
  ∃ io : ∀ κ, Gu.A κ →ₐ[Wkk X om κ] Gt.A κ, (∀ κ, Function.Injective (io κ)) ∧
    (∀ κ a, io κ ((Gu.D κ).si a) = (Gt.D κ).si (io κ a)) ∧ (∀ κ, io κ (Gu.D κ).y = (Gt.D κ).y) ∧
    (∀ κ i, io κ (Gu.H κ i) = Gt.H κ i) ∧ ∀ κ a, Gt.red κ (io (κ + 1) a) = io κ (Gu.red κ a)

def HasGaloisReductionData (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
    (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
    (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)
    (ist : Idx X.J X.t) (b : ℕ) : Prop :=
  ∃ (rd : ∀ κ, Gt.A κ →+* Kt)
    (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
    (hu : ∀ κ, Idx X.J X.t → (Gt.A κ)ˣ), ∀ κ, 1 ≤ κ →
    (∀ a, rd κ (Gt.red κ a) = rd (κ + 1) a) ∧ rd κ (Gt.D κ).y = yt ∧
    (∀ (w : WittRingOfSource X om) (a : X.k), (w : PadicAlgCl p) = om.om (algebraMap X.k (AlgebraicClosure X.k) a) →
      rd κ (algebraMap (Wkk X om κ) (Gt.A κ) (Ideal.Quotient.mk _ w)) = algebraMap X.k Kt a) ∧
    (∀ a, rd κ a = 0 ↔ a ∈ Ideal.span {algebraMap (Wkk X om κ) (Gt.A κ) (Ideal.Quotient.mk _ (p : WittRingOfSource X om))}) ∧
    Set.range (rd κ) = {z | ∃ o ∈ integralClosure (Algebra.adjoin X.k {yt}) Kt, ∃ m : ℕ,
      z = (o : Kt) / LinearFactorProduct₃ yt Fs ^ m} ∧
    (∀ (i : ℕ) (a : Gt.A κ), (algebraMap (Wkk X om κ) (Gt.A κ) (Ideal.Quotient.mk _ (p : WittRingOfSource X om))) ^ i * a = 0 →
      ∃ c, a = (algebraMap (Wkk X om κ) (Gt.A κ) (Ideal.Quotient.mk _ (p : WittRingOfSource X om))) ^ (κ - i) * c) ∧
    IsUnit (Gt.D κ).y ∧ (Gt.D κ).si (Gt.D κ).y = (Gt.D κ).y ^ qq X ∧
    (∀ a, (Gt.D κ).si a - a ^ qq X ∈
      Ideal.span {algebraMap (Wkk X om κ) (Gt.A κ) (Ideal.Quotient.mk _ (p : WittRingOfSource X om))}) ∧
    (∀ de, act κ de (Gt.D κ).y = (Gt.D κ).y ∧ (∀ a, act κ de ((Gt.D κ).si a) = (Gt.D κ).si (act κ de a)) ∧
      (∀ a, rd κ (act κ de a) = de (rd κ a)) ∧
      ∀ a, Gt.red κ (act (κ + 1) de a) = act κ de (Gt.red κ a)) ∧
    (∀ i, Gt.H κ i = (hu κ i : Gt.A κ) ^ (qq X ^ (κ - 1)) ∧ rd κ (hu κ i) = ht i) ∧
    (hu κ ist : Gt.A κ) = (Gt.D κ).y ^ (p ^ b)


def DigitWordLemma : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K) [NeZero (qq X)], SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → ∀ j : Fin X.J,
  ∀ (ist : Idx X.J X.t), ((∃ i, ist = Sum.inr i) ∨ ∃ j', j' ≠ j ∧ ist = Sum.inl (j', 0)) →
  ∀ (b : ℕ) (y : K) (Fs : Finset X.k) (th : K), X.h ist = y ^ (p ^ b) → IsMonogenicModelData X.k y Fs th →
    X.S ⊆ NonUnitPlacesOfTranslates X.k y Fs →
  ∀ (Kt : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K Kt →
    IsGalois (IntermediateField.adjoin X.k {(algebraMap K Kt y)}) Kt → B.IsFunField X.k Kt →
    (∃ tht : Kt, IsMonogenicModelData X.k (algebraMap K Kt y) Fs tht) →
    (∀ v ∈ NonUnitPlacesOfTranslates X.k (algebraMap K Kt y) Fs, Nat.card (IsLocalRing.ResidueField v) = qq X) →
  ∀ Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
  ∀ Gu Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X),
    Gu.IsGeometricModel → ModelConstruction.TrG om X.h (NonUnitPlacesOfTranslates X.k y Fs) Gu → Gt.IsGeometricModel →
    HasGaloisReductionData X om Gt Kt (algebraMap K Kt y) Fs (fun i => algebraMap K Kt (X.h i)) ist b →
    IsGeometricModelInclusion X om Gu Gt →
  ∀ (W0 : Subring (PadicAlgCl p)) (Mv : Model W0 (p : W0) (SiV X)),
    WRing X om W0 → Mv.IsNonemptyWordModel → TgtV Mv → LetterConditionOnModels Md Mv (Slj X j) j

end Hzk
end G
end PadicSections
