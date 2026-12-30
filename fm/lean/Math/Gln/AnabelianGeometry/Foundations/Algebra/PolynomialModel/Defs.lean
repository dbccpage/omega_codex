import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def W0 (X : Src K) (om : TeichmullerMapData X.k p) : Subring (PadicAlgCl p) :=
  Subring.closure ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪
    {om.om (algebraMap X.k (AlgebraicClosure X.k) X.c)})

theorem teichmullerMap_c_mem_W0 (X : Src K) (om : TeichmullerMapData X.k p) :
    om.om (algebraMap X.k (AlgebraicClosure X.k) X.c) ∈ W0 X om :=
  Subring.subset_closure (Or.inr rfl)

def cT (X : Src K) (om : TeichmullerMapData X.k p) : W0 X om := ⟨_, teichmullerMap_c_mem_W0 X om⟩

abbrev BaseWittLevelRing (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) : Type :=
  TruncatedWittModel.PowerQuotientRing (W0 X om) (p : W0 X om) κ

def cK (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) : BaseWittLevelRing X om κ := Ideal.Quotient.mk _ (cT X om)

def ThreePointPowerPolynomial (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (d : SiV X) : (BaseWittLevelRing X om κ)[X] :=
  (Polynomial.X ^ (d 0).val * (Polynomial.X - 1) ^ (d 1).val * (Polynomial.X - C (cK X om κ)) ^ (d 2).val) ^ (qq X ^ (κ - 1))

def positiveFieldSize (X : Src K) : ℕ := max (qq X) 1

theorem positiveFieldSize_ne_zero (X : Src K) : positiveFieldSize X ≠ 0 := by unfold positiveFieldSize; omega

def TVk (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) (d : SiV X) :
    Module.End (BaseWittLevelRing X om κ) (BaseWittLevelRing X om κ)[X] where
  toFun P := contract (positiveFieldSize X) (ThreePointPowerPolynomial X om κ d * P)
  map_add' P Q := by
    ext n
    simp [Polynomial.coeff_contract (positiveFieldSize_ne_zero X), mul_add]
  map_smul' a P := by
    ext n
    simp [Polynomial.coeff_contract (positiveFieldSize_ne_zero X)]


def psiLevelDescent (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) : (BaseWittLevelRing X om (κ + 1))[X] →+ (BaseWittLevelRing X om κ)[X] where
  toFun P := (contract (positiveFieldSize X) P).map (TruncatedWittModel.red (W0 X om) (p : W0 X om) κ)
  map_zero' := by ext n; simp [Polynomial.coeff_contract (positiveFieldSize_ne_zero X)]
  map_add' P Q := by ext n; simp [Polynomial.coeff_contract (positiveFieldSize_ne_zero X)]

def TargetPolynomialModel (X : Src K) (om : TeichmullerMapData X.k p) : TruncatedWittModel.Model (W0 X om) (p : W0 X om) (SiV X) where
  A κ := (BaseWittLevelRing X om κ)[X]
  T d κ := TVk X om κ d
  L κ := Polynomial.degreeLT (BaseWittLevelRing X om κ) (3 * qq X ^ (κ - 1) + 1)
  ps κ := psiLevelDescent X om κ

def BaseWittRingLocal : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → WRing X om (W0 X om)

def TgtAx2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → (TargetPolynomialModel X om).IsNonemptyWordModel

def TgtTr : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → TrV X om (W0 X om) (TargetPolynomialModel X om)

def TgtFacts : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → TgtV (TargetPolynomialModel X om)

theorem tgtEx_of (hW : BaseWittRingLocal) (hA : TgtAx2) (hT : TgtTr) (hF : TgtFacts) : TgtEx := by
  intro p _ K _ X hX om hom
  exact ⟨W0 X om, TargetPolynomialModel X om, hW p K X hX om hom, hA p K X hX om hom, hT p K X hX om hom,
    hF p K X hX om hom⟩

end Hzk
end G
end PadicSections
