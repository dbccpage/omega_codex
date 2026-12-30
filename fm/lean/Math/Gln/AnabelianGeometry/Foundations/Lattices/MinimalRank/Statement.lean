import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.SourceStatements
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.CompletenessStatement
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EndomorphismFamilies

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

def IsMinimalRank (Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X))
    (e ep : SourceLatticeEndFamily Md) (ev : TargetLatticeEndFamily X Mv) (n : ℕ)
    (b : ∀ κ, Module.Basis (Fin n) (TruncatedWittModel.PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ) (LinearMap.range (e κ)))
    (rh : ℕ) : Prop :=
  (∀ κ i, Md.ps κ ((b (κ + 1) i : Md.L (κ + 1)) : Md.A (κ + 1)) = ((b κ i : Md.L κ) : Md.A κ)) ∧
  (∃ R : Matrix (Fin n) (Fin n) (WittRingOfSource X om),
    (∀ κ, LinearMap.toMatrix (b κ) (b κ) (IdempotentCornerMaps.cornerMap Md κ (e κ) (ep κ) (e κ)) =
      R.map (Ideal.Quotient.mk _)) ∧
    (R.map (fun x : WittRingOfSource X om => (x : PadicAlgCl p))).rank = rh) ∧
  ∀ (g : SourceLatticeEndFamily Md) (gv : TargetLatticeEndFamily X Mv), FFm Md Mv Set.univ g gv →
    (∀ j, ∃ κ c, c < κ ∧ MuLe Mv ev gv j κ c) →
    ∀ R : Matrix (Fin n) (Fin n) (WittRingOfSource X om),
      (∀ κ, LinearMap.toMatrix (b κ) (b κ) (IdempotentCornerMaps.cornerMap Md κ (e κ) (g κ) (e κ)) =
        R.map (Ideal.Quotient.mk _)) →
      rh ≤ (R.map (fun x : WittRingOfSource X om => (x : PadicAlgCl p))).rank

def MinimalRankBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel →
    ∀ (c0 : ℕ) (e ep : SourceLatticeEndFamily Md) (ev exponentialPolynomialValue : TargetLatticeEndFamily X Mv), MinData Md Mv e ep ev exponentialPolynomialValue c0 →
    ∀ (n : ℕ) (b : ∀ κ, Module.Basis (Fin n) (TruncatedWittModel.PowerQuotientRing (WittRingOfSource X om) (p : WittRingOfSource X om) κ)
      (LinearMap.range (e κ))) (rh : ℕ), IsMinimalRank Md Mv e ep ev n b rh →
    ∀ c', ∃ C, c' ≤ C ∧ MinBound Md Mv e ep ev exponentialPolynomialValue rh C c'

end WordOperatorStatements
end G
end PadicSections
