import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.RankOneIdempotent

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open KummerReductionSourceData HE DigitBackgroundSet

def HasSourceDigitLetters {K : Type} [Field K] {X : Src K} (u : List (LetterTuple X)) (l : List (Idx X.J X.t → ℕ)) : Prop :=
  u.map (fun a idx => (a idx).val) = l

def uW {K : Type} [Field K] (X : Src K) (n : ℕ) (d : ℕ → Fin 3 → ℕ) : List (Idx X.J X.t → ℕ) :=
  (List.range n).map (uL X n d)

def HSrcTw : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
    ∀ om : TeichmullerMapData X.k p,
    ∀ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
    ∀ (n : ℕ) (d : ℕ → Fin 3 → ℕ), 1 ≤ n → (∀ x w, d x w < qq X) →
    ∀ κ, κ ≤ n → ∀ u : List (LetterTuple X), HasSourceDigitLetters u (uW X n d) → ∀ m', 1 ≤ m' →
    ∀ hst : ∀ x ∈ Md.L κ, (Md.ModelWordOperator κ u ^ m') x ∈ Md.L κ,
    ∃ tt : WittRingOfSource X om, LinearMap.trace _ _ ((Md.ModelWordOperator κ u ^ m').restrict hst) = Ideal.Quotient.mk _ tt ∧
      ‖- sm (K := K) X.k om X.S (qq X ^ n) m' (ba X n (aOf X n d))
          - om.om (algebraMap X.k (AlgebraicClosure X.k) (∏ w, X.cw w ^ (aOf X n d w).val)) ^ m' *
            (tt : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖

def HSrcMat : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X → Far X → Ind X →
    ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om →
    ∀ Md : TruncatedWittModel.Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X), Md.IsNonemptyWordModel → TraceFormulaOnWittModel X om X.S Md →
    ∀ (W0 : Subring (PadicAlgCl p)) (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)),
      WRing X om W0 → Mv.IsNonemptyWordModel → TrV X om W0 Mv → TgtV Mv → (∀ j, LetterConditionOnModels Md Mv (Slj X j) j) →
    ∃ C R c0 : ℕ, ∀ m, C < m → ∃ K1 : ℕ, ∀ ka, K1 ≤ ka →
    ∃ (wep : List (Idx X.J X.t → ℕ)) (wj : Fin X.J → List (Idx X.J X.t → ℕ)),
      wep ≠ [] ∧ (∀ j, wj j ≠ []) ∧
      (∀ l ∈ wep, ∀ idx, l idx < qq X) ∧ (∀ j, ∀ l ∈ wj j, ∀ idx, l idx < qq X) ∧
      (∀ j, ∀ l ∈ wj j, ∀ j', j' ≠ j → InBackground (qq X) (DigitBackgroundSet.prj j' l)) ∧
      (∀ j, ActsAsScaledRankOneIdempotent Mv ka c0 wep j) ∧
      (∀ j, DigitWordLettersInG X ((wj j).map (DigitBackgroundSet.prj j))) ∧ (∀ j, IdemAt Mv ka ((wj j).map (DigitBackgroundSet.prj j))) ∧
      ∀ f1 ga0 : List (Fin 3 → ℕ), (∀ l ∈ f1, ∀ w, l w < qq X) → (∀ l ∈ ga0, ∀ w, l w < qq X) →
        DigitWordLettersInG X ga0 → IsRankOneIdempotentWord Mv ka f1 → TgtBlk Mv ka m f1 (ga0 ++ f1) (fun j => (wj j).map (DigitBackgroundSet.prj j)) →
      ∀ n₀, ka ≤ n₀ → ∀ (N i : ℕ) (d : ℕ → Fin 3 → ℕ) (ta : ℕ) (c : Fin X.J → ℕ), 1 ≤ N →
        IsWordPattern X wep wj f1 (ga0 ++ f1) n₀ N i d ta c →
        ∃ (s : ℕ) (b : Fin s → PadicAlgCl p), s ≤ R ∧ (∀ i, ‖b i‖ ≤ 1) ∧
          (∀ i, ‖(p : PadicAlgCl p) ^ C‖ ≤ ‖b i‖) ∧
          ∀ m', 1 ≤ m' → ∀ u : List (LetterTuple X), HasSourceDigitLetters u (uW X i.factorial d) →
          ∀ hst : ∀ x ∈ Md.L ka, (Md.ModelWordOperator ka u ^ m') x ∈ Md.L ka,
          ∃ tt : WittRingOfSource X om, LinearMap.trace _ _ ((Md.ModelWordOperator ka u ^ m').restrict hst) = Ideal.Quotient.mk _ tt ∧
            ‖(tt : PadicAlgCl p) - NewtonIdentityPowerSums.ps b m'‖ ≤ ‖(p : PadicAlgCl p) ^ ka‖

end WordOperatorStatements
end G
end PadicSections
