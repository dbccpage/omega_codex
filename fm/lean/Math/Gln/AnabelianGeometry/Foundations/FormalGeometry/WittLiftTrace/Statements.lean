import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.ModelExistence

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfTrS

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel Classical

def WordPow : Prop :=
  ∀ (W : Type) [CommRing W] (p : W) (Sg : Type) (X : Model W p Sg) (κ : ℕ) (u : List Sg) (m : ℕ),
    X.ModelWordOperator κ u ^ m = X.ModelWordOperator κ (List.replicate m u).flatten

def WittElementsIntegral : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (om : TeichmullerMapData k p) (Q : ℕ) (x : PadicAlgCl p),
    x ∈ TeichmullerWittSubring k om Q → ‖x‖ ≤ 1

def FrobPerm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K]
    (om : TeichmullerMapData k p) (S : Set (ValuationSubring K)) (Qm j : ℕ) (b : K),
    ∑ᶠ x ∈ Pts (K := K) k S Qm, om.om (x.2 (resid x.1 b) ^ (Nat.card k ^ j)) =
      ∑ᶠ x ∈ Pts (K := K) k S Qm, om.om (x.2 (resid x.1 b))

def TrPts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K) (Fb : Polynomial (Polynomial k)),
    MDb k y Fs th Fb → ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ (q : ℕ) [NeZero q], q = Nat.card k →
    ∀ (I : Type) [Fintype I] (h : I → K),
    (∀ i, h i ≠ 0 ∧ ∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ NonUnitPlacesOfTranslates k y Fs → v.valuation (h i) = 1) →
    ∀ (hP : I → MvPolynomial (Fin 3) k), (∀ i, MvPolynomial.aeval ![y, (LinearFactorProduct₃ y Fs)⁻¹, th] (hP i) = h i) →
    ∀ hf : Facts om q Fs Fb, ∀ κ, 1 ≤ κ → ∀ w : List (I → Fin q), κ ≤ w.length →
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ hst : ∀ x ∈ LevelAlgebraFiltration om q κ Fs Fb N, (GeoOf om hP hf).toModel.ModelWordOperator κ w x ∈ LevelAlgebraFiltration om q κ Fs Fb N,
    ∀ tt : TeichmullerWittSubring k om q, (Ideal.Quotient.mk _ tt : WittLevelRing om q κ) =
        LinearMap.trace (WittLevelRing om q κ) (LevelAlgebraFiltration om q κ Fs Fb N) (((GeoOf om hP hf).toModel.ModelWordOperator κ w).restrict hst) →
    ‖((q ^ w.length - 1 : ℕ) : PadicAlgCl p) * (tt : PadicAlgCl p) -
      ∑ᶠ x ∈ Pts (K := K) k (NonUnitPlacesOfTranslates k y Fs) (q ^ w.length),
        om.om (x.2 (resid x.1 (∏ i, h i ^ ModelConstruction.xw w i)) ^ (q ^ (κ - 1)))‖ ≤
      ‖(p : PadicAlgCl p) ^ κ‖

end GeoOfTrS
end G
end PadicSections
