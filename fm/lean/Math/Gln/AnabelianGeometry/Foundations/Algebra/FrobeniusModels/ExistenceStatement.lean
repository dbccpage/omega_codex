import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel

noncomputable section

namespace PadicSections
namespace G
namespace ModelConstruction

open KummerReductionSourceData

def xw {I : Type} {q : ℕ} (u : List (I → Fin q)) (i : I) : ℕ :=
  ∑ pos : Fin u.length, ((u.get pos) i).val * q ^ (pos : ℕ)

def TrG {p : ℕ} [Fact p.Prime] {k K : Type} [Field k] [Field K] [Algebra k K] (om : TeichmullerMapData k p)
    {I : Type} [Fintype I] (h : I → K) (S : Set (ValuationSubring K)) {q : ℕ} [NeZero q]
    (G : HzMdG.Geo (TeichmullerWittSubring k om q) (p : TeichmullerWittSubring k om q) I q) : Prop :=
  ∀ κ (u : List (I → Fin q)), κ ≤ u.length → ∀ m, 1 ≤ m →
    ∀ hst : ∀ x ∈ G.toModel.L κ, (G.toModel.ModelWordOperator κ u ^ m) x ∈ G.toModel.L κ,
    ∃ tt : TeichmullerWittSubring k om q, LinearMap.trace _ _ ((G.toModel.ModelWordOperator κ u ^ m).restrict hst) =
        Ideal.Quotient.mk _ tt ∧
      ‖(tt : PadicAlgCl p) + sm (K := K) k om S (q ^ u.length) m (∏ i, h i ^ xw u i)‖ ≤
        ‖(p : PadicAlgCl p) ^ κ‖

def MkG : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K), IsMonogenicModelData k y Fs th →
    ∀ (I : Type) [Fintype I] (h : I → K),
    (∀ i, h i ≠ 0 ∧ ∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ NonUnitPlacesOfTranslates k y Fs → v.valuation (h i) = 1) →
    ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ (q : ℕ) [NeZero q], q = Nat.card k →
    ∃ G : HzMdG.Geo (TeichmullerWittSubring k om q) (p : TeichmullerWittSubring k om q) I q, G.IsGeometricModel ∧ TrG om h (NonUnitPlacesOfTranslates k y Fs) G

def WittQuotientArtinian : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p) (q : ℕ),
    q = Nat.card k → 2 ≤ q ∧ ∀ κ, IsArtinianRing (TruncatedWittModel.PowerQuotientRing (TeichmullerWittSubring k om q) (p : TeichmullerWittSubring k om q) κ)

end ModelConstruction
end G
end PadicSections
