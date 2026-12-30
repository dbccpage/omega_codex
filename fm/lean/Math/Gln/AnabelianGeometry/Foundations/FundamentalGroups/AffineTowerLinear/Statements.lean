import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.SourceModel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.TensorProductModules

noncomputable section

namespace PadicSections
namespace G
namespace AddL

open Polynomial

def MonomialFormHypotheses (p : ℕ) [Fact p.Prime] {k0 : Type} [Field k0] [Finite k0] {n : ℕ} (a : Fin n → k0)
    (b : Fin n → Option k0) {K : Type} [Field K] [Algebra k0 K] (y : K) (Fs : Finset k0) (th : K)
    (h : Fin n → K) (s : ℕ) : Prop :=
  Good a b ∧ B.IsFunField k0 K ∧ KummerReductionSourceData.IsMonogenicModelData k0 y Fs th ∧ IsGalois (IntermediateField.adjoin k0 {y}) K ∧
  (∀ i, h i ≠ 0 ∧ ∀ v ∈ KummerReductionSourceData.PlacesOverSubfield (K := K) k0, v ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 y Fs → v.valuation (h i) = 1) ∧
  (∀ i0 : Fin n, i0.val = 0 → h i0 = y ^ (p ^ s)) ∧
  (∀ i0 i1 : Fin n, i0.val = 0 → i1.val = 1 → IndepK k0 (h i0) (h i1)) ∧
  ∀ om : KummerReductionSourceData.TeichmullerMapData k0 p, TeichmullerSourceHypothesis a b h y Fs om

end AddL

open AddL Polynomial

def MonomialFormOfHypotheses : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k0 : Type) [Field k0] [Finite k0] [CharP k0 p] (n : ℕ) (a : Fin n → k0)
    (b : Fin n → Option k0) (K : Type) [Field K] [Algebra k0 K] (y : K) (Fs : Finset k0) (th : K)
    (h : Fin n → K) (s : ℕ), MonomialFormHypotheses p a b y Fs th h s → ValOut a b h

def WeakConditionOfBirational : Prop :=
  ∀ (p : ℕ) (k0 : Type) [Field k0] [Finite k0] [CharP k0 p] (n : ℕ) (a : Fin n → k0) (b : Fin n → Option k0),
    Good a b → ∀ DV : PsiSemilinearData.Dat (RatFunc k0) (Nat.card k0), IsRatFuncFrobeniusDecomposition DV →
  ∀ (tv : Letter₂ n (Nat.card k0) → (TargetSpan b ≃ₗ[k0] TargetSpan b)) (S : Subgroup (TargetSpan b ≃ₗ[k0] TargetSpan b)), GoodT DV a b tv S →
  ∀ (K : Type) [Field K] [Algebra k0 K], B.IsFunField k0 K →
  ∀ (DU : PsiSemilinearData.Dat K (Nat.card k0)) (y : K), IsFrobeniusDecompositionBy DU y → IsGalois (IntermediateField.adjoin k0 {y}) K →
  ∀ h : Fin n → K, (∀ i, h i ≠ 0) → ∀ s : ℕ, (∀ i0 : Fin n, i0.val = 0 → h i0 = y ^ (p ^ s)) →
  ∀ (th : K) (A1 : Subalgebra k0 K) (Hg : Type) [Group Hg] (rV : Hg →* (TargetSpan b ≃ₗ[k0] TargetSpan b))
    (Ag : Hg → List (Letter₂ n (Nat.card k0)) → Prop) (w : List (Letter₂ n (Nat.card k0))) (E : Submodule k0 K)
    (rE : Hg →* (E ≃ₗ[k0] E)), RepresentsWords Hg rV Ag tv w → LevelOneCondition DU h y th A1 w E Hg Ag rE → Bir a b h →
    (∀ g, ∀ x ∈ Epl DU h y th E, rE g x ∈ Epl DU h y th E) ∧ ∀ m, WkT m S rE rV (Epl DU h y th E)

def IntegralOverLocalizedLaurent : Prop :=
  ∀ (p : ℕ) (k0 : Type) [Field k0] [Finite k0] [CharP k0 p] (n : ℕ) (a : Fin n → k0) (b : Fin n → Option k0),
    Pts a b → ∀ (K : Type) [Field K] [Algebra k0 K], B.IsFunField k0 K → ∀ (y : K) (Fs : Finset k0) (th : K),
    KummerReductionSourceData.IsMonogenicModelData k0 y Fs th → ∀ h : Fin n → K,
    (∀ i, h i ≠ 0 ∧ ∀ v ∈ KummerReductionSourceData.PlacesOverSubfield (K := K) k0, v ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 y Fs → v.valuation (h i) = 1) →
    ∀ s : ℕ, (∀ i0 : Fin n, i0.val = 0 → h i0 = y ^ (p ^ s)) →
    ∃ f : Fin n → k0[X], (∀ j, f j ≠ 0) ∧
      ∀ t ∈ Algebra.adjoin k0 (Set.range (fun i => algebraMap K (RatFunc K) (h i)) ∪
          Set.range (fun i => (algebraMap K (RatFunc K) (h i))⁻¹) ∪
          {algebraMap K (RatFunc K) y, (algebraMap K (RatFunc K) y)⁻¹, algebraMap K (RatFunc K) th} ∪
          Set.range (io K a b) ∪ Set.range (fun i => (io K a b i)⁻¹)),
        IsIntegral (Algebra.adjoin k0 (Set.range (ScaledGenerator a b h) ∪ Set.range (fun i => (ScaledGenerator a b h i)⁻¹) ∪
          {(∏ j, aeval (ScaledGenerator a b h j) (f j))⁻¹})) t

def MonomialFormOfNotBirational : Prop :=
  ∀ (k0 : Type) [Field k0] [Finite k0] (n : ℕ) (a : Fin n → k0) (b : Fin n → Option k0), Pts a b →
  ∀ (K : Type) [Field K] [Algebra k0 K], B.IsFunField k0 K → ∀ h : Fin n → K, (∀ i, h i ≠ 0) →
    (∀ i0 i1 : Fin n, i0.val = 0 → i1.val = 1 → IndepK k0 (h i0) (h i1)) → ¬ Bir a b h → ValOut a b h

end G
end PadicSections
