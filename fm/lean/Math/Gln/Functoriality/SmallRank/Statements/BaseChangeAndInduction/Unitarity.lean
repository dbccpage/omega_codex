import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
def IsobaricUnitarityOverExtension : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (A : Isob K) (J : Type) [Fintype J] (q : J → UnitaryCuspFormPair k),
  (∀ᶠ v in cofinite, ∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w)
    (eulerPolynomial₂ (tens (satI A w) ((satI A w).map (starRingEnd ℂ)))) = ∏ j, (q j).eul v) →
  (∀ᶠ w in cofinite, ‖(satI A w).prod‖ = 1) → AutomorphicTensorProduct.Unit A
def WeakLiftUnitarity : Prop := Cyc fun k k' _ _ _ _ _ _ C => ∀ (A : Isob k) (A' : Isob k'),
  (AutomorphicTensorProduct.Unit A → WBC C.le A A' → AutomorphicTensorProduct.Unit A') ∧ (AutomorphicTensorProduct.Unit A' → IsWeakAutomorphicInduction C.le A' A → AutomorphicTensorProduct.Unit A)
end BaseChangeAndInduction
