import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.OrderAtPlace
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.SeriesOnCovers
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.SingleLevel

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K))
def KummerOrderProportional (w v : ValuationSubring (HE.Cl K)) (α : ℤ_[l]) : Prop := ∀ f n κ, IsGeometricUnitOnCurve p Y f → Og p Y v f n → (HasKummerOrderAt p l X C w f κ ↔ κ = α * n)
def ProportionalPlaceExists : Prop := ForallCurveCorrespondence fun p l _ _ K _ _ X Y C _ => ∀ w, w ≠ ⊤ → ∃ v α, v ≠ ⊤ ∧ (Gd X.F X.S w → α = 0) ∧ KummerOrderProportional p l X Y C w v α ∧
  ∀ i i' v', HE.InertAt i w → HE.InertAt i' v' → v' ≠ ⊤ → (i, i') ∈ C → i' ∉ GeometricProLKernelSet p l Y → α ≠ 0 ∧ ∀ z ∈ ConstantFieldCompositum₄ p Y, z ∈ v ↔ z ∈ v'
def IndependentModConstants {ρ : ℕ} (g : Fin ρ → HE.Cl K) : Prop := (∀ j, g j ∈ ConstantFieldCompositum₄ p X ∧ g j ≠ 0) ∧ ∀ e : Fin ρ → ℤ, ∏ j, g j ^ e j ∈ HE.kSet (K := K) p → e = 0
def IndependentExpansionExists : Prop := ForallCurveCorrespondence fun p l _ _ K _ _ X Y C _ => ∀ f u, IsGeometricUnitOnCurve p Y f → u ∈ ConstantFieldCompositum₄ p X → u ≠ 0 → ∃ (ρ : ℕ) (g : Fin ρ → HE.Cl K) (κ : Fin ρ → ℤ_[l]) (n : Fin ρ → ℤ),
  IndependentModConstants p X g ∧ u / ∏ j, g j ^ n j ∈ HE.kSet (K := K) p ∧ ∀ e, KummerCharactersAgreeUpToPower p l C e f (∏ j, g j ^ (κ j).appr e) 1
def DivisorsDetectExponents : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (X : Cv K) (ρ : ℕ) (g : Fin ρ → HE.Cl K), FiniteDimensional K X.F → IndependentModConstants p X g → ∃ o : ValuationSubring (HE.Cl K) → Fin ρ → ℤ,
  (∀ w j, w ≠ ⊤ → Og p X w (g j) (o w j)) ∧ ∀ κ : Fin ρ → ℤ_[l], ((∀ w, w ≠ ⊤ → ∑ j, κ j * o w j = 0) → κ = 0) ∧ ∀ T : Finset (ValuationSubring (HE.Cl K)),
    (∀ w ∈ T, w ≠ ⊤) → (∀ w, w ≠ ⊤ → ∑ j, κ j * o w j ≠ 0 → ∃! w', w' ∈ T ∧ ∀ z ∈ ConstantFieldCompositum₄ p X, z ∈ w ↔ z ∈ w') → ∑ w ∈ T, ∑ j, κ j * o w j = 0
def DegreeZeroDivisorReductionOne : Prop := KummerCharacterDataExists₂ → Tm → CuspRamifiedFiniteCharacter → H6 → ProportionalPlaceExists
def DegreeZeroDivisorReductionTwo : Prop := ExistsResidueMapAndLift → MoreConstantsStatement → CorrespondenceConstructions → SUnitBasisAndClassGroupBound → KummerClassOfUnit₂ → IndependentExpansionExists
def FiniteSetOfPlacesExists : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite → ∃ T : Finset (ValuationSubring (HE.Cl K)), (∀ w ∈ T, w ≠ ⊤) ∧
  ∀ w, w ≠ ⊤ → ¬ Gd X.F X.S w → ∃! w', w' ∈ T ∧ ∀ z ∈ ConstantFieldCompositum₄ p X, z ∈ w ↔ z ∈ w'
def ConditionalFiniteSetOfPlacesExists : Prop := Br → FiniteSetOfPlacesExists
def DegreeZeroDivisorFinalReduction : Prop := KummerCharacterDataExists₂ → Tm → H6 → ProportionalPlaceExists → IndependentExpansionExists → DivisorsDetectExponents → E2a

end AffineCurveCorrespondences
end G
end PadicSections
