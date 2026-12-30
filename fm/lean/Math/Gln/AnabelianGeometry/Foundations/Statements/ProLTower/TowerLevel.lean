import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLTower.GeometricSubgroup
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzFormula.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.DegreeZeroDivisors
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.DivisorExponents

noncomputable section

namespace PadicSections
namespace G
namespace ProLTower

open B HR AffineCurveCorrespondences FermatCoverSystems

section
variable (p l : ℕ) [Fact p.Prime]
def IsTowerLevel₂ (Y : AffineCurveCorrespondences.Cv (K0 p)) (E : IntermediateField (K0 p) (Ω0 p)) : Prop :=
  FiniteDimensional (K0 p) E ∧ E.fixingSubgroup ≤ Y.G ∧ AffineCurveCorrespondences.GeometricProLKernelSet p l Y ⊆ (E.fixingSubgroup : Set (G0 p))
def IsHyperbolicTower (Y : AffineCurveCorrespondences.Cv (K0 p)) : Prop :=
  FiniteDimensional (K0 p) Y.F ∧ Y.S.Finite ∧ ∃ E : IntermediateField (K0 p) (Ω0 p), IsTowerLevel₂ p l Y E ∧ G3l p l E
def Bd (Y : AffineCurveCorrespondences.Cv (K0 p)) (w : ValuationSubring (Ω0 p)) : Prop := w ≠ ⊤ ∧ ¬ AffineCurveCorrespondences.Gd Y.F Y.S w
def Grl (r : ℕ) (E : IntermediateField (K0 p) (Ω0 p)) : Prop := ∃ χ : G0 p → Fin r → ZMod l, ContinuousOn χ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g} ∧
  (∀ g ∈ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g}, ∀ g' ∈ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g}, χ (g * g') = χ g + χ g') ∧
  (∀ g ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l (⟨E, ∅⟩ : AffineCurveCorrespondences.Cv (K0 p)), χ g = 0) ∧ Set.SurjOn χ {g : G0 p | g ∈ E.fixingSubgroup ∧ Ge p g} Set.univ
end

def OpenConstantOrCuspidal : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K], B.IsFunField ka K →
  ∀ (Y : AffineCurveCorrespondences.Cv (K0 p)) (C : Subgroup (HE.GK K × G0 p)), IsHyperbolicTower p l Y → Opc p K (AffineCurveCorrespondences.GeometricProLKernelSet p l Y) C → (∀ q ∈ C, q.2 ∈ Y.G) →
  MarkedLineTower₂.Opb p K (AffineCurveCorrespondences.GeometricProLKernelSet p l Y) C ∨ (∀ q ∈ C, PuncturedLineSections.Geo p q.1 → q.2 ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l Y) ∨
    ∃ w : ValuationSubring (Ω0 p), Bd p Y w ∧ ∀ q ∈ C, ∃ g' : G0 p, (q.1, g') ∈ C ∧ HE.act g' w = w
def C0 : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ Y Z : AffineCurveCorrespondences.Cv (K0 p), FiniteDimensional (K0 p) Y.F → IsTowerLevel₂ p l Y Z.F →
  (∀ w : ValuationSubring (Ω0 p), AffineCurveCorrespondences.Gd Y.F Y.S w → AffineCurveCorrespondences.Gd Z.F Z.S w) → AffineCurveCorrespondences.GeometricProLKernelSet p l Y ⊆ AffineCurveCorrespondences.GeometricProLKernelSet p l Z
def C1 : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ E₀ : IntermediateField (K0 p) (Ω0 p), FiniteDimensional (K0 p) E₀ → G3l p l E₀ →
  ∀ r : ℕ, ∃ i : ℕ, ∀ E : IntermediateField (K0 p) (Ω0 p), FiniteDimensional (K0 p) E → Γs p E ≤ Γs p E₀ →
    G3l p l E ∧ (i ≤ (Γs p E).relIndex (Γs p E₀) → Grl p l r E)
def C3 : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ (E : IntermediateField (K0 p) (Ω0 p)) (n : ℕ) (t : G0 p → ZMod l),
  FiniteDimensional (K0 p) E → TowerRegulators.IsUnramifiedGeometricCharacter₂ p E t → ∃ t' : G0 p → ZMod (l ^ (n + 1)), IsContinuousCharacterOn₂ (Γs p E) t' ∧
    (∀ g ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l (⟨E, ∅⟩ : AffineCurveCorrespondences.Cv (K0 p)), t' g = 0) ∧ ∀ g ∈ Γs p E, ZMod.cast (t' g) = t g
def C2 : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K], B.IsFunField ka K →
  ∀ (Y : AffineCurveCorrespondences.Cv (K0 p)) (C : Subgroup (HE.GK K × G0 p)), IsHyperbolicTower p l Y → Opc p K (AffineCurveCorrespondences.GeometricProLKernelSet p l Y) C → (∀ q ∈ C, q.2 ∈ Y.G) →
  ¬ MarkedLineTower₂.Opb p K (AffineCurveCorrespondences.GeometricProLKernelSet p l Y) C → ∀ E₀ : IntermediateField (K0 p) (Ω0 p), IsTowerLevel₂ p l Y E₀ → G3l p l E₀ →
    ∀ q ∈ C, PuncturedLineSections.Geo p q.1 → q.2 ∈ E₀.fixingSubgroup → q.2 ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l (⟨E₀, ∅⟩ : AffineCurveCorrespondences.Cv (K0 p))
def C4 : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ (Y : AffineCurveCorrespondences.Cv (K0 p)) (z : G0 p), IsHyperbolicTower p l Y → z ∈ Γs p Y.F → z ∉ AffineCurveCorrespondences.GeometricProLKernelSet p l Y →
  (∀ (E : IntermediateField (K0 p) (Ω0 p)) (k : ℕ), IsTowerLevel₂ p l Y E → G3l p l E → z ^ k ∈ E.fixingSubgroup → z ^ k ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l (⟨E, ∅⟩ : AffineCurveCorrespondences.Cv (K0 p))) →
  ∃ w : ValuationSubring (Ω0 p), ∃ i ∈ Y.G, Bd p Y w ∧ HE.InertAt i w ∧ i⁻¹ * z ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l Y
def C5 : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ (Y : AffineCurveCorrespondences.Cv (K0 p)) (w : ValuationSubring (Ω0 p)), IsHyperbolicTower p l Y → Bd p Y w →
  ∃ (Z : AffineCurveCorrespondences.Cv (K0 p)) (a : ℕ), Z.IsAdmissibleCurve p a ∧ Z.G ≤ Y.G ∧ AffineCurveCorrespondences.GeometricProLKernelSet p l Z = AffineCurveCorrespondences.GeometricProLKernelSet p l Y ∧ (∀ u : ValuationSubring (Ω0 p), AffineCurveCorrespondences.Gd Z.F Z.S u ↔ AffineCurveCorrespondences.Gd Y.F Y.S u) ∧
    ∀ h ∈ Y.G, ∀ g ∈ Z.G, h * g * h⁻¹ ∈ Z.G
def C6 : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], l ≠ p → ∀ (Y : AffineCurveCorrespondences.Cv (K0 p)) (w w' : ValuationSubring (Ω0 p)) (i i' : G0 p),
  IsHyperbolicTower p l Y → Bd p Y w → Bd p Y w' → i ∈ Y.G → HE.InertAt i w → HE.InertAt i' w' → i ∉ AffineCurveCorrespondences.GeometricProLKernelSet p l Y →
  (∀ m : ℕ, m ≥ 1 → i ^ m ∉ AffineCurveCorrespondences.GeometricProLKernelSet p l Y) ∧ (i⁻¹ * i' ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l Y → ∃ n ∈ AffineCurveCorrespondences.GeometricProLKernelSet p l Y, HE.act n w = w')
def TowerLevelFirstImplication : Prop := AffineCurveCorrespondences.GeometricFunctionFieldTowerExists → AuxiliaryStatementTwentyEight → AbelianisedLayerKummer.TLs → AbelianisedLayerKummer.LayerIsFunctionField₃ → AbelianisedLayerKummer.LayerHomFreeOfRankTwoGenus → TowerRegulators.HuI → C1
def TowerLevelThirdImplication : Prop := AffineCurveCorrespondences.GeometricFunctionFieldTowerExists → AuxiliaryStatementTwentyEight → AbelianisedLayerKummer.TLs → AbelianisedLayerKummer.LayerIsFunctionField₃ → AbelianisedLayerKummer.LayerHomFreeOfRankTwoGenus → C3
def TowerLevelSecondImplication : Prop := AffineCurveCorrespondences.CoversAndCorrespondences → AffineCurveCorrespondences.FrC → AffineCurveCorrespondences.MoreConstantsStatement → C0 → C1 → GeometricSubgroupStatement → GeometricGroupFinitelyGenerated → GenusAtLeastTwoStatement → C2
def TowerLevelFourthImplication : Prop := AffineCurveCorrespondences.PlacesBasicProperties → AffineCurveCorrespondences.CoversAndCorrespondences → C0 → C1 → C3 → C4
def TowerLevelFifthImplication : Prop := AffineCurveCorrespondences.PlacesBasicProperties → AffineCurveCorrespondences.CoversAndCorrespondences → AffineCurveCorrespondences.MoreConstantsStatement → C0 → C5
def TowerLevelSixthImplication : Prop := AffineCurveCorrespondences.PlacesBasicProperties → AffineCurveCorrespondences.CoversAndCorrespondences → AffineCurveCorrespondences.MoreConstantsStatement → AffineCurveCorrespondences.GeometricFunctionFieldTowerExists → AffineCurveCorrespondences.CorrespondenceConstructions → AffineCurveCorrespondences.KummerCharacterDataExists₂ → AffineCurveCorrespondences.Tm → AffineCurveCorrespondences.ProportionalPlaceExists → AffineCurveCorrespondences.FunctionDivisorLemma → AffineCurveCorrespondences.CuspRamifiedFiniteCharacter → C0 → C5 → C6
def ProLTowerLevelImplication : Prop := AffineCurveCorrespondences.PlacesBasicProperties → AffineCurveCorrespondences.CuspRamifiedFiniteCharacter → C2 → C4 → C5 → C6 → OpenConstantOrCuspidal

end ProLTower
end G
end PadicSections
