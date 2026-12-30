import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CyclicCovers.AddingCusp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FilledCusps.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FiniteFields.FinitenessDuality

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open B HR MultiplicityOne₂ Fin1 FinH Kal

def WitnessTransport : Prop := ∀ (l : ℕ) [Fact l.Prime] (n Q : ℕ) (G E E' : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] (π : E →* G) (π' : E' →* G) (c : Fin n → π.ker) (c' : Fin n → π'.ker)
    (ga : π.ker ≃ₜ* π'.ker) (Ps : E ≃ₜ* E'), MultiplicityOne₂.PreservesCuspGroups π π' c c' ga → (∀ x : π.ker, (Ps x : E') = ga x) → ∀ (C : Cv l)
    (lab : Fin n → HPlace C.k C.L) al ph (e : E), MultiplicityOne₂.FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e → ∀ f ∈ π'.ker,
  ∃ al', MultiplicityOne₂.FrobeniusMarkingWitness π' c' C (Set.range lab) lab Q al' ph (f * Ps e * f⁻¹)
def WitnessesCurveMap : Prop := ∀ (l : ℕ) [Fact l.Prime] (n Q : ℕ) (G E : Type) [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* G)
    (c : Fin n → π.ker) (C C' : Cv l) (lab : Fin n → HPlace C.k C.L) (lab' : Fin n → HPlace C'.k C'.L) al al' ph ph' (e : E),
  MultiplicityOne₂.FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph e → MultiplicityOne₂.FrobeniusMarkingWitness π c C' (Set.range lab') lab' Q al' ph' e →
  ∀ (y : HPlace C.k C.L) (y' : HPlace C'.k C'.L) W W', y ∉ Set.range lab → y' ∉ Set.range lab' → CurveTraceFormula.lies W y → CurveTraceFormula.lies W' y' →
    CurveTraceFormula.keeps ph 1 W → CurveTraceFormula.keeps ph' 1 W' → ∃ (th : C.L ≃+* C'.L) (si : C.k ≃+* C'.k),
    (∀ a : C.k, th (algebraMap _ _ a) = algebraMap _ _ (si a)) ∧ (∀ (i : Fin n) (x : C.L), th x ∈ (lab' i).1 ↔ x ∈ (lab i).1) ∧
    (∀ x : C.L, th x ∈ y'.1 ↔ x ∈ y.1) ∧
    ∀ a b : C.L, ph (algebraMap _ _ a) = algebraMap _ _ b → ph' (algebraMap _ _ (th a)) = algebraMap _ _ (th b)
def MarkedMapExtendsToTowers : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (C C' : Cv l) (lab : Fin n → HPlace C.k C.L) (lab' : Fin n → HPlace C'.k C'.L)
    (th : C.L ≃+* C'.L) (si : C.k ≃+* C'.k), (∀ a : C.k, th (algebraMap _ _ a) = algebraMap _ _ (si a)) →
  (∀ (i : Fin n) (x : C.L), th x ∈ (lab' i).1 ↔ x ∈ (lab i).1) →
    ∃ Th : twT C.k C.L C.A l (Set.range lab) ≃+* twT C'.k C'.L C'.A l (Set.range lab'), ∀ y : C.L, Th (algebraMap _ _ y) = algebraMap _ _ (th y)
def MpOf : Prop := TowerIsoOfFixedPlaces → FrattiniRigidityAnyCusps → WitnessesCurveMap
def StepOf2 : Prop := UnramifiedSectionTheorem → FilledCuspSectionWitnessDescent → WitnessTransport → WitnessesCurveMap → MarkedMapExtendsToTowers → HermiteFrobeniusOpenSubgroup → GenusOneMatchingNumberField → TowerMapIsMatch →
  (∀ n, 1 ≤ n → MatchedEverywhereOfDegreeOne n) → AddingOneCusp


end OuterAction₂
end G
end PadicSections
