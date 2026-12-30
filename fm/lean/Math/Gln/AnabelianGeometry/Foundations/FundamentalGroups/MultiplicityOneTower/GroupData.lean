import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B FrattiniFrame

def Link {l n : ℕ} [Fact l.Prime] {I : Type} {C : I → Cv l} {Qm G : Type} [Group Qm] [Group G] [TopologicalSpace G]
    (V : FramedCuspidalLevel C n Qm G) (X : VirtualCurveGroupData l) : Prop :=
  ∃ (ι : X.E ≃ₜ* V.E) (hn : X.n = n), (∀ z, z ∈ X.F ↔ ι z ∈ V.π.ker) ∧ (∀ i, ι (X.c i) = (V.c (Fin.cast hn i) : V.E)) ∧
    (∀ d, X.dQ d % l = 1) ∧ ∀ i S lab Q al ph e, FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e → ∀ y, y ∉ S →
      (∃ W, CurveTraceFormula.lies W y ∧ CurveTraceFormula.keeps ph 1 W) → ∃ d eb, ι (X.dE d) = e ∧ HasFullDatumAt (C i) S lab Q ph y (X.full d) eb ∧
        ∀ g, ι (X.mark d g : X.E) = (al (eb g) : V.E)
def PlaceKeepersDense : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (n : ℕ), 1 ≤ n → ∀ (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (V : FramedCuspidalLevel C n Qm G), Dense {e : V.E | ∃ i S lab Q al ph, FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e ∧
      ∃ y, y ∉ S ∧ ∃ W, CurveTraceFormula.lies W y ∧ CurveTraceFormula.keeps ph 1 W}
def LevelInput : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (n : ℕ), 1 ≤ n → ∀ (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (V : FramedCuspidalLevel C n Qm G), ∃ (X : VirtualCurveGroupData l) (_ : X.DD), Link V X
def LevelOutput : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (n : ℕ), 1 ≤ n → ∀ (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (V : FramedCuspidalLevel C n Qm G), ∀ (X : VirtualCurveGroupData l) (e0 : X.DD), Link V X → vcGOut X e0 → ∃ V₁ : FramedCuspidalLevel C (n + 1) Qm V.E, IsNextLevel V V₁
def LevelInputOfParts : Prop := TowerGroupProLFinitelyGenerated → FrobeniusPowersTranslates → BurnsideFrattiniOrder → CuspExponent₂ → FrobeniusWeightClause → PlaceKeepersDense → FullDatumAtNewPoint → LevelInput
def M1OutOf : Prop := TowerGroupProLFinitelyGenerated → CuspExponent₂ → PlaceKeepersDense → LevelOutput
def LevelStepOfParts : Prop := LevelInput → LevelOutput → LevelStep₂

end MultiplicityOne₂
end G
end PadicSections
