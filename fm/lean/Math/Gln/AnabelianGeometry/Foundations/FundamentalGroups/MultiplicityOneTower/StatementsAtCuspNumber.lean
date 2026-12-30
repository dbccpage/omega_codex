import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.GroupData
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace MultiplicityOne₂
open B FrattiniFrame

def TowerGroupProLAnyCusps : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (C : Cv l) (S : Set (HPlace C.k C.L)), twHypS S → CgProL l (towerGaloisGroup₂ C.k C.L C.A l S) ∧ IsTopologicallyFG₃ (towerGaloisGroup₂ C.k C.L C.A l S) ∧
    (∀ m, IsOpen (FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m : Set (towerGaloisGroup₂ C.k C.L C.A l S))) ∧ (⨅ m, FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ C.k C.L C.A l S) l m) = ⊥ ∧
    ∀ z : towerGaloisGroup₂ C.k C.L C.A l S, (∀ y, z * y = y * z) → z = 1

def WitnessOneModPrimeAt (n : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (V : FramedCuspidalLevel C n Qm G),
    ∀ i S lab Q al ph e, FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e → Q % l = 1

def PlaceKeepersDenseAt (n : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (V : FramedCuspidalLevel C n Qm G), Dense {e : V.E | ∃ i S lab Q al ph, FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e ∧
      ∃ y, y ∉ S ∧ ∃ W, CurveTraceFormula.lies W y ∧ CurveTraceFormula.keeps ph 1 W}

def LevelInputAt (n : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (V : FramedCuspidalLevel C n Qm G),
    (∀ i S lab Q al ph e, FrobeniusMarkingWitness V.π V.c (C i) S lab Q al ph e → Q % l = 1) → ∃ (X : VirtualCurveGroupData l) (_ : X.DD), Link V X

def M1OutAt (n : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (I : Type) (C : I → Cv l) (Qm : Type) [Group Qm] (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (V : FramedCuspidalLevel C n Qm G), ∀ (X : VirtualCurveGroupData l) (e0 : X.DD), Link V X → vcGOut X e0 → ∃ V₁ : FramedCuspidalLevel C (n + 1) Qm V.E, IsNextLevel V V₁

def LevelInputAtOfParts (n : ℕ) : Prop := TowerGroupProLAnyCusps → FrobeniusPowersTranslates → BurnsideFrattiniOrder → CuspExponent₂ → FrobeniusWeightClause → PlaceKeepersDenseAt n → FullDatumAtNewPoint → LevelInputAt n
def M1OutAtOf (n : ℕ) : Prop := TowerGroupProLAnyCusps → CuspExponent₂ → PlaceKeepersDenseAt n → M1OutAt n
def PlaceKeepersDenseAtOfParts (n : ℕ) : Prop := ChebotarevOnCurve → FrobeniusPowersTranslates → PlaceKeepersDenseAt n
def LevelStepAtOfParts (n : ℕ) : Prop := WitnessOneModPrimeAt n → LevelInputAt n → M1OutAt n → LevelStepAt n

end MultiplicityOne₂
end G
end PadicSections
