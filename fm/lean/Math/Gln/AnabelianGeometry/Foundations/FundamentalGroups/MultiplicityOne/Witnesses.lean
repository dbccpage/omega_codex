import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.Statement

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B HR MultiplicityOne₂

def MultiplicityOne₂.HasWt {n : ℕ} {G E : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (l : ℕ) (π : E →* G)
    (c : Fin n → π.ker) (rg : Prop) (g : G) : Prop :=
  ∃ (C : Cv l) (S : Set (HPlace C.k C.L)) (lab : Fin n → HPlace C.k C.L) (Q : ℕ) (al : _) (ph : _) (e : E),
    π e = g ∧ FrobeniusMarkingWitness π c C S lab Q al ph e ∧ (rg → Rig C lab)
def GenusZeroRigidWitness : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K] (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)), u ≠ ⊤ →
    (l : GenusZeroSpecialisation.ClosureResidueField u) ≠ 0 → Fin0.FrAt l π c u → ∃ g, HE.FrobAt g u ∧ HasWt l π c True g
def NumberFieldWitnessInstance : Prop :=
  ∀ (l n : ℕ), l.Prime → 3 ≤ n → ∀ (K : Type) [Field K] [NumberField K], ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E)
    (_ : TotallyDisconnectedSpace E) (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)),
    Continuous π ∧ Function.Surjective π ∧ S₀.Finite ∧ InertiaInnerOutside π S₀ ∧
    ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ → ∃ g, HE.FrobAt g u ∧ HasWt l π c True g
def FunctionFieldDenseWitnesses : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    IsFunField ka K → ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker)
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L) al mA,
    CurveSolutionUniqueness.IsMarkedCurveSolution l g π c L A S al mA → Dense {h | HasWt l π c False h}
def FrobeniusClosureInstance : Prop :=
  ∀ (l n : ℕ), l.Prime → ∀ (C : Cv l) (S : Set (HPlace C.k C.L)) (lab : Fin n → HPlace C.k C.L) (Q : ℕ)
    (ph : twT C.k C.L C.A l S ≃+* twT C.k C.L C.A l S), Function.Injective lab → Set.range lab = S → twHypS S → twFrob Q ph →
    (∀ i, CurveTraceFormula.phFix ph (lab i)) → ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G)
    (_ : TotallyDisconnectedSpace G) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E)
    (_ : TotallyDisconnectedSpace E)
    (π : E →* G) (c : Fin n → π.ker) (al : _) (e : E), Continuous π ∧ Function.Surjective π ∧
    FrobeniusMarkingWitness π c C S lab Q al ph e ∧ Dense {h | ∃ j : ℕ, 1 ≤ j ∧ h = π e ^ j}
end G
end PadicSections
