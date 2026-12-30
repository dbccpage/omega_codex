import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartDescent.DegreeOnePlace
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaCriterion.NonInertialElement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def FrobeniusPowModInertia : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (K1 : IntermediateField K (HE.Cl K)), FiniteDimensional K K1 →
  ∀ (w0 : ValuationSubring (HE.Cl K)), w0 ≠ ⊤ → ∀ F, HE.FrobAt F w0 → ∀ r : ℕ,
    Nat.card (IsLocalRing.ResidueField (w0.comap (K1.val : K1 →+* HE.Cl K))) =
      Nat.card (IsLocalRing.ResidueField (HE.below w0)) ^ r →
    ∃ i, HE.InertAt i w0 ∧ F ^ r * i ∈ K1.fixingSubgroup

theorem comap_algebraMap_ne_top_of_finiteDimensional {K : Type} [Field K] (K1 : IntermediateField K (HE.Cl K))
    [FiniteDimensional K K1] (w : ValuationSubring K1) (hw : w ≠ ⊤) :
    w.comap (algebraMap K K1) ≠ ⊤ := by
  intro h
  apply hw
  rw [eq_top_iff]
  intro y _
  refine NonInertialElement.mem_of_minpoly (K := K) w y (fun n => ?_)
  rw [h]
  exact ValuationSubring.mem_top _

end FunctionFieldLFunctionRoots
end G
end PadicSections
