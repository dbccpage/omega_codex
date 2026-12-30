module

public import Mathlib
public import Gln.ForMathlib.Compatibility.Lemmas

public section

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.overlappingInstances false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

namespace MeasureTheory
variable {α ε : Type*} {m0 : MeasurableSpace α} [ENorm ε] [TopologicalSpace ε] {f : α → ε}
  {p : ENNReal} {μ : Measure α}

theorem MemLp.left (h : MemLp f p μ) : AEStronglyMeasurable f μ := h.aestronglyMeasurable

theorem MemLp.right (h : MemLp f p μ) : eLpNorm f p μ < ⊤ := h

theorem MemLp.intro (left : AEStronglyMeasurable f μ) (right : eLpNorm f p μ < ⊤) : MemLp f p μ :=
  right

theorem memLp_iff_and : MemLp f p μ ↔ AEStronglyMeasurable f μ ∧ eLpNorm f p μ < ⊤ :=
  ⟨fun h => ⟨h.left, h.right⟩, fun h => h.2⟩

theorem MemLp.and (h : MemLp f p μ) : AEStronglyMeasurable f μ ∧ eLpNorm f p μ < ⊤ :=
  ⟨h.left, h.right⟩

end MeasureTheory

@[expose] section
open scoped IsMulCommutative

instance Algebra.elemental.instCommSemiringSubtypeMemSubalgebraOfT2Space (R : Type*) {A : Type*}
    [CommSemiring R] [TopologicalSpace A] [Semiring A] [Algebra R A]
    [IsSemitopologicalSemiring A] [T2Space A] {x : A} : CommSemiring (Algebra.elemental R x) where
  mul_comm := mul_comm

instance instCommRingSubtypeMemSubalgebraElementalOfT2Space {R A : Type*} [CommRing R]
    [TopologicalSpace A] [Ring A] [Algebra R A] [IsSemitopologicalRing A] [T2Space A] {x : A} :
    CommRing (Algebra.elemental R x) where
  mul_comm := mul_comm

instance StarAlgebra.elemental.instCommSemiringSubtypeMemStarSubalgebraOfT2SpaceOfIsStarNormal
    (R : Type*) {A : Type*} [CommSemiring R] [StarRing R] [TopologicalSpace A] [Semiring A]
    [StarRing A] [IsSemitopologicalSemiring A] [ContinuousStar A] [Algebra R A] [StarModule R A]
    [T2Space A] {x : A} [IsStarNormal x] : CommSemiring (StarAlgebra.elemental R x) where
  mul_comm := mul_comm

instance StarAlgebra.elemental.instCommRingSubtypeMemStarSubalgebraOfT2SpaceOfIsStarNormal
    {R A : Type*} [CommRing R] [StarRing R] [TopologicalSpace A] [Ring A] [Algebra R A]
    [StarRing A] [StarModule R A] [IsSemitopologicalRing A] [ContinuousStar A] [T2Space A] {x : A}
    [IsStarNormal x] : CommRing (StarAlgebra.elemental R x) where
  mul_comm := mul_comm

end

end
