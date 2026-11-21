import RelationalDescent
import Owe200.AssemblyLogic

namespace Owe200.Assembly

open RelationalDescent

def trackedCategory : Category Obj.{0} where
  Hom X Y := Hom X Y
  ident := idMap
  comp f g := reindex g f
  left_id _ := rfl
  right_id _ := rfl
  assoc _ _ _ := rfl

/-- The original pointwise functionality extends to all generalized elements,
    including those of assemblies that are not discrete. -/
theorem tracked_single (em : EM) : SingleValued trackedCategory graphInput graphBit := by
  intro Z a b square
  apply Section.ext
  intro x
  exact (graph_image_obstruction em).2.1 _ _
    (congrArg (fun h : Hom Z inputs => h.value x) square)

/-- This input projection is both mono and epi, yet is not the coequalizer
    of any parallel pair. Pointwise surjectivity supplies ordinary epicity. -/
theorem tracked_image_boundary (em : EM) :
    Mono trackedCategory graphInput ∧ Epi trackedCategory graphInput ∧ ¬ RegularEpi trackedCategory graphInput := by
  obtain ⟨covers,unique,noFactor⟩ := graph_image_obstruction em
  refine ⟨?_,?_,?_⟩
  · intro Z a b square
    apply Section.ext
    intro x
    have same := congrArg (fun h : Hom Z inputs => h.value x) square
    exact Subtype.ext (Prod.ext same (unique _ _ same))
  · intro Z f g square
    apply Section.ext
    intro i
    obtain ⟨x,rfl⟩ := covers i
    exact congrArg (fun h : Hom graphObj Z => h.value x) square
  · intro regular
    obtain ⟨f,commutes,_⟩ := unique_descent trackedCategory graphInput graphBit regular (tracked_single em)
    exact noFactor ⟨f,commutes⟩

#print axioms tracked_single
#print axioms tracked_image_boundary

end Owe200.Assembly
