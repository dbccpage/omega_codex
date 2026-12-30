import Gln.GaussianModel.Cohomology.Lifting.Presentation

noncomputable section

namespace GaussianCohomology.Lift

open RamanujanBound Variety TensorProduct

variable {k : Type} [Field k] {X : Variety k} {Λ ι κ : Type} [Ring Λ] [Algebra k Λ]

@[simps] def Pres.ofRows (g : X.G) (d : Matrix κ ι (X.A ⊗[k] Λ)) {δ : X.G} (mem : ∀ i i', d i i' ∈ X.O.timesDeg Λ δ) : Pres X Λ ι :=
  ⟨g, .range d, Set.forall_mem_range.2 fun i => ⟨_, mem i⟩⟩

end GaussianCohomology.Lift
