import Mathlib

universe u

namespace PadicSections

def HyperellipticFinitelyManySolutions : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (f : Polynomial K), Squarefree f → 5 ≤ f.natDegree →
    {q : K × K | q.2 ^ 2 = f.eval q.1}.Finite

end PadicSections
