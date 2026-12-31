import Mathlib

noncomputable section

namespace PadicSections.G.Mv

def FiniteTypeDomainPerfectFieldStatement : Prop :=
  ∀ (k R E : Type) [Field k] [PerfectField k] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [Field E] [Algebra R E] [Algebra (FractionRing R) E]
    [IsScalarTower R (FractionRing R) E] [FiniteDimensional (FractionRing R) E],
    Module.Finite R (integralClosure R E)

end PadicSections.G.Mv
