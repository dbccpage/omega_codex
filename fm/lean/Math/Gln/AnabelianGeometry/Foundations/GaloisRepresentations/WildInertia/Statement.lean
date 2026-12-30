import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.Defs

noncomputable section

namespace PadicSections
namespace G

def WildInertiaFiniteImage : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (F : Type) [Field F] [Finite F] [CharP F p]
    (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E]
    (V : HE.GK (RatFunc F) →* Matrix.GeneralLinearGroup (Fin 2) E),
    (∀ i j, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) →
    (∀ g i j, IsPadicIntIntegral l ((V g : Matrix (Fin 2) (Fin 2) E) i j)) →
    ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ →
      (V '' {g | IsWildInertia g w}).Finite

end G
end PadicSections
