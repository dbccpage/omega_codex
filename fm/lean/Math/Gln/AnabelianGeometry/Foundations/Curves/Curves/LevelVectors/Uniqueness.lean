import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.Defs

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

def LevelVectorUniqueOfTorsion : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (E : Type) [Field E] (io : E →+* ℂ_[q]) (FZ Fb : Type) [Field FZ]
    [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
    (G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb) (g : ℕ)
    (et : Fin g → KaehlerDifferential E FZ) (x0 : HPlace E FZ), LevelVectorHypotheses G et x0 →
    ∀ (D0 : HDiv E FZ) (m : ℕ), D0 ∈ DegreeZeroDivisors E FZ → ((q : ℤ) ^ m) • D0 ∈ Prin E FZ →
    ∀ c c' : Fin g → ℂ_[q], (∀ j, ‖c j‖ ≤ 1) → (∀ j, ‖c' j‖ ≤ 1) →
      OmGen_KeyAt G et D0 m c → OmGen_KeyAt G et D0 m c' →
      ∀ j, ‖c j - c' j‖ ≤ ‖(q : ℂ_[q])‖ ^ m

end K
end PadicSections
