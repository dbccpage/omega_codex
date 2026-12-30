import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyData

noncomputable section

namespace PadicSections
namespace G
namespace HR

section FamX

variable (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))

def RootMarkingCompatible (F : MarkedFamilyData p l n π) : Prop :=
  ∀ (h0 : 0 < n) (b : ℕ) (u : ValuationSubring (HE.Cl K)), 1 ≤ b → u ∈ PL →
    ∃ z : kF (K := K) p, (z : HE.Cl K) = F.Fm.ze b u ∧
      ∀ y : MarkedLineTower l (F.aK u), y ^ (l ^ b) = tM l (F.aK u) →
        ((F.al u).symm (c ⟨0, h0⟩)) y = cM l (F.aK u) z * y

end FamX

end HR
end G
end PadicSections
