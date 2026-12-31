import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.Statement
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def RatFuncClosureValuationRings : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
  (∀ w : ValuationSubring (RatFuncClosure F), w ≠ ⊤ → IsClosedEquicharRankOneValuedField (RatFuncClosure F) w ∧
    ∃ e : IsLocalRing.ResidueField w ≃+* AlgebraicClosure F,
      ∀ (c : F) (hc : algebraMap F (RatFuncClosure F) c ∈ w),
        e (IsLocalRing.residue w ⟨_, hc⟩) = algebraMap F (AlgebraicClosure F) c) ∧
  (∀ t₀ : F, ∃ w : ValuationSubring (RatFuncClosure F), w ≠ ⊤ ∧
    w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (RatFuncClosure F) t₀) < 1) ∧
  ∀ w : ValuationSubring (RatFuncClosure F), w ≠ ⊤ → ∀ t₀ : F,
    w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (RatFuncClosure F) t₀) < 1 →
    Nat.card (IsLocalRing.ResidueField (HE.below w)) = Fintype.card F

end G
end PadicSections
