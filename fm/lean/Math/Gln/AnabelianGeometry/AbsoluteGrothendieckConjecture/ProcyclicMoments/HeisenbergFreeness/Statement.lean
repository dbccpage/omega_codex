import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.HeisenbergFreeness
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def FR_Cut : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] (V V' : Subgroup F) (la l : F → ℤ_[p]) (k : ℕ)
    (x g : F), IsOpen (V : Set F) → (∀ U : Subgroup F, IsOpen (U : Set F) → U ≤ V → HasAbelianisationCoordinates p U) →
    IsHom p V la → IsHom p V l →
    (∀ n : ℕ, ∃ T : F → ZMod (p ^ n), IsLocallyConstant (fun y : V => T y) ∧
      ∀ y ∈ V, ∀ z ∈ V, T (y * z) = T y + T z + PadicInt.toZModPow n (la y * l z)) →
    (∀ y, y ∈ V' ↔ y ∈ V ∧ PadicInt.toZModPow k (la y) = 0) →
    x ∈ V' → IsUnit (l x) → g ∈ V → g ∉ V' →
    ∃ mu : F → ℤ_[p], IsHom p V' mu ∧ ¬ (p : ℤ_[p]) ∣ mu (g * x * g⁻¹) - mu x

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.HeisenbergFreeness
