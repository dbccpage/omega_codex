import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues

namespace PadicSections
namespace V

open B

def PicTorsionCardCharZeroOrAlgOverFinite : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsCharZeroOrAlgOverFinite k → IsFunField k F → ∀ g : ℕ, IsGenus k F g → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    Finite (Pic0Tors k F N) ∧ Nat.card (Pic0Tors k F N) = N ^ (2 * g)

def CurvePairingDataOfTorsionCard : Prop :=
  PicTorsionCardCharZeroOrAlgOverFinite → TorsionStructureOfCard.{0} → Pic0DivisibleCharZeroOrAlgOverFinite → WeilPairingExists₂.{0} → WeilPairingLevelCompat.{0} → PairingPerfectCharZeroOrAlgOverFinite → CurvePairingDataExists

end V
end PadicSections
