import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ModelStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.FromFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Powers
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.TrivialDivisorPower

noncomputable section

namespace PadicSections
namespace G

open HE

def PicardTorsionActionContinuous : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], B.IsFunField k F →
    ∀ N : ℕ, 1 ≤ N → Finite (B.Pic0Tors k F N) →
    ∃ S : Set F, S.Finite ∧ ∀ g g' : B.ConstantPreservingAut₃ k F, (∀ x ∈ S, g.σ x = g'.σ x) →
      ∀ D : B.PicardZero k F, N • D = 0 →
        B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} g D = B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} g' D

def AutActsAsFrobeniusPowerOnRoots : Prop :=
  ∀ (p : ℕ) (L : Type) [Field L], p.Prime → CharP L p → ∀ (σ : L ≃+* L) (m : ℕ), 1 ≤ m →
    ∃ a : ℕ, ∀ y : L, y ^ (p ^ m) = y → σ y = y ^ (p ^ a)

end G
end PadicSections

end
