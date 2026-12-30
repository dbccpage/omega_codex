import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

universe u

namespace PadicSections
namespace V

open B

def WeilPairingPerfectConstExt : Prop := ∀ (k F K F' : Type u) [Field k] [IsAlgClosed k] [Field F] [Field K]
  [IsAlgClosed K] [Field F'] [Algebra k F] [Algebra k K] [Algebra K F'] [Algebra F F']
  [Algebra k F'] [IsScalarTower k K F'] [IsScalarTower k F F'],
  IsAlgebraicOverPrimeField k → IsFunField k F → IsFunField K F' → IsConstantFieldExtension k F K F' →
    ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 → ∀ e : PicardZero K F' → PicardZero K F' → K, IsWeilPairingOfLevel N e →
      ∀ x : PicardZero K F', N • x = 0 → x ≠ 0 → ∃ y : PicardZero K F', N • y = 0 ∧ e x y ≠ 1

end V
end PadicSections
