import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.Statement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
def PrincipalOfReductionsPrincipal : Prop := ∀ (k F K L L' : Type) [Field k] [Field F] [Field K] [Field L] [Field L'] [Algebra k F] [Algebra k K]
  [Algebra K L] [Algebra F L] [Algebra k L'], IsConstantFieldExtension₂ k F K L → IsFunField k L' → ∀ (ι : L' →ₐ[k] K) (D : HDiv K L), D.deg = 0 →
    {U : HPlace k L' | ∀ V : ValuationSubring K, IsRationalValuationSubring (k := k) V → V.comap ι.toRingHom = U.1 →
      ∀ D' : HDiv k F, IsDivisorReduction₂ V D D' → D' ∈ Prin k F}.Infinite → D ∈ Prin K L
end PadicSections.G.LocalCurveModels
