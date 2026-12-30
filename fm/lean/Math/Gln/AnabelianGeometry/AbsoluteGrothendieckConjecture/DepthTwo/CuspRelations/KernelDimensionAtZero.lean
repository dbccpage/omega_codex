import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open Matrix

theorem idempotentKernelRank_holds : idempotentKernelRank := by
  intro K _ g P hPP hr
  have hle : LinearMap.range (Matrix.toLin' P) ≤ LinearMap.ker (Matrix.toLin' (1 - P)) := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      sub_mul, one_mul, hPP, sub_self, Matrix.zero_mulVec]
  have h1 : Module.finrank K (LinearMap.range (Matrix.toLin' P)) = P.rank := rfl
  have h2 := Submodule.finrank_mono hle
  omega

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
