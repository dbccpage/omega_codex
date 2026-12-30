import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.Statements

namespace PadicSections
namespace G
namespace HR

open B

def MinimalPoleBasisSpecializes : Prop := ∀ (p g : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M →
  ∀ m : ℕ, 1 ≤ m → (∃ (y : Fin m → M.AA) (n : Fin m → ℤ), IsLeastPoleOrderInClass M.c1 m (fun i => M.cL (y i)) n) ∧
  ∀ (t : M.AA) (y : Fin m → M.AA) (n : Fin m → ℤ), PoleEx M.c1 m (M.cL t) →
    IsLeastPoleOrderInClass M.c1 m (fun i => M.cL (y i)) n →
    (∀ᶠ o in M.AF, PoleEx (M.c o) m (evalDefinableFunction M o t) ∧ IsLeastPoleOrderInClass (M.c o) m (fun i => evalDefinableFunction M o (y i)) n) ∧
    ∀ Z : M.AA, ∃ P : Fin m → Polynomial M.DX,
      M.cL Z = ∑ i, (P i).eval₂ (M.io.comp M.cl) (M.cL t) * M.cL (y i) ∧
      ∀ᶠ o in M.AF, evalDefinableFunction M o Z = ∑ i, (P i).eval₂ ((algebraMap M.k (M.L o)).comp (evalDefinableValue M o)) (evalDefinableFunction M o t) * evalDefinableFunction M o (y i)

end HR
end G
end PadicSections
