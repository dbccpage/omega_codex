import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.AbstractModel

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable (M : FilteredFunctionFieldFamily)

def evalDefinableValue (o : M.O) : M.DX →+* M.k := (Pi.evalRingHom (fun _ => M.k) o).comp M.DX.subtype

def evalDefinableFunction (o : M.O) : M.AA →+* M.L o := (Pi.evalRingHom (fun o => M.L o) o).comp M.AA.subtype

def DefinableFunctionsOfPoleNumbers : Prop := ∀ (p g : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M →
  ∃ Y : ℕ → M.AA, (∀ j, (∃ y : M.N, PoleEx M.c1 j y) → PoleEx M.c1 j (M.cL (Y j))) ∧
    ∀ᶠ o in M.AF, (∀ j, (∃ f : M.L o, PoleEx (M.c o) j f) ↔ ∃ y : M.N, PoleEx M.c1 j y) ∧
      ∀ f : M.L o, (∀ V : HPlace M.k (M.L o), V ≠ M.c o → f ∈ V.1) ↔
        f ∈ Algebra.adjoin M.k (Set.range fun j : {j : Fin (4 * g + 3) // ∃ y : M.N, PoleEx M.c1 j y} =>
          evalDefinableFunction M o (Y j))

def evN (Ps : Polynomial M.AA) (th : M.N) : M.N := (Ps.map M.cL).eval th

def AuxiliaryStatement₃ : Prop := ∀ (p g : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M →
  ∀ (Pm : Polynomial M.DX), Pm.Monic → Irreducible (Pm.map M.cl) →
  ∀ th : M.N, ((Pm.map M.cl).map M.io).eval th = 0 → ∀ Ps : Polynomial M.AA,
    (evN M Ps th = 0 → ∀ᶠ o in M.AF, ∀ vt : M.k, (Pm.map (evalDefinableValue M o)).eval vt = 0 →
        (Ps.map (evalDefinableFunction M o)).eval (algebraMap M.k (M.L o) vt) = 0) ∧
    (evN M Ps th ≠ 0 → ∀ᶠ o in M.AF, (Pm.map (evalDefinableValue M o)).Separable ∧
        ∀ vt : M.k, (Pm.map (evalDefinableValue M o)).eval vt = 0 →
          (Ps.map (evalDefinableFunction M o)).eval (algebraMap M.k (M.L o) vt) ≠ 0 ∧
          ∀ j, PoleEx M.c1 j (evN M Ps th) → PoleEx (M.c o) j ((Ps.map (evalDefinableFunction M o)).eval (algebraMap M.k (M.L o) vt)))

end HR
end G
end PadicSections
