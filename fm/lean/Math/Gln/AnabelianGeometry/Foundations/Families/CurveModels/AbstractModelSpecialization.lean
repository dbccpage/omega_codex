import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.AbstractModelGenerators
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def PoleFunctionsGenerateAndExpand : Prop := ∀ (p g : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M → ∀ Y : ℕ → M.AA,
  (∀ j, (∃ y : M.N, PoleEx M.c1 j y) → PoleEx M.c1 j (M.cL (Y j))) →
  (∀ y : M.N, (∀ V : HPlace M.k1 M.N, V ≠ M.c1 → y ∈ V.1) ↔
    y ∈ Algebra.adjoin M.k1 (Set.range fun j : {j : Fin (4 * g + 3) // ∃ y : M.N, PoleEx M.c1 j y} => M.cL (Y j))) ∧
  ∀ Z : M.AA, ∃ (J : Finset ℕ) (ta : ℕ → M.DX), (∀ j ∈ J, ∃ y : M.N, PoleEx M.c1 j y) ∧
    M.cL Z = ∑ j ∈ J, M.io (M.cl (ta j)) * M.cL (Y j) ∧
    ∀ᶠ o in M.AF, (Z : (o : M.O) → M.L o) o =
      ∑ j ∈ J, algebraMap M.k (M.L o) ((ta j : M.O → M.k) o) * (Y j : (o : M.O) → M.L o) o

def StabilizerFixedFunctionIsEval : Prop := ∀ (p g : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M →
  ∀ (Pm : Polynomial M.DX), Pm.Monic → Irreducible (Pm.map M.cl) →
  ∀ th : M.N, ((Pm.map M.cl).map M.io).eval th = 0 →
  (∀ y : M.N, (∀ V : HPlace M.k1 M.N, V ≠ M.c1 → y ∈ V.1) → (∀ s : M.Si, s • th = th → s • y = y) →
    ∃ Ps : Polynomial M.AA, evN M Ps th = y) ∧
  ∀ y ∈ M.k1, (∀ s : M.Si, s • th = th → s • y = y) →
    ∃ Pi : Polynomial M.DX, ((Pi.map M.cl).map M.io).eval th = y

def MatrixRankSpecialization : Prop := ∀ (p g : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M →
  ∀ (Pm : Polynomial M.DX), Pm.Monic → Irreducible (Pm.map M.cl) →
  ∀ th : M.N, ((Pm.map M.cl).map M.io).eval th = 0 →
  ∀ (a b : ℕ) (Mx : Matrix (Fin a) (Fin b) (Polynomial M.AA)),
    ∀ᶠ o in M.AF, ∀ vt : M.k, (Pm.map (evalDefinableValue M o)).eval vt = 0 →
      (Mx.map fun Ps => (Ps.map (evalDefinableFunction M o)).eval (algebraMap M.k (M.L o) vt)).rank =
        (Mx.map fun Ps => evN M Ps th).rank

def FixedPlaceSpecialization : Prop := ∀ (p g : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M →
  ∀ (Pm : Polynomial M.DX), Pm.Monic → Irreducible (Pm.map M.cl) →
  ∀ th : M.N, ((Pm.map M.cl).map M.io).eval th = 0 →
  ∀ P : HPlace M.k1 M.N, P ≠ M.c1 → (∀ s : M.Si, s • th = th → ∀ y : M.N, y ∈ P.1 ↔ s • y ∈ P.1) →
  ∃ Q : (o : M.O) → M.k → HPlace M.k (M.L o),
    (∀ᶠ o in M.AF, ∀ vt : M.k, (Pm.map (evalDefinableValue M o)).eval vt = 0 → Q o vt ≠ M.c o) ∧
    ∀ (Ps : Polynomial M.AA) (Pi : Polynomial M.DX), evN M Ps th ∈ P.1 →
      P.1.valuation (evN M Ps th - ((Pi.map M.cl).map M.io).eval th) < 1 →
      ∀ᶠ o in M.AF, ∀ vt : M.k, (Pm.map (evalDefinableValue M o)).eval vt = 0 →
        (Ps.map (evalDefinableFunction M o)).eval (algebraMap M.k (M.L o) vt) ∈ (Q o vt).1 ∧
        (Q o vt).1.valuation ((Ps.map (evalDefinableFunction M o)).eval (algebraMap M.k (M.L o) vt) -
          algebraMap M.k (M.L o) ((Pi.map (evalDefinableValue M o)).eval vt)) < 1

def GaloisSylowSubgroupExists : Prop := ∀ (p g l : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M → l.Prime →
  ∃ Sl : Subgroup M.Si, IsFixedPlaceData Sl M.N M.k1 l ∧
    ∀ P : Polynomial M.F, Irreducible P → (∃ y ∈ M.k1, (P.map M.io).eval y = 0 ∧ ∀ s ∈ Sl, s • y = y) →
      ¬ l ∣ P.natDegree

end HR
end G
end PadicSections
