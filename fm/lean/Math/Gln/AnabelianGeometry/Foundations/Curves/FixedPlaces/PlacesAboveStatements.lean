import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.Statements
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.AbstractModelSpecialization

namespace PadicSections
namespace G
namespace HR

open B

def IsPlaceSpecialisation (M : FilteredFunctionFieldFamily) (Pm : Polynomial M.DX) (th : M.N) (P : HPlace M.k1 M.N)
    (Q : (o : M.O) → M.k → HPlace M.k (M.L o)) : Prop :=
  (∀ᶠ o in M.AF, ∀ vt : M.k, (Pm.map (evalDefinableValue M o)).eval vt = 0 → Q o vt ≠ M.c o) ∧
  ∀ (Ps : Polynomial M.AA) (Pi : Polynomial M.DX), evN M Ps th ∈ P.1 →
    P.1.valuation (evN M Ps th - ((Pi.map M.cl).map M.io).eval th) < 1 →
    ∀ᶠ o in M.AF, ∀ vt : M.k, (Pm.map (evalDefinableValue M o)).eval vt = 0 →
      (Ps.map (evalDefinableFunction M o)).eval (algebraMap M.k (M.L o) vt) ∈ (Q o vt).1 ∧
      (Q o vt).1.valuation ((Ps.map (evalDefinableFunction M o)).eval (algebraMap M.k (M.L o) vt) -
        algebraMap M.k (M.L o) ((Pi.map (evalDefinableValue M o)).eval vt)) < 1

def IsMonicIrreducibleRootData (M : FilteredFunctionFieldFamily) (Pm : Polynomial M.DX) (th : M.N) : Prop :=
  Pm.Monic ∧ Irreducible (Pm.map M.cl) ∧ ((Pm.map M.cl).map M.io).eval th = 0

def IsFixedByRootStabiliser (M : FilteredFunctionFieldFamily) (th : M.N) (P : HPlace M.k1 M.N) : Prop :=
  ∀ s : M.Si, s • th = th → ∀ y : M.N, y ∈ P.1 ↔ s • y ∈ P.1

def HasOrderGeAt {k L : Type} [Field k] [Field L] [Algebra k L] (V : HPlace k L) (y : L) (m : ℕ) : Prop :=
  ∀ u : L, IsUnif V u → V.1.valuation y ≤ V.1.valuation u ^ m

def GeneratorsSeparatePlace : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [Field L] [Algebra k L], IsFunField k L →
  ∀ (c P : HPlace k L) (J : Type) [Fintype J] (z : J → L) (v : J → k), P ≠ c →
  (∀ j, z j ∈ regularOffPlace c) → (∀ y ∈ regularOffPlace c, y ∈ Algebra.adjoin k (Set.range z)) → (∀ j, FunctionHasValueAtPlace P (z j) (v j)) →
  (∀ x : HPlace k L, x ≠ c → x ≠ P → ∃ j, x.1.valuation (z j - algebraMap k L (v j)) = 1) ∧
  ∃ j, HasPoleOrderAt P (z j - algebraMap k L (v j)) (-1)

def OrdersPassToSpecialisation : Prop := ∀ (p g : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M →
  ∀ (Pm : Polynomial M.DX) (th : M.N) (P : HPlace M.k1 M.N) (Q : (o : M.O) → M.k → HPlace M.k (M.L o)),
  IsMonicIrreducibleRootData M Pm th → P ≠ M.c1 → IsFixedByRootStabiliser M th P → IsPlaceSpecialisation M Pm th P Q →
  ∀ (Ps : Polynomial M.AA) (m : ℕ), HasOrderGeAt P (evN M Ps th) m →
    ∀ᶠ o in M.AF, ∀ vt : M.k, (Pm.map (evalDefinableValue M o)).eval vt = 0 →
      HasOrderGeAt (Q o vt) ((Ps.map (evalDefinableFunction M o)).eval (algebraMap M.k (M.L o) vt)) m

def PrincipalDivisorSpecialises : Prop := ∀ (p g : ℕ) (M : FilteredFunctionFieldFamily), ModXAx p g M →
  ∀ (Pm : Polynomial M.DX) (th : M.N) (r : ℕ) (P : Fin r → HPlace M.k1 M.N) (μ : Fin r → ℤ) (f1 : M.N)
    (Q : Fin r → (o : M.O) → M.k → HPlace M.k (M.L o)),
  IsMonicIrreducibleRootData M Pm th → Function.Injective P → (∀ i, P i ≠ M.c1 ∧ IsFixedByRootStabiliser M th (P i) ∧ IsPlaceSpecialisation M Pm th (P i) (Q i)) →
  f1 ≠ 0 → (∀ s : M.Si, s • th = th → s • f1 = f1) → IsDivOf M.k1 M.N f1 (∑ i, Finsupp.single (P i) (μ i)) →
  ∀ᶠ o in M.AF, ∀ vt : M.k, (Pm.map (evalDefinableValue M o)).eval vt = 0 →
    Function.Injective (fun i => Q i o vt) ∧
    ∃ h : M.L o, h ≠ 0 ∧ IsDivOf M.k (M.L o) h (∑ i, Finsupp.single (Q i o vt) (μ i))

end HR
end G
end PadicSections
