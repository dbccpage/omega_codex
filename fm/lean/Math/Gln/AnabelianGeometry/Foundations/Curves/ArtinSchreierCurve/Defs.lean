import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def artinSchreierRatFuncPoly (K : Type) [Field K] (p : ℕ) (f : K[X]) : (RatFunc K)[X] :=
  X ^ p - X - C (algebraMap K[X] (RatFunc K) f)

variable {K : Type} [Field K] {p : ℕ} {f : K[X]}

def artinSchreierZ (K : Type) [Field K] (p : ℕ) (f : K[X]) : AdjoinRoot (artinSchreierRatFuncPoly K p f) :=
  AdjoinRoot.of _ RatFunc.X

def artinSchreierY (K : Type) [Field K] (p : ℕ) (f : K[X]) : AdjoinRoot (artinSchreierRatFuncPoly K p f) :=
  AdjoinRoot.root _

example : Algebra K (AdjoinRoot (artinSchreierRatFuncPoly K p f)) := inferInstance
example : IsScalarTower K (RatFunc K) (AdjoinRoot (artinSchreierRatFuncPoly K p f)) := inferInstance
example : IsScalarTower K K[X] (AdjoinRoot (artinSchreierRatFuncPoly K p f)) := inferInstance

theorem artinSchreierY_pow_sub_self :
    artinSchreierY K p f ^ p - artinSchreierY K p f =
      AdjoinRoot.of _ (algebraMap K[X] (RatFunc K) f) := by
  have h := AdjoinRoot.eval₂_root (artinSchreierRatFuncPoly K p f)
  unfold artinSchreierRatFuncPoly at h
  rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.1 h

theorem of_algebraMap_eq_aeval_artinSchreierZ (q : K[X]) :
    AdjoinRoot.of (artinSchreierRatFuncPoly K p f) (algebraMap K[X] (RatFunc K) q) = aeval (artinSchreierZ K p f) q := by
  induction q using Polynomial.induction_on with
  | C c => rw [RatFunc.algebraMap_C, aeval_C]; rfl
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]
  | monomial n c _ =>
    rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      map_mul, map_pow, aeval_C, aeval_X]
    rfl

end G
end PadicSections
