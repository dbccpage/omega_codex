import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem map_eval2RingHom_eq_map_map {K : Type} [Field K] (ι : K →+* ℂ) (z : ℂ) (g : K[X][X]) :
    g.map (eval₂RingHom ι z) = (g.map (mapRingHom ι)).map (evalRingHom z) := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext fun q => (eval_map ι z).symm

def LineInclusionFunction (S : Set ℂ) : C(Lf S, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

theorem lineInclusionFunction_mem (S : Set ℂ) (q : ℂ[X]) : aeval (LineInclusionFunction S) q ∈ LineFunctionAlgebra S := by
  refine Algebra.adjoin_mono ?_ (Polynomial.aeval_mem_adjoin_singleton ℂ (LineInclusionFunction S))
  rw [Set.singleton_subset_iff]
  exact Or.inl fun z => rfl

theorem mem_integralFunctions_of_monic {Y : Type} [TopologicalSpace Y] (S : Set ℂ) (g : ℂ[X][X]) (hg : g.Monic)
    (p : C(Y, Lf S)) (f : C(Y, ℂ)) (h : ∀ y, g.evalEval (p y).1 (f y) = 0) :
    f ∈ IntegralFunctions (LineFunctionAlgebra S) p := by
  refine ⟨g.natDegree, fun i => aeval (LineInclusionFunction S) (g.coeff i), fun i => lineInclusionFunction_mem S _,
    fun y => ?_⟩
  have e := h y
  rw [hg.as_sum] at e
  simp only [evalEval_add, evalEval_pow, evalEval_X, evalEval_finsetSum, evalEval_mul,
    evalEval_C] at e
  simp only [aeval_continuousMap_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => eval (LineInclusionFunction S (p y)) (g.coeff i) * f y ^ i)]
  exact e

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
