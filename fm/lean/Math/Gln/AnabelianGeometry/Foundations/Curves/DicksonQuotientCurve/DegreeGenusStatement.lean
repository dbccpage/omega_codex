import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.DicksonMonic
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.PolynomialIndependence

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

def DicksonCurveDegreeTwo : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] (a : K) (Y : Type) [Field Y] [Algebra K Y] (z y : Y),
    Transcendental K z → y ^ 2 + y = (DicksonPolyRec (algebraMap K Y a) 21).eval z →
    (∀ b : Y, b ∈ IntermediateField.adjoin K ({z, y} : Set Y)) →
    Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = 2

def DicksonCurveGenusTen : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 2] (a : K) (Y : Type) [Field Y] [Algebra K Y]
    (z y : Y), Transcendental K z → y ^ 2 + y = (DicksonPolyRec (algebraMap K Y a) 21).eval z →
    (∀ b : Y, b ∈ IntermediateField.adjoin K ({z, y} : Set Y)) → IsFunField K Y ∧ IsGenus K Y 10

theorem aeval_mem_intermediateField₅ {K Y : Type} [Field K] [Field Y] [Algebra K Y] (E : IntermediateField K Y)
    {s : Y} (hs : s ∈ E) (q : K[X]) : aeval s q ∈ E := by
  induction q using Polynomial.induction_on with
  | C c => simpa using E.algebraMap_mem c
  | add p q hp hq => simpa using E.add_mem hp hq
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact E.mul_mem h hs

theorem transcendental_of_sq_add_eq_aeval {K Y : Type} [Field K] [Field Y] [Algebra K Y] (P : K[X]) {z y : Y}
    (hfun : IsFunField K Y) (hrel : y ^ 2 + y = aeval z P)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) : Transcendental K z := by
  intro hza
  have hzL : z ∈ algebraicClosure K Y := mem_algebraicClosure_iff.2 hza
  have hbL : aeval z P ∈ algebraicClosure K Y := aeval_mem_intermediateField₅ _ hzL P
  have hyS : IsAlgebraic (algebraicClosure K Y) y := by
    refine ⟨X ^ 2 + X - C ⟨_, hbL⟩, ?_, ?_⟩
    · apply Monic.ne_zero
      monicity!
    · simp only [map_sub, map_add, map_pow, aeval_X, aeval_C]
      rw [sub_eq_zero, hrel]
      rfl
  have hyL : y ∈ algebraicClosure K Y := mem_algebraicClosure_iff.2 (hyS.restrictScalars K)
  have hall : ∀ a : Y, a ∈ algebraicClosure K Y := fun a =>
    (IntermediateField.adjoin_le_iff.2 (by
      intro x hx
      rcases hx with rfl | rfl
      exacts [hzL, hyL])) (hgen a)
  obtain ⟨x, hx, -⟩ := hfun.2.1
  exact hx (mem_algebraicClosure_iff.1 (hall x))

theorem bivariateEval_dicksonEquation {R L : Type} [CommRing R] [CommRing L] (ι : R →+* L) (a b : L) (q : R) :
    BivariateEval ι a b (X ^ 2 + X - C (DicksonPolyRec q 21)) =
      b ^ 2 + b - (DicksonPolyRec (ι q) 21).eval a := by
  simp only [BivariateEval, coe_eval₂RingHom, eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C]
  rw [← map_dicksonPolyRec, eval_map]

theorem X_sq_add_X_sub_C_monic_natDegree {R : Type} [CommRing R] [Nontrivial R] (q : R) :
    (X ^ 2 + X - C q : R[X]).Monic ∧ (X ^ 2 + X - C q : R[X]).natDegree = 2 := by
  constructor
  · monicity!
  · compute_degree!

theorem eval_dicksonPolyRec_algebraMap {K Y : Type} [Field K] [Field Y] [Algebra K Y] (a : K) (z : Y) :
    (DicksonPolyRec (algebraMap K Y a) 21).eval z = aeval z (DicksonPolyRec a 21) := by
  rw [← map_dicksonPolyRec, eval_map, aeval_def]

end G
end PadicSections
