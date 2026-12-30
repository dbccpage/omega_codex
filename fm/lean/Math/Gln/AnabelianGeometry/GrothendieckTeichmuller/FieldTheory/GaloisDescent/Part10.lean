import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private def subfieldCoeffPolynomials (k : Subfield ℂ) : Subring ℂ[X] where
  carrier := {a | ∀ j, a.coeff j ∈ k}
  mul_mem' {a b} ha hb j := by
    rw [coeff_mul]
    exact sum_mem fun x _ => mul_mem (ha _) (hb _)
  one_mem' j := by
    rw [coeff_one]
    split_ifs
    · exact one_mem k
    · exact zero_mem k
  add_mem' {a b} ha hb j := by
    rw [coeff_add]
    exact add_mem (ha j) (hb j)
  zero_mem' j := by
    rw [coeff_zero]
    exact zero_mem k
  neg_mem' {a} ha j := by
    rw [coeff_neg]
    exact neg_mem (ha j)

private def polynomialPullbackHom {S : Set ℂ} {Y : Type} [TopologicalSpace Y] (p : C(Y, Lf S)) :
    ℂ[X] →+* C(Y, ℂ) where
  toFun a := ⟨fun y => a.eval (p y).1,
    (Polynomial.continuous a).comp (continuous_subtype_val.comp p.continuous)⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

private lemma polynomialPullbackHom_apply {S : Set ℂ} {Y : Type} [TopologicalSpace Y] (p : C(Y, Lf S))
    (a : ℂ[X]) (y : Y) : polynomialPullbackHom p a y = a.eval (p y).1 := rfl

private lemma eval2_apply_eq_evalEval {S : Set ℂ} {Y : Type} [TopologicalSpace Y] (p : C(Y, Lf S))
    (f : C(Y, ℂ)) (q : ℂ[X][X]) (y : Y) :
    (eval₂ (polynomialPullbackHom p) f q) y = q.evalEval (p y).1 (f y) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp [eval₂_add, evalEval_add, ha, hb]
  | monomial n a => simp [eval₂_monomial, evalEval, polynomialPullbackHom_apply]

private lemma b1key (k : Subfield ℂ) {S : Set ℂ} {Y : Type} [TopologicalSpace Y]
    (p : C(Y, Lf S)) (f : C(Y, ℂ)) :
    f ∈ PolynomialIntegralFunctions k p ↔ ((polynomialPullbackHom p).comp (subfieldCoeffPolynomials k).subtype).IsIntegralElem f := by
  constructor
  · rintro ⟨q, hm, hc, hq⟩
    have hs : (↑q.coeffs : Set ℂ[X]) ⊆ subfieldCoeffPolynomials k := by
      intro a ha
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 ha
      exact fun j => hc n j
    refine ⟨q.toSubring (subfieldCoeffPolynomials k) hs, (monic_toSubring _ _ _).2 hm, ?_⟩
    rw [← eval₂_map, map_toSubring]
    ext y
    rw [eval2_apply_eq_evalEval]
    exact hq y
  · rintro ⟨P, hm, hP⟩
    refine ⟨P.map (subfieldCoeffPolynomials k).subtype, hm.map _, fun i j => ?_, fun y => ?_⟩
    · rw [coeff_map]
      exact (P.coeff i).2 j
    · rw [← eval2_apply_eq_evalEval, eval₂_map, hP]
      rfl

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private def puncturedLineCoordinate₂ (S : Set ℂ) : C(Lf S, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

private lemma polynomial_mem_lineRegularFunctions {S : Set ℂ} (a : ℂ[X]) :
    (⟨fun z => a.eval z.1, (Polynomial.continuous a).comp continuous_subtype_val⟩ :
      C(Lf S, ℂ)) ∈ LineFunctionAlgebra S := by
  have h1 : aeval (puncturedLineCoordinate₂ S) a ∈ LineFunctionAlgebra S := by
    refine Algebra.adjoin_mono ?_ (aeval_mem_adjoin_singleton ℂ (puncturedLineCoordinate₂ S))
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact Or.inl fun z => rfl
  have h2 : aeval (puncturedLineCoordinate₂ S) a =
      (⟨fun z => a.eval z.1, (Polynomial.continuous a).comp continuous_subtype_val⟩ :
        C(Lf S, ℂ)) := by
    ext z
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp [puncturedLineCoordinate₂]
    | monomial n c => simp [puncturedLineCoordinate₂]
  rw [← h2]
  exact h1

theorem b1_rng : FunctionRingStatement := by
  intro S Y _ p _ _ k
  have key := fun f => b1key k p f
  refine ⟨fun f hf g hg => ⟨(key _).2 (((key f).1 hf).add _ ((key g).1 hg)),
    (key _).2 (((key f).1 hf).mul _ ((key g).1 hg))⟩, fun c hc => ?_, fun f hf => ?_, ?_⟩
  · have hm : (C c : ℂ[X]) ∈ subfieldCoeffPolynomials k := fun j => by
      rw [coeff_C]
      split_ifs
      · exact hc
      · exact zero_mem k
    have he : ((polynomialPullbackHom p).comp (subfieldCoeffPolynomials k).subtype) ⟨C c, hm⟩ = ContinuousMap.const Y c := by
      ext y
      simp [polynomialPullbackHom_apply]
    rw [key, ← he]
    exact RingHom.isIntegralElem_map _
  · have hm : (X : ℂ[X]) ∈ subfieldCoeffPolynomials k := fun j => by
      rw [coeff_X]
      split_ifs
      · exact one_mem k
      · exact zero_mem k
    have he : ((polynomialPullbackHom p).comp (subfieldCoeffPolynomials k).subtype) ⟨X, hm⟩ = f := by
      ext y
      simp [polynomialPullbackHom_apply, hf]
    rw [key, ← he]
    exact RingHom.isIntegralElem_map _
  · rintro f ⟨q, hm, -, hq⟩
    refine ⟨q.natDegree, fun i => ⟨fun z => (q.coeff i).eval z.1,
      (Polynomial.continuous _).comp continuous_subtype_val⟩, fun i => polynomial_mem_lineRegularFunctions _, fun y => ?_⟩
    have hy := hq y
    rw [hm.as_sum] at hy
    simp only [evalEval_add, evalEval_pow, evalEval_X, evalEval_finsetSum, evalEval_mul,
      evalEval_C] at hy
    rw [Finset.sum_range] at hy
    simpa using hy

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
