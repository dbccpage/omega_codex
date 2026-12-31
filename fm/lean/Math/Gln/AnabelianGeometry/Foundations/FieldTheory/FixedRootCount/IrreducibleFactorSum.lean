import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.SeparableEvaluation

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K]

theorem evPoly_map_subtype (D : HE.Datum K) (i : ℕ) (u : ValuationSubring (HE.Cl K))
    (ψ : D.R i →+* HE.Cl K) (hψ : ∀ z : D.R i, ψ z = D.ev i u z) (hev0 : D.ev i u 0 = 0)
    (A' : (D.R i)[X]) : HE.evPoly D i u (A'.map (D.R i).subtype) = A'.map ψ := by
  ext n
  rw [HE.evPoly, coeff_sum_support_monomial _ _ hev0, coeff_map, coeff_map, hψ]
  rfl

theorem exists_map_subtype_eq_of_coeff_mem₄ (D : HE.Datum K) (i : ℕ) (A : D.Om[X]) (hA : ∀ n, A.coeff n ∈ D.R i) :
    ∃ A' : (D.R i)[X], A'.map (D.R i).subtype = A :=
  (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hA n⟩, rfl⟩)

theorem evPoly_mul_of_coeff_mem (D : HE.Datum K) (i : ℕ) (u : ValuationSubring (HE.Cl K))
    (ψ : D.R i →+* HE.Cl K) (hψ : ∀ z : D.R i, ψ z = D.ev i u z) (hev0 : D.ev i u 0 = 0)
    (A B : D.Om[X]) (hA : ∀ n, A.coeff n ∈ D.R i) (hB : ∀ n, B.coeff n ∈ D.R i) :
    HE.evPoly D i u (A * B) = HE.evPoly D i u A * HE.evPoly D i u B := by
  obtain ⟨A', rfl⟩ := exists_map_subtype_eq_of_coeff_mem₄ D i A hA
  obtain ⟨B', rfl⟩ := exists_map_subtype_eq_of_coeff_mem₄ D i B hB
  rw [← Polynomial.map_mul, evPoly_map_subtype D i u ψ hψ hev0, evPoly_map_subtype D i u ψ hψ hev0,
    evPoly_map_subtype D i u ψ hψ hev0, Polynomial.map_mul]

def evalRingHomAtPlace (D : HE.Datum K) (i : ℕ) (u : ValuationSubring (HE.Cl K)) (h1 : D.ev i u 1 = 1)
    (hh : ∀ x ∈ D.R i, ∀ y ∈ D.R i, D.ev i u (x + y) = D.ev i u x + D.ev i u y ∧
      D.ev i u (x * y) = D.ev i u x * D.ev i u y) (h0 : D.ev i u 0 = 0) : D.R i →+* HE.Cl K where
  toFun z := D.ev i u z
  map_one' := h1
  map_mul' x y := (hh x x.2 y y.2).2
  map_zero' := h0
  map_add' x y := (hh x x.2 y y.2).1

theorem ev_zero_of_add (D : HE.Datum K) (i : ℕ) (u : ValuationSubring (HE.Cl K))
    (hh : ∀ x ∈ D.R i, ∀ y ∈ D.R i, D.ev i u (x + y) = D.ev i u x + D.ev i u y ∧
      D.ev i u (x * y) = D.ev i u x * D.ev i u y) : D.ev i u 0 = 0 := by
  have := (hh 0 (zero_mem _) 0 (zero_mem _)).1
  simp only [add_zero] at this
  exact left_eq_add.1 this

theorem finite_setOf_pow_eq_and_eval_eq_zero (p : ℕ) (G : (HE.Cl K)[X]) (hG : G ≠ 0) (n : ℕ) :
    {y | y ^ (p ^ n) = y ∧ G.eval y = 0}.Finite := by
  classical
  refine (Finset.finite_toSet G.roots.toFinset).subset ?_
  intro y hy
  simp [mem_roots hG, hy.2]

end G
end PadicSections

end
