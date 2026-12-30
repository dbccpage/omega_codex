import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.PrincipalParts

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Classical
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k}
theorem exists_map_subtype_eq_of_coeff_mem₃ (A : K[X]) (h : ∀ i, A.coeff i ∈ O) : ∃ A₀ : O[X], A₀.map O.subtype = A :=
  (mem_lifts (f := O.subtype) A).1 ((lifts_iff_coeff_lifts A).2 fun i => ⟨⟨_, h i⟩, rfl⟩)
theorem exists_prod_X_sub_C_eq_C_mul_map (b : O) (s : Multiset K) (h : ∀ a ∈ s, b - a ≠ 0 ∧ (b - a)⁻¹ ∈ O) :
    ∃ (P : O[X]) (e : K), (s.map (X - C ·)).prod = C e * P.map O.subtype ∧ P.eval b = 1 := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, 1, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨P, e, h1, h2⟩ := ih fun x m => h x (Multiset.mem_cons_of_mem m)
    obtain ⟨n, m⟩ := h a (Multiset.mem_cons_self _ _)
    refine ⟨(1 + C ⟨_, m⟩ * (X - C b)) * P, (b - a) * e, ?_, by simp [h2]⟩
    have : (C (b - a) * C (b - a)⁻¹ : K[X]) = 1 := by rw [← C_mul, mul_inv_cancel₀ n, C_1]
    simp only [Multiset.map_cons, Multiset.prod_cons, h1, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, map_X, map_C, Polynomial.map_one, C_mul,
      ValuationSubring.coe_subtype]
    rw [C_sub] at this ⊢
    linear_combination (-(X - C (b : K)) * C e * P.map O.subtype) * this
variable [IsAlgClosed K] (h : IsResidueMap₂ O π)
theorem exists_root_lift_of_reduction_root {B : O[X]} (n : B.map h.hom ≠ 0) {y : k} (z : (B.map h.hom).eval y = 0) : ∃ a : O, π a = y ∧ B.eval a = 0 := by
  by_contra H
  obtain ⟨b, hb, rfl⟩ := h.sur y
  obtain ⟨P, e, h1, h2⟩ := exists_prod_X_sub_C_eq_C_mul_map ⟨b, hb⟩ (B.map O.subtype).roots fun a m => by
    have : ¬ O.valuation (b - a) < 1 := fun l => by
      have ma : a ∈ O := by simpa using sub_mem hb ((O.valuation_le_one_iff _).1 l.le)
      refine H ⟨⟨a, ma⟩, ((h.eq_iff hb ma).2 l).symm, O.subtype_injective ?_⟩
      rw [← eval_map_apply, map_zero]; exact isRoot_of_mem_roots m
    exact ⟨fun e => this (by simp [show b - a = 0 from e]), (O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_lt.1 this))⟩
  have e1 := (IsAlgClosed.splits (B.map O.subtype)).eq_prod_roots
  rw [h1, ← mul_assoc, ← C_mul] at e1
  have e2 := congrArg (eval (O.subtype ⟨b, hb⟩)) e1
  rw [eval_mul, eval_C, eval_map_apply, eval_map_apply, h2, map_one, mul_one] at e2
  rw [← e2, ← map_C, ← Polynomial.map_mul] at e1
  refine n ?_
  rw [map_injective _ O.subtype_injective e1, Polynomial.map_mul, map_C, ← eval_map_apply, show h.hom ⟨b, hb⟩ = π b from rfl, z, C_0, zero_mul]
theorem exists_factorisation_by_residue_roots (T : Set k) (B : O[X]) (n : B.map h.hom ≠ 0) : ∃ B₁ B₂ : O[X], B = B₁ * B₂ ∧ B₁.Monic ∧ IsCoprime B₁ B₂ ∧
    (∀ x, (B₁.map O.subtype).eval x = 0 → x ∈ O ∧ π x ∈ T) ∧ (∀ y, (B₁.map h.hom).eval y = 0 → y ∈ T) ∧ ∀ y ∈ T, (B₂.map h.hom).eval y ≠ 0 := by
  induction e : B.natDegree using Nat.strong_induction_on generalizing B with
  | _ m ih =>
  by_cases H : ∃ y ∈ T, (B.map h.hom).eval y = 0
  · obtain ⟨y, hy, z⟩ := H
    obtain ⟨a, rfl, z'⟩ := exists_root_lift_of_reduction_root h n z
    obtain ⟨D, rfl⟩ := dvd_iff_isRoot.2 z'
    have n' : D.map h.hom ≠ 0 := fun q => n (by rw [Polynomial.map_mul, q, mul_zero])
    obtain ⟨B₁, B₂, rfl, m1, co, r1, r2, r3⟩ := ih D.natDegree (by
      rw [← e, (monic_X_sub_C a).natDegree_mul' (fun q => n' (by rw [q, Polynomial.map_zero])), natDegree_X_sub_C]; omega) D n' rfl
    refine ⟨(X - C a) * B₁, B₂, (mul_assoc _ _ _).symm, (monic_X_sub_C a).mul m1, .mul_left ?_ co, fun x q => ?_, fun x q => ?_, r3⟩
    · have u : IsUnit (B₂.eval a) := (O.valuation_eq_one_iff _).2 ((h.ne_zero_iff (B₂.eval a).2).1 fun q => r3 _ hy ((eval_map_apply h.hom a).trans q))
      obtain ⟨w, hw⟩ := u.exists_left_inv
      obtain ⟨E, hE⟩ := X_sub_C_dvd_sub_C_eval (p := B₂) (a := a)
      have := congrArg C hw
      rw [C_mul, C_1] at this
      exact ⟨-(C w * E), C w, by linear_combination C w * hE + this⟩
    all_goals simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at q
    · exact q.elim (fun q => q ▸ ⟨a.2, hy⟩) (r1 x)
    · exact q.elim (fun q => q ▸ hy) (r2 x)
  · exact ⟨1, B, (one_mul _).symm, monic_one, isCoprime_one_left, by simp, by simp, fun y m q => H ⟨y, m, q⟩⟩
theorem exists_partialFraction_by_residue_roots (T : Set k) (A B : O[X]) (n : B.map h.hom ≠ 0) : ∃ A₁ A₂ B₁ B₂ : O[X], B = B₁ * B₂ ∧ A = A₁ * B₂ + A₂ * B₁ ∧ B₁.Monic ∧ A₁.degree < B₁.degree ∧
    (∀ x, (B₁.map O.subtype).eval x = 0 → x ∈ O ∧ π x ∈ T) ∧ (∀ y, (B₁.map h.hom).eval y = 0 → y ∈ T) ∧ (∀ y ∈ T, (B₂.map h.hom).eval y ≠ 0) ∧
    ∀ x ∈ O, π x ∈ T → (B₂.map O.subtype).eval x ≠ 0 := by
  obtain ⟨B₁, B₂, e, m, ⟨a, b, co⟩, r1, r2, r3⟩ := exists_factorisation_by_residue_roots h T B n
  refine ⟨(A * b) %ₘ B₁, A * a + (A * b) /ₘ B₁ * B₂, B₁, B₂, e, ?_, m, degree_modByMonic_lt _ m, r1, r2, r3, fun x hx t q => r3 _ t ?_⟩
  · linear_combination -A * co - B₂ * modByMonic_add_div (A * b) B₁
  · have : B₂.eval ⟨x, hx⟩ = 0 := O.subtype_injective (((eval_map_apply O.subtype ⟨x, hx⟩).symm.trans q).trans (map_zero _).symm)
    exact (eval_map_apply h.hom ⟨x, hx⟩).trans (by rw [this, map_zero])
end
end ProPGrothendieck.NodalCurveReduction
