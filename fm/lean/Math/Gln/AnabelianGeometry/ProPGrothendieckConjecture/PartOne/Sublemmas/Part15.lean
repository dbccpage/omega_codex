import Mathlib

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open Polynomial
section
variable {E : Type} [Field E]
theorem coeff_divX_iterate (P : E[X]) (m i : ℕ) : (divX^[m] P).coeff i = P.coeff (i + m) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]
    congr 1
    omega
theorem d3_ev (V : ValuationSubring E) {P : E[X]} (h : ∀ i, P.coeff i ∈ V) {z : E} (hz : z ∈ V) : P.eval z ∈ V := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (h i) (pow_mem hz i)
theorem d3_st (P : E[X]) (z : E) (m : ℕ) : (divX^[m] P).eval z = (divX^[m + 1] P).eval z * z + P.coeff m := by
  have := congrArg (eval z) (divX_mul_X_add (divX^[m] P))
  rw [eval_add, eval_mul, eval_X, eval_C, coeff_divX_iterate, zero_add, ← Function.iterate_succ_apply' divX] at this
  exact this.symm
theorem eval_divX_iterate_mem_of_root (V : ValuationSubring E) {P : E[X]} (h : ∀ i, P.coeff i ∈ V) {z : E} (r : P.eval z = 0) (m : ℕ) : (divX^[m] P).eval z ∈ V := by
  by_cases hz : z ∈ V
  · exact d3_ev V (fun i => by rw [coeff_divX_iterate]; exact h _) hz
  · have iz := (V.mem_or_inv_mem z).resolve_left hz
    have z0 : z ≠ 0 := fun o => hz (o ▸ V.zero_mem)
    induction m with
    | zero =>
      rw [Function.iterate_zero, id, r]
      exact V.zero_mem
    | succ m ih =>
      have e : (divX^[m + 1] P).eval z = ((divX^[m] P).eval z - P.coeff m) * z⁻¹ := by
        rw [d3_st P z m, add_sub_cancel_right, mul_inv_cancel_right₀ z0]
      rw [e]
      exact mul_mem (sub_mem ih (h m)) iz
variable {κ : Type} [Field κ] [Algebra κ E]
theorem aeval_mem_valuationSubring₂ (V : ValuationSubring E) (h : ∀ c, algebraMap κ E c ∈ V) {y : E} (hy : y ∈ V) (f : κ[X]) : aeval y f ∈ V := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (h _) (pow_mem hy i)
theorem d3_den {y z : E} (al : ∃ p : κ[X][X], p ≠ 0 ∧ eval₂ (aeval y : κ[X] →ₐ[κ] E).toRingHom z p = 0) (ty : Transcendental κ y) (W : ValuationSubring E) (hκ : ∀ c, algebraMap κ E c ∈ W)
    (yW : y ∈ W) (zW : z ∈ W) : ∃ s, W.valuation s = 1 ∧ ∀ V : ValuationSubring E, (∀ c, algebraMap κ E c ∈ V) → y ∈ V → s ∈ V ∧ s * z ∈ V := by
  obtain ⟨p, p0, hp⟩ := al
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid κ[X]) := inferInstance
  set φ : κ[X] →+* E := (aeval y : κ[X] →ₐ[κ] E).toRingHom with hφ
  have φi : Function.Injective φ := transcendental_iff_injective.1 ty
  have φm : ∀ V : ValuationSubring E, (∀ c, algebraMap κ E c ∈ V) → y ∈ V → ∀ f, φ f ∈ V := fun V h hy f => aeval_mem_valuationSubring₂ V h hy f
  have hq : eval₂ φ z p.primPart = 0 := by
    rw [p.eq_C_content_mul_primPart, eval₂_mul, eval₂_C] at hp
    exact (mul_eq_zero.1 hp).resolve_left ((map_ne_zero_iff φ φi).2 (mt content_eq_zero_iff.1 p0))
  set q := p.primPart with hq'
  have r : (q.map φ).eval z = 0 := by rw [eval_map]; exact hq
  have cf : ∀ V : ValuationSubring E, (∀ c, algebraMap κ E c ∈ V) → y ∈ V → ∀ i, (q.map φ).coeff i ∈ V := fun V h hy i => by
    rw [coeff_map]
    exact φm V h hy _
  obtain ⟨m, hm⟩ : ∃ m, W.valuation ((divX^[m + 1] (q.map φ)).eval z) = 1 := by
    by_contra hn
    have l : ∀ m, W.valuation ((divX^[m] (q.map φ)).eval z) < 1 := fun m => by
      cases m with
      | zero => rw [Function.iterate_zero, id, r, map_zero]; exact zero_lt_one
      | succ m => exact lt_of_le_of_ne ((W.valuation_le_one_iff _).2 (eval_divX_iterate_mem_of_root W (cf W hκ yW) r _)) fun o => hn ⟨m, o⟩
    have lc : ∀ m, W.valuation (φ (q.coeff m)) < 1 := fun m => by
      have e : φ (q.coeff m) = (divX^[m] (q.map φ)).eval z - (divX^[m + 1] (q.map φ)).eval z * z := by
        rw [d3_st _ z m, coeff_map, add_sub_cancel_left]
      rw [e]
      refine Valuation.map_sub_lt _ (l m) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 zW)).trans_lt (l _)
    let J : Ideal κ[X] :=
      { carrier := {f | W.valuation (φ f) < 1}
        add_mem' := fun {f g} hf hg => by
          show W.valuation (φ (f + g)) < 1
          rw [map_add]
          exact Valuation.map_add_lt _ hf hg
        zero_mem' := by
          show W.valuation (φ 0) < 1
          rw [map_zero, map_zero]
          exact zero_lt_one
        smul_mem' := fun c f hf => by
          show W.valuation (φ (c * f)) < 1
          rw [map_mul, map_mul]
          exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (φm W hκ yW c))).trans_lt hf }
    have u : IsUnit (Submodule.IsPrincipal.generator J) := p.isPrimitive_primPart _ ((C_dvd_iff_dvd_coeff _ _).2 fun i => (Submodule.IsPrincipal.mem_iff_generator_dvd J).1 (lc i))
    obtain ⟨d', hd⟩ := u.exists_right_inv
    have g : W.valuation (φ (Submodule.IsPrincipal.generator J)) < 1 := Submodule.IsPrincipal.generator_mem J
    have := (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (φm W hκ yW d'))).trans_lt g
    rw [← map_mul, ← map_mul, hd, map_one, map_one] at this
    exact lt_irrefl _ this
  refine ⟨_, hm, fun V h hy => ⟨eval_divX_iterate_mem_of_root V (cf V h hy) r _, ?_⟩⟩
  have e : (divX^[m + 1] (q.map φ)).eval z * z = (divX^[m] (q.map φ)).eval z - (q.map φ).coeff m := by
    rw [d3_st _ z m, add_sub_cancel_right]
  rw [e]
  exact sub_mem (eval_divX_iterate_mem_of_root V (cf V h hy) r _) (cf V h hy _)
end
end ProPGrothendieck.PlaceModelReduction.L.K
