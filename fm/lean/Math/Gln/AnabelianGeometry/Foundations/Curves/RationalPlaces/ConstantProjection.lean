import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.UnitOfPlace

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

def SpanRegularFunctionsOver (L : IntermediateField K Ω) (V : C.CurvePlace₂) : Submodule Ω C.F :=
  Submodule.span Ω {x | x ∈ C.FunctionSubfieldOver L ∧ x ∈ V.1}

theorem mem_spanRegularFunctionsOver (L : IntermediateField K Ω) (V : C.CurvePlace₂) {x : C.F} (hx : x ∈ C.FunctionSubfieldOver L)
    (hxV : x ∈ V.1) : x ∈ C.SpanRegularFunctionsOver L V :=
  Submodule.subset_span ⟨hx, hxV⟩

theorem mul_mem_spanRegularFunctionsOver (L : IntermediateField K Ω) (V : C.CurvePlace₂) {x y : C.F}
    (hx : x ∈ C.SpanRegularFunctionsOver L V) (hy : y ∈ C.SpanRegularFunctionsOver L V) :
    x * y ∈ C.SpanRegularFunctionsOver L V := by
  have hle : C.SpanRegularFunctionsOver L V * C.SpanRegularFunctionsOver L V ≤ C.SpanRegularFunctionsOver L V := by
    unfold SpanRegularFunctionsOver
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨u, hu, w, hw, rfl⟩
    exact ⟨mul_mem hu.1 hw.1, V.1.mul_mem _ _ hu.2 hw.2⟩
  exact hle (Submodule.mul_mem_mul hx hy)

theorem one_mem_spanRegularFunctionsOver (L : IntermediateField K Ω) (V : C.CurvePlace₂) : (1 : C.F) ∈ C.SpanRegularFunctionsOver L V :=
  C.mem_spanRegularFunctionsOver L V (one_mem _) V.1.one_mem

theorem algebraMap_mem_spanRegularFunctionsOver (L : IntermediateField K Ω) (V : C.CurvePlace₂) (a : Ω) :
    algebraMap Ω C.F a ∈ C.SpanRegularFunctionsOver L V := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a (C.one_mem_spanRegularFunctionsOver L V)

theorem pow_mem_spanRegularFunctionsOver (L : IntermediateField K Ω) (V : C.CurvePlace₂) {x : C.F}
    (hx : x ∈ C.SpanRegularFunctionsOver L V) (n : ℕ) : x ^ n ∈ C.SpanRegularFunctionsOver L V := by
  induction n with
  | zero => rw [pow_zero]; exact C.one_mem_spanRegularFunctionsOver L V
  | succ n ih => rw [pow_succ]; exact C.mul_mem_spanRegularFunctionsOver L V ih hx

theorem mem_place_of_mem_spanRegularFunctionsOver (L : IntermediateField K Ω) (V : C.CurvePlace₂) {x : C.F}
    (hx : x ∈ C.SpanRegularFunctionsOver L V) : x ∈ V.1 := by
  have hle : C.SpanRegularFunctionsOver L V ≤ V.ring := Submodule.span_le.2 fun y hy => hy.2
  exact hle hx

theorem exists_dual_apply_one_eq_one (L : IntermediateField K Ω) : ∃ π : Module.Dual L Ω, π 1 = 1 := by
  obtain ⟨π, hπ⟩ : ∃ π : Module.Dual L Ω, π 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff L (1 : Ω)).1 hcon)
  refine ⟨(π 1)⁻¹ • π, ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hπ]

theorem exists_sub_projection_eq_mul (L : IntermediateField K Ω) (V : C.CurvePlace₂)
    (hLD : ∀ (π : Ω →ₗ[L] L) (n : ℕ) (a : Fin n → Ω) (x : Fin n → C.F),
      (∀ i, x i ∈ C.FunctionSubfieldOver L) → ∑ i, a i • x i = 0 → ∑ i, ((π (a i) : L) : Ω) • x i = 0)
    (π : Module.Dual L Ω) (hπ : π 1 = 1) {f h B : C.F} {a : Ω} (hf : f ∈ C.FunctionSubfieldOver L)
    (hh : h ∈ C.FunctionSubfieldOver L) (hB : B ∈ C.SpanRegularFunctionsOver L V) (hrel : f - algebraMap Ω C.F a = h * B) :
    ∃ B' ∈ C.SpanRegularFunctionsOver L V, f - algebraMap Ω C.F ((π a : L) : Ω) = h * B' := by
  unfold SpanRegularFunctionsOver at hB
  obtain ⟨m, α, u, hu⟩ := Submodule.mem_span_set'.1 hB
  let co : Fin (m + 2) → Ω := Fin.cons 1 (Fin.cons (-a) fun j => -α j)
  let xs : Fin (m + 2) → C.F := Fin.cons f (Fin.cons 1 fun j => h * (u j : C.F))
  have hx : ∀ i, xs i ∈ C.FunctionSubfieldOver L := by
    intro i
    refine Fin.cases hf (fun i => ?_) i
    refine Fin.cases (one_mem _) (fun j => ?_) i
    exact mul_mem hh (u j).2.1
  have h0 : ∑ i, co i • xs i = 0 := by
    simp only [co, xs, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_smul, neg_smul]
    have e : ∑ j, α j • (h * (u j : C.F)) = h * ∑ j, α j • (u j : C.F) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_smul_comm _ _ _).symm
    rw [Finset.sum_neg_distrib, e, hu, Algebra.smul_def, mul_one]
    linear_combination hrel
  have h2 := hLD π _ co xs hx h0
  simp only [co, xs, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hπ, map_neg,
    IntermediateField.coe_neg, neg_smul] at h2
  refine ⟨∑ j, ((π (α j) : L) : Ω) • (u j : C.F), ?_, ?_⟩
  · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (u j).2)
  · have e : ∑ j, ((π (α j) : L) : Ω) • (h * (u j : C.F)) =
        h * ∑ j, ((π (α j) : L) : Ω) • (u j : C.F) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_smul_comm _ _ _).symm
    rw [Finset.sum_neg_distrib, e] at h2
    simp only [IntermediateField.coe_one, Algebra.smul_def, map_one, one_mul] at h2 ⊢
    linear_combination h2

end Cv

end PadicSections.G.ThetaVarieties
