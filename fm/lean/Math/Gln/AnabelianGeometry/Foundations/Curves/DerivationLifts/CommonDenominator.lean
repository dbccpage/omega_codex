import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.PBasisSpan

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem mul_mem_span_baseFunctions {x y : C.F} (hx : x ∈ Submodule.span Ω (C.F₀ : Set C.F))
    (hy : y ∈ Submodule.span Ω (C.F₀ : Set C.F)) : x * y ∈ Submodule.span Ω (C.F₀ : Set C.F) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact C.F₀.mul_mem ha hb

def SpanFractionSubfield (C : Cv K Ω) : Subfield C.F where
  carrier := {x | ∃ u ∈ Submodule.span Ω (C.F₀ : Set C.F), ∃ w ∈ Submodule.span Ω (C.F₀ : Set C.F),
    w ≠ 0 ∧ x * w = u}
  mul_mem' := by
    rintro x x' ⟨u, hu, w, hw, hw0, hx⟩ ⟨u', hu', w', hw', hw0', hx'⟩
    exact ⟨u * u', mul_mem_span_baseFunctions hu hu', w * w', mul_mem_span_baseFunctions hw hw', mul_ne_zero hw0 hw0',
      by rw [← hx, ← hx']; ring⟩
  one_mem' := ⟨1, Submodule.subset_span C.F₀.one_mem, 1, Submodule.subset_span C.F₀.one_mem,
    one_ne_zero, one_mul 1⟩
  add_mem' := by
    rintro x x' ⟨u, hu, w, hw, hw0, hx⟩ ⟨u', hu', w', hw', hw0', hx'⟩
    refine ⟨u * w' + u' * w, Submodule.add_mem _ (mul_mem_span_baseFunctions hu hw') (mul_mem_span_baseFunctions hu' hw),
      w * w', mul_mem_span_baseFunctions hw hw', mul_ne_zero hw0 hw0', ?_⟩
    rw [← hx, ← hx']; ring
  zero_mem' := ⟨0, Submodule.zero_mem _, 1, Submodule.subset_span C.F₀.one_mem, one_ne_zero,
    zero_mul 1⟩
  neg_mem' := by
    rintro x ⟨u, hu, w, hw, hw0, hx⟩
    exact ⟨-u, Submodule.neg_mem _ hu, w, hw, hw0, by rw [← hx]; ring⟩
  inv_mem' := by
    rintro x ⟨u, hu, w, hw, hw0, hx⟩
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]
      exact ⟨0, Submodule.zero_mem _, 1, Submodule.subset_span C.F₀.one_mem, one_ne_zero, zero_mul 1⟩
    · have hu0 : u ≠ 0 := by rw [← hx]; exact mul_ne_zero hx0 hw0
      refine ⟨w, hw, u, hu, hu0, ?_⟩
      rw [← hx]; field_simp

theorem mem_spanFractionSubfield (hC : C.IsCurveModel) (x : C.F) : x ∈ SpanFractionSubfield C := by
  have htop := hC.2.2.2.2.1
  have hle : C.FunctionSubfieldOver ⊤ ≤ SpanFractionSubfield C := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · intro f hf
      exact ⟨f, Submodule.subset_span hf, 1, Submodule.subset_span C.F₀.one_mem, one_ne_zero, mul_one f⟩
    · rintro _ ⟨c, -, rfl⟩
      refine ⟨c • 1, Submodule.smul_mem _ c (Submodule.subset_span C.F₀.one_mem), 1,
        Submodule.subset_span C.F₀.one_mem, one_ne_zero, ?_⟩
      rw [mul_one, Algebra.smul_def, mul_one]
  exact hle (htop ▸ Subfield.mem_top x)

theorem exists_common_denominator_span_baseFunctions (hC : C.IsCurveModel) {n : ℕ} (b : Fin n → C.F) :
    ∃ w ∈ Submodule.span Ω (C.F₀ : Set C.F), w ≠ 0 ∧
      ∀ i, b i * w ∈ Submodule.span Ω (C.F₀ : Set C.F) := by
  induction n with
  | zero => exact ⟨1, Submodule.subset_span C.F₀.one_mem, one_ne_zero, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨w, hw, hw0, hb⟩ := ih (fun i => b i.castSucc)
    obtain ⟨u, hu, w', hw', hw0', hx⟩ := mem_spanFractionSubfield hC (b (Fin.last n))
    refine ⟨w * w', mul_mem_span_baseFunctions hw hw', mul_ne_zero hw0 hw0', fun i => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [← mul_assoc, mul_comm _ w, mul_assoc, hx]; exact mul_mem_span_baseFunctions hw hu
    · rw [← mul_assoc]; exact mul_mem_span_baseFunctions (hb i) hw'

end

end PadicSections.G.Mv
