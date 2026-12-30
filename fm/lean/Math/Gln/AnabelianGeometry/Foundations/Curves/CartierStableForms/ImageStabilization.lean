import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.Family
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.MultiplicationByFunction

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section S

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem cartier_iterate_add₂ (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (e : ℕ) : ∀ x y : C.F, (Δ.CartierOperator p)^[e] (x + y) = (Δ.CartierOperator p)^[e] x + (Δ.CartierOperator p)^[e] y := by
  have hca := hCa0 p K k Ω hp hU C hC Δ
  induction e with
  | zero => intro x y; rfl
  | succ e ih =>
    intro x y
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      hca.2.1.1, ih]

theorem cartier_iterate_zero (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (e : ℕ) : (Δ.CartierOperator p)^[e] 0 = 0 := by
  have h := cartier_iterate_add₂ hCa0 hp hU C hC Δ e 0 0
  rw [add_zero] at h
  have : (Δ.CartierOperator p)^[e] 0 + (Δ.CartierOperator p)^[e] 0 = (Δ.CartierOperator p)^[e] 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel this

theorem cartier_iterate_smul (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (e : ℕ) (r : Ω) (y : C.F) :
    (Δ.CartierOperator p)^[e] ((r ^ (p ^ e)) • y) = r • (Δ.CartierOperator p)^[e] y := by
  rw [Algebra.smul_def, Algebra.smul_def, map_pow]
  exact cartier_iterate_pow_mul hCa0 hp hU C hC Δ _ e y

theorem mem_cartier_iterate_image_of_mem_span (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (e : ℕ) (W : Submodule Ω C.F) :
    ∀ z ∈ Submodule.span Ω ((Δ.CartierOperator p)^[e] '' (W : Set C.F)), z ∈ (Δ.CartierOperator p)^[e] '' (W : Set C.F) := by
  have : IsAlgClosed Ω := hU.2.2.1
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact hz
  | zero => exact ⟨0, W.zero_mem, cartier_iterate_zero hCa0 hp hU C hC Δ e⟩
  | add z z' _ _ h1 h2 =>
    obtain ⟨y, hy, rfl⟩ := h1
    obtain ⟨y', hy', rfl⟩ := h2
    exact ⟨y + y', W.add_mem hy hy', cartier_iterate_add₂ hCa0 hp hU C hC Δ e y y'⟩
  | smul r z _ h1 =>
    obtain ⟨y, hy, rfl⟩ := h1
    exact ⟨(r ^ (p ^ e)) • y, W.smul_mem _ hy, cartier_iterate_smul hCa0 hp hU C hC Δ e r y⟩

theorem cartier_iterate_mem_forms_of_mem_pow_smul (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (D : C.Dv) : ∀ (e : ℕ) (y : C.F), y ∈ Δ.FormsWithBoundedPoles (p ^ e • D) → (Δ.CartierOperator p)^[e] y ∈ Δ.FormsWithBoundedPoles D := by
  have hca := hCa0 p K k Ω hp hU C hC Δ
  intro e
  induction e with
  | zero => intro y hy; simpa using hy
  | succ e ih =>
    intro y hy
    rw [Function.iterate_succ_apply]
    apply ih
    apply hca.2.2.2.2.1
    rw [smul_smul, ← pow_succ']
    exact hy

theorem cartier_iterate_image_antitone (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (D : C.Dv) : ∀ e e' : ℕ, e ≤ e' →
    (Δ.CartierOperator p)^[e'] '' (Δ.FormsWithBoundedPoles (p ^ e' • D) : Set C.F) ⊆ (Δ.CartierOperator p)^[e] '' (Δ.FormsWithBoundedPoles (p ^ e • D) : Set C.F) := by
  intro e e' hee'
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hee'
  refine ⟨(Δ.CartierOperator p)^[d] y, ?_, ?_⟩
  · apply cartier_iterate_mem_forms_of_mem_pow_smul hCa0 hp hU C hC Δ (p ^ e • D) d y
    rw [smul_smul, ← pow_add, add_comm]
    exact hy
  · rw [← Function.iterate_add_apply]

theorem cartier_iterate_image_stabilizes (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (D : C.Dv) : ∃ E : ℕ, ∀ e ≥ E,
    (Δ.CartierOperator p)^[e] '' (Δ.FormsWithBoundedPoles (p ^ e • D) : Set C.F) ⊆ StableCartierImage p Δ D := by
  set S : ℕ → Submodule Ω C.F := fun e => Submodule.span Ω ((Δ.CartierOperator p)^[e] '' (Δ.FormsWithBoundedPoles (p ^ e • D) : Set C.F))
    with hS
  have hfinO : FiniteDimensional Ω (Δ.FormsWithBoundedPoles D) := (hC.2.1.1 (Δ.K₀ + D)).1
  have hSle : ∀ e, S e ≤ Δ.FormsWithBoundedPoles D := fun e => by
    rw [hS, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact cartier_iterate_mem_forms_of_mem_pow_smul hCa0 hp hU C hC Δ D e y hy
  have hfin : ∀ e, FiniteDimensional Ω (S e) := fun e =>
    Module.Finite.of_injective (Submodule.inclusion (hSle e)) (Submodule.inclusion_injective _)
  have hSanti : ∀ e e', e ≤ e' → S e' ≤ S e := fun e e' h => Submodule.span_mono
    (cartier_iterate_image_antitone hCa0 hp hU C hC Δ D e e' h)
  have hSimg : ∀ e, ((S e : Set C.F)) = (Δ.CartierOperator p)^[e] '' (Δ.FormsWithBoundedPoles (p ^ e • D) : Set C.F) := fun e =>
    Set.Subset.antisymm (fun z hz => mem_cartier_iterate_image_of_mem_span hCa0 hp hU C hC Δ e _ z hz) Submodule.subset_span
  set m := sInf (Set.range fun e => Module.finrank Ω (S e))
  obtain ⟨E, hE⟩ : m ∈ Set.range fun e => Module.finrank Ω (S e) :=
    Nat.sInf_mem (Set.range_nonempty _)
  have hst : ∀ e ≥ E, S e = S E := by
    intro e he
    apply Submodule.eq_of_le_of_finrank_le (hSanti E e he)
    have h1 : Module.finrank Ω (S E) = m := hE
    rw [h1]
    exact Nat.sInf_le ⟨e, rfl⟩
  refine ⟨E, fun e he => ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  intro e'
  by_cases h : e' ≤ e
  · exact cartier_iterate_image_antitone hCa0 hp hU C hC Δ D e' e h ⟨y, hy, rfl⟩
  · have h' : e ≤ e' := by omega
    have h1 : (Δ.CartierOperator p)^[e] y ∈ (S e' : Set C.F) := by
      rw [hst e' (by omega), ← hst e he]
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    rw [hSimg] at h1
    exact h1

end S

end PadicSections.G.Mv
