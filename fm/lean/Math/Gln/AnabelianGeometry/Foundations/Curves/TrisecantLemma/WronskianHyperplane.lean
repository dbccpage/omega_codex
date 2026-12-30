import Mathlib

noncomputable section

namespace PadicSections.G.WronskianHyperplane

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem wronskian_vanishes_of_linear_relation (dr : Derivation k F F) (U' : Submodule k F) (α β : F) (h0 : α ≠ 0 ∨ β ≠ 0)
    (h : ∀ u ∈ U', α * u + β * dr u = 0) : ∀ u ∈ U', ∀ u' ∈ U', u * dr u' = u' * dr u := by
  intro u hu u' hu'
  have h1 := h u hu
  have h2 := h u' hu'
  by_cases hβ : β = 0
  · have hα : α ≠ 0 := h0.resolve_right (not_not.mpr hβ)
    subst hβ
    have : u = 0 := by
      have : α * u = 0 := by simpa using h1
      exact (mul_eq_zero.mp this).resolve_left hα
    subst this
    simp
  · apply mul_left_cancel₀ hβ
    linear_combination u * h2 - u' * h1

theorem finrank_ker_map (U : Submodule k F) [FiniteDimensional k U] (c : U →ₗ[k] k) (hc : c ≠ 0) :
    Module.finrank k ((LinearMap.ker c).map U.subtype) + 1 = Module.finrank k U := by
  have e1 : Module.finrank k ((LinearMap.ker c).map U.subtype) = Module.finrank k (LinearMap.ker c) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype U.injective_subtype _)).symm
  have hr : LinearMap.range c = ⊤ := by
    obtain ⟨v, hv⟩ : ∃ v, c v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hc (LinearMap.ext hcon)
    rw [eq_top_iff]
    intro a _
    refine ⟨(a / c v) • v, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  have h2 := LinearMap.finrank_range_add_finrank_ker c
  rw [hr, finrank_top, Module.finrank_self] at h2
  omega

theorem g_of_fun (dr : Derivation k F F) (U : Submodule k F) [FiniteDimensional k U]
    (c : U →ₗ[k] k) (hc : c ≠ 0) (α β : F) (h : ∀ u : U, algebraMap k F (c u) = α * u + β * dr u) :
    ∃ U' : Submodule k F, U' ≤ U ∧ Module.finrank k U' + 1 = Module.finrank k U ∧
      ∀ u ∈ U', ∀ u' ∈ U', u * dr u' = u' * dr u := by
  refine ⟨(LinearMap.ker c).map U.subtype, ?_, finrank_ker_map U c hc, ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact w.2
  · apply wronskian_vanishes_of_linear_relation dr _ α β
    · by_contra hcon
      push Not at hcon
      apply hc
      ext u
      have := h u
      rw [hcon.1, hcon.2, zero_mul, zero_mul, add_zero] at this
      simpa using this
    · rintro _ ⟨w, hw, rfl⟩
      rw [Submodule.subtype_apply, ← h w]
      simp [LinearMap.mem_ker.mp hw]

theorem g_of_all (dr : Derivation k F F) (U : Submodule k F) [FiniteDimensional k U]
    (hpos : 0 < Module.finrank k U) (hW : ∀ u ∈ U, ∀ u' ∈ U, u * dr u' = u' * dr u) :
    ∃ U' : Submodule k F, U' ≤ U ∧ Module.finrank k U' + 1 = Module.finrank k U ∧
      ∀ u ∈ U', ∀ u' ∈ U', u * dr u' = u' * dr u := by
  let b := Module.finBasis k U
  let c : U →ₗ[k] k := b.coord ⟨0, hpos⟩
  have hc : c ≠ 0 := by
    intro h0
    have := LinearMap.congr_fun h0 (b ⟨0, hpos⟩)
    simp [c] at this
  refine ⟨(LinearMap.ker c).map U.subtype, ?_, finrank_ker_map U c hc, ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact w.2
  · rintro _ ⟨w, -, rfl⟩ _ ⟨w', -, rfl⟩
    exact hW _ w.2 _ w'.2

end PadicSections.G.WronskianHyperplane
