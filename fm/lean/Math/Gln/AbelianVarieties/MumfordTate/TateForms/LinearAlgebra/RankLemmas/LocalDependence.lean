import Mathlib

namespace MumfordTateTateForms.LU

theorem LUNLd_key {K V U W : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (T : V →ₗ[K] U →ₗ[K] W) (θ : U)
    (hmax : ∀ θ' : U, Module.finrank K (LinearMap.range (T.flip θ')) ≤
      Module.finrank K (LinearMap.range (T.flip θ)))
    (c₀ : V) (hc₀ : T c₀ θ = 0) (θ' : U) : T c₀ θ' ∈ LinearMap.range (T.flip θ) := by
  classical
  by_contra hw
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl (LinearMap.ker (T.flip θ))
  let A : (P × K) →ₗ[K] W :=
    LinearMap.coprod ((T.flip θ).comp P.subtype) (LinearMap.toSpanSingleton K W (T c₀ θ'))
  let C : (P × K) →ₗ[K] W := LinearMap.coprod ((T.flip θ').comp P.subtype) 0
  have hA : LinearMap.ker A = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨p, b⟩ hpb
    simp only [A, LinearMap.coprod_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.flip_apply, LinearMap.toSpanSingleton_apply] at hpb
    have hb : b = 0 := by
      by_contra hb
      apply hw
      refine ⟨-(b⁻¹) • (p : V), ?_⟩
      have e : T p θ = -(b • T c₀ θ') := eq_neg_of_add_eq_zero_left hpb
      rw [LinearMap.flip_apply, map_smul, LinearMap.smul_apply, e, smul_neg, neg_smul, neg_neg,
        smul_smul, inv_mul_cancel₀ hb, one_smul]
    subst hb
    rw [zero_smul, add_zero] at hpb
    have hp : (p : V) ∈ LinearMap.ker (T.flip θ) := by
      rw [LinearMap.mem_ker, LinearMap.flip_apply]; exact hpb
    have hp0 : (p : V) = 0 := (Submodule.disjoint_def.mp hP.disjoint) _ hp p.2
    ext
    · exact hp0
    · rfl
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective A hA
  obtain ⟨μ, hμ⟩ := (Module.End.finite_hasEigenvalue (L ∘ₗ C)).infinite_compl.nonempty
  let Ψ : (P × K) →ₗ[K] W := C - μ • A
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    apply hμ
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨?_, hx0⟩)
    rw [Module.End.mem_eigenspace_iff]
    have h1 : L (Ψ x) = 0 := by rw [hx, map_zero]
    have h2 : L (A x) = x := by rw [← LinearMap.comp_apply, hL, LinearMap.id_apply]
    simp only [Ψ, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, h2] at h1
    rw [LinearMap.comp_apply]
    exact sub_eq_zero.mp h1
  have hrange : LinearMap.range Ψ ≤ LinearMap.range (T.flip (θ' - μ • θ)) := by
    rintro _ ⟨⟨p, b⟩, rfl⟩
    refine ⟨(p : V) - (μ * b) • c₀, ?_⟩
    simp only [Ψ, A, C, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.coprod_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.flip_apply,
      LinearMap.toSpanSingleton_apply, LinearMap.zero_apply, add_zero, map_sub, map_smul, hc₀]
    simp only [smul_zero, sub_zero]
    module
  have e1 : Module.finrank K (LinearMap.range Ψ) = Module.finrank K P + 1 := by
    rw [LinearMap.finrank_range_of_inj hΨ, Module.finrank_prod, Module.finrank_self]
  have e2 := Submodule.finrank_add_eq_of_isCompl hP
  have e3 := LinearMap.finrank_range_add_finrank_ker (T.flip θ)
  have e4 := Submodule.finrank_mono hrange
  have e5 := hmax (θ' - μ • θ)
  omega

theorem loc_dep {K V U W : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (T : V →ₗ[K] U →ₗ[K] W)
    (h : ∀ c ≠ 0, Module.finrank K V ≤ Module.finrank K (LinearMap.range (T c))) : ∃ θ, ∀ c, T c θ = 0 → c = 0 := by
  classical
  let r : U → ℕ := fun θ => Module.finrank K (LinearMap.range (T.flip θ))
  have hfin : (Set.range r).Finite := (Set.finite_Iic (Module.finrank K V)).subset (by
    rintro _ ⟨θ, rfl⟩
    exact LinearMap.finrank_range_le _)
  obtain ⟨θ, hθ⟩ := (Set.range_nonempty r).csSup_mem hfin
  have hmax : ∀ θ', r θ' ≤ r θ := fun θ' => by
    rw [hθ]; exact le_csSup hfin.bddAbove ⟨θ', rfl⟩
  refine ⟨θ, fun c hc => ?_⟩
  by_contra hc0
  have hsub : LinearMap.range (T c) ≤ LinearMap.range (T.flip θ) := by
    rintro _ ⟨θ', rfl⟩
    exact LUNLd_key T θ hmax c hc θ'
  have h1 := h c hc0
  have h2 := Submodule.finrank_mono hsub
  have h3 := LinearMap.finrank_range_add_finrank_ker (T.flip θ)
  have h4 : Module.finrank K (LinearMap.ker (T.flip θ)) ≠ 0 := by
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    have hk : c ∈ LinearMap.ker (T.flip θ) := by
      rw [LinearMap.mem_ker, LinearMap.flip_apply]; exact hc
    rw [h0, Submodule.mem_bot] at hk
    exact hc0 hk
  omega

end MumfordTateTateForms.LU
