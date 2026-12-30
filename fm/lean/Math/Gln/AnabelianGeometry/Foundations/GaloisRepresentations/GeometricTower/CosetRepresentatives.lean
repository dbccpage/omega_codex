import Mathlib

namespace PadicSections
namespace G

theorem exists_quotient_representatives_conj {G : Type} [Group G] (H G0 : Subgroup G) [H.Normal] [G0.Normal] [H.FiniteIndex]
    (ph0 : G) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (lift : Γ → G) (σΓ : Γ ≃* Γ),
      (∀ γ, lift γ ∈ G0) ∧ (∀ σ ∈ G0, ∃ γ, (lift γ)⁻¹ * σ ∈ H ⊓ G0) ∧
      (∀ γ δ, (lift γ)⁻¹ * lift δ ∈ H ⊓ G0 → γ = δ) ∧
      (∀ γ δ, (lift (γ * δ))⁻¹ * (lift γ * lift δ) ∈ H ⊓ G0) ∧
      (∀ γ, (lift (σΓ γ))⁻¹ * (ph0 * lift γ * ph0⁻¹) ∈ H ⊓ G0) := by
  classical
  let N : Subgroup G0 := H.subgroupOf G0
  have : N.Normal := Subgroup.normal_subgroupOf
  have : Finite (G0 ⧸ N) := inferInstance
  letI : Fintype (G0 ⧸ N) := Fintype.ofFinite _
  let e : G0 ≃* G0 :=
    { toFun := fun x => ⟨ph0 * x * ph0⁻¹, ‹G0.Normal›.conj_mem _ x.2 ph0⟩
      invFun := fun x => ⟨ph0⁻¹ * x * ph0, by
        simpa using ‹G0.Normal›.conj_mem _ x.2 ph0⁻¹⟩
      left_inv := fun x => by ext; simp [mul_assoc]
      right_inv := fun x => by ext; simp [mul_assoc]
      map_mul' := fun x y => by ext; simp [mul_assoc] }
  have he : N.map (e : G0 →* G0) = N := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      show ((ph0 * (y : G) * ph0⁻¹ : G)) ∈ H
      exact ‹H.Normal›.conj_mem _ hy ph0
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      show ((ph0⁻¹ * (x : G) * ph0 : G)) ∈ H
      simpa using ‹H.Normal›.conj_mem _ hx ph0⁻¹
  let σΓ : (G0 ⧸ N) ≃* (G0 ⧸ N) := QuotientGroup.congr N N e he
  let lift : G0 ⧸ N → G := fun γ => ((γ.out : G0) : G)
  have key : ∀ x : G0, (((QuotientGroup.mk x : G0 ⧸ N).out : G0) : G)⁻¹ * (x : G) ∈ H := by
    intro x
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N x
    rw [hh]
    simpa using H.inv_mem h.2
  have memH : ∀ a b : G0, (QuotientGroup.mk a : G0 ⧸ N) = QuotientGroup.mk b → (a : G)⁻¹ * b ∈ H := by
    intro a b h
    have := QuotientGroup.eq.1 h
    simpa [N, Subgroup.mem_subgroupOf] using this
  have hl : ∀ γ : G0 ⧸ N, lift γ ∈ G0 := fun γ => γ.out.2
  refine ⟨G0 ⧸ N, inferInstance, inferInstance, lift, σΓ, hl, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    refine ⟨QuotientGroup.mk ⟨σ, hσ⟩, key ⟨σ, hσ⟩, ?_⟩
    exact G0.mul_mem (G0.inv_mem (hl _)) hσ
  · intro γ δ h
    rw [← QuotientGroup.out_eq' γ, ← QuotientGroup.out_eq' δ]
    apply QuotientGroup.eq.2
    simpa [N, Subgroup.mem_subgroupOf] using h.1
  · intro γ δ
    refine ⟨?_, G0.mul_mem (G0.inv_mem (hl _)) (G0.mul_mem (γ.out).2 (δ.out).2)⟩
    have h1 : (QuotientGroup.mk (γ.out * δ.out) : G0 ⧸ N) = γ * δ := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
    have := memH ((γ * δ).out) (γ.out * δ.out) (by rw [QuotientGroup.out_eq', h1])
    simpa using this
  · intro γ
    refine ⟨?_, G0.mul_mem (G0.inv_mem (hl _))
      (‹G0.Normal›.conj_mem _ (γ.out).2 ph0)⟩
    have h1 : σΓ γ = QuotientGroup.mk (e γ.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' γ]
      exact QuotientGroup.congr_mk N N e he _
    have := memH ((σΓ γ).out) (e γ.out) (by rw [QuotientGroup.out_eq', h1])
    simpa [e] using this

end G
end PadicSections
