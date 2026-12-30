import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameRelation.KummerGeneratorStatement

noncomputable section

namespace PadicSections
namespace G

theorem constantCharacterHasKummerGenerator_holds : ConstantCharacterHasKummerGenerator := by
  classical
  intro p E _ ψ hmul hne hk hN
  obtain ⟨N, hNo, hN1⟩ := hN
  have hNn : (N : Set (HE.GK E)) ∈ nhds (1 : HE.GK E) := hNo.mem_nhds N.one_mem
  obtain ⟨E0, hE0, hfix⟩ := (krullTopology_mem_nhds_one_iff E (HE.Cl E) _).mp hNn
  let res : HE.GK E → (E0 →ₐ[E] HE.Cl E) := fun σ => (σ : HE.Cl E →ₐ[E] HE.Cl E).comp E0.val
  have hres : ∀ σ τ : HE.GK E, res σ = res τ → σ⁻¹ * τ ∈ N := by
    intro σ τ h
    apply hfix
    show σ⁻¹ * τ ∈ E0.fixingSubgroup
    refine (IntermediateField.mem_fixingSubgroup_iff E0 _).mpr ?_
    intro x hx
    have h1 : σ x = τ x := congrArg (fun f => f ⟨x, hx⟩) h
    rw [AlgEquiv.mul_apply, ← h1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hgeoInv : ∀ σ : HE.GK E, IsTrivialOnConstants p σ → IsTrivialOnConstants p σ⁻¹ := by
    intro σ hσ c hc
    have h1 := hσ _ (galois_apply_of_mem_kSet p σ⁻¹ hc)
    have h2 : σ (σ⁻¹ c) = c := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    rw [h2] at h1; exact h1.symm
  have hwd : ∀ σ τ : HE.GK E, IsTrivialOnConstants p σ → IsTrivialOnConstants p τ → res σ = res τ → ψ σ = ψ τ := by
    intro σ τ hσ hτ h
    have h1 := hN1 _ (hres σ τ h)
    have h2 : τ = σ * (σ⁻¹ * τ) := by group
    rw [h2, hmul _ _ hσ (isTrivialOnConstants_mul p _ _ (hgeoInv σ hσ) hτ), h1, mul_one]
  let S : Finset (E0 →ₐ[E] HE.Cl E) :=
    Finset.univ.filter (fun f => ∃ σ, IsTrivialOnConstants p σ ∧ res σ = f)
  let Ψ : (E0 →ₐ[E] HE.Cl E) → HE.Cl E := fun f =>
    if h : ∃ σ, IsTrivialOnConstants p σ ∧ res σ = f then ψ (Classical.choose h) else 1
  have hΨ : ∀ σ : HE.GK E, IsTrivialOnConstants p σ → Ψ (res σ) = ψ σ := by
    intro σ hσ
    have h : ∃ σ', IsTrivialOnConstants p σ' ∧ res σ' = res σ := ⟨σ, hσ, rfl⟩
    simp only [Ψ, dif_pos h]
    exact hwd _ _ (Classical.choose_spec h).1 hσ (Classical.choose_spec h).2
  have hΨ0 : ∀ f ∈ S, Ψ f ≠ 0 := by
    intro f hf
    obtain ⟨σ, hσ, rfl⟩ := (Finset.mem_filter.mp hf).2
    rw [hΨ σ hσ]; exact hne σ hσ
  have hgeo1 : IsTrivialOnConstants p (1 : HE.GK E) := fun c _ => rfl
  have hS1 : res 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, hgeo1, rfl⟩
  have hli : LinearIndependent (HE.Cl E) (fun f : E0 →ₐ[E] HE.Cl E => (⇑f : E0 → HE.Cl E)) := by
    have h1 := linearIndependent_monoidHom E0 (HE.Cl E)
    have h2 := h1.comp (fun f : E0 →ₐ[E] HE.Cl E => (f : E0 →* HE.Cl E))
      (fun f g h => AlgHom.ext fun x => DFunLike.congr_fun h x)
    exact h2
  obtain ⟨y, hy⟩ : ∃ y : E0, ∑ f ∈ S, (Ψ f)⁻¹ * f y ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := (linearIndependent_iff'.mp hli) S (fun f => (Ψ f)⁻¹) (by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hall x)
    exact inv_ne_zero (hΨ0 _ hS1) (h1 _ hS1)
  refine ⟨∑ f ∈ S, (Ψ f)⁻¹ * f y, hy, ?_⟩
  intro τ hτ
  let Tτ : (E0 →ₐ[E] HE.Cl E) → (E0 →ₐ[E] HE.Cl E) := fun f => (τ : HE.Cl E →ₐ[E] HE.Cl E).comp f
  let Tτ' : (E0 →ₐ[E] HE.Cl E) → (E0 →ₐ[E] HE.Cl E) :=
    fun f => ((τ⁻¹ : HE.GK E) : HE.Cl E →ₐ[E] HE.Cl E).comp f
  have hT : ∀ σ : HE.GK E, Tτ (res σ) = res (τ * σ) := fun σ => AlgHom.ext fun x => rfl
  have hT' : ∀ σ : HE.GK E, Tτ' (res σ) = res (τ⁻¹ * σ) := fun σ => AlgHom.ext fun x => rfl
  have hτk : ∀ f ∈ S, τ (Ψ f)⁻¹ = (Ψ f)⁻¹ := by
    intro f hf
    obtain ⟨σ, hσ, rfl⟩ := (Finset.mem_filter.mp hf).2
    rw [map_inv₀, hΨ σ hσ, hτ _ (hk σ hσ)]
  have hsum : ∑ f ∈ S, (Ψ f)⁻¹ * f y = ∑ f ∈ S, (Ψ (Tτ f))⁻¹ * (Tτ f) y := by
    symm
    apply Finset.sum_nbij' Tτ Tτ'
    · intro f hf; obtain ⟨σ, hσ, rfl⟩ := (Finset.mem_filter.mp hf).2
      rw [hT]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, isTrivialOnConstants_mul p _ _ hτ hσ, rfl⟩
    · intro f hf; obtain ⟨σ, hσ, rfl⟩ := (Finset.mem_filter.mp hf).2
      rw [hT']
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, _, isTrivialOnConstants_mul p _ _ (hgeoInv τ hτ) hσ, rfl⟩
    · intro f hf; obtain ⟨σ, hσ, rfl⟩ := (Finset.mem_filter.mp hf).2
      rw [hT, hT', inv_mul_cancel_left]
    · intro f hf; obtain ⟨σ, hσ, rfl⟩ := (Finset.mem_filter.mp hf).2
      rw [hT', hT, mul_inv_cancel_left]
    · intro f hf; rfl
  have hexp : τ (∑ f ∈ S, (Ψ f)⁻¹ * f y) = ∑ f ∈ S, (Ψ f)⁻¹ * (Tτ f) y := by
    rw [map_sum]; refine Finset.sum_congr rfl (fun f hf => ?_)
    rw [map_mul, hτk f hf]; rfl
  rw [hexp]
  conv_rhs => rw [hsum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun f hf => ?_)
  obtain ⟨σ, hσ, rfl⟩ := (Finset.mem_filter.mp hf).2
  rw [hT, hΨ _ (isTrivialOnConstants_mul p _ _ hτ hσ), hΨ σ hσ, hmul _ _ hτ hσ, mul_inv,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hne τ hτ), one_mul]

end G
end PadicSections
