import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HS
open Hk
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Γ →* Module.End ℂ V}

def pr2 (ρ : Γ →* Module.End ℂ V) : Γ →* Module.End ℂ (V × V) where
  toFun g := (ρ g).prodMap (ρ g)
  map_one' := LinearMap.ext fun z => by simp
  map_mul' g h := LinearMap.ext fun z => by simp

theorem prodRepresentation_apply (g : Γ) (z : V × V) : pr2 ρ g z = (ρ g z.1, ρ g z.2) := rfl

theorem mk_mem_fixedVectors_prodRepresentation {a b : V} (ha : a ∈ subgroupFixedVectors K ρ) (hb : b ∈ subgroupFixedVectors K ρ) :
    (a, b) ∈ subgroupFixedVectors K (pr2 ρ) :=
  mem_subgroupFixedVectors₂.2 fun c hc => by rw [prodRepresentation_apply]; simp [mem_subgroupFixedVectors₂.1 ha c hc, mem_subgroupFixedVectors₂.1 hb c hc]

theorem hk2 {φ : Γ → ℤ} (hφ : HFn K φ) (z : V × V) :
    hk K (pr2 ρ) φ z = (hk K ρ φ z.1, hk K ρ φ z.2) := by
  have hA : ∀ δ ∉ sup hφ, φ δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hφ).2 h')
  rw [hk_apply_eq_sum_of_support_subset φ _ hA, hk_apply_eq_sum_of_support_subset φ _ hA, hk_apply_eq_sum_of_support_subset φ _ hA]
  refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum, prodRepresentation_apply]

theorem hk_mem {M : Submodule ℂ V} (hM : IsStableSubmodule₁₂ ρ M) {φ : Γ → ℤ} (hφ : HFn K φ) {x : V} (hx : x ∈ M) :
    hk K ρ φ x ∈ M := by
  rw [hk_eq hφ, LinearMap.sum_apply]
  exact sum_mem fun δ _ => by
    rw [LinearMap.smul_apply]; exact M.toAddSubgroup.zsmul_mem (hM _ _ hx) _

def Irr (ρ : Γ →* Module.End ℂ V) (P : Submodule ℂ V) : Prop :=
  P ≠ ⊥ ∧ IsStableSubmodule₁₂ ρ P ∧ ∀ P' ≤ P, IsStableSubmodule₁₂ ρ P' → P' = ⊥ ∨ P' = P

theorem simple [TopologicalSpace Γ] [IsTopologicalGroup Γ] (hKo : IsOpen (K : Set Γ))
    (hKc : IsCompact (K : Set Γ)) {P : Submodule ℂ V} (hP : Irr ρ P) {W : Submodule ℂ V}
    (hW : W ≤ P ⊓ subgroupFixedVectors K ρ) (hst : ∀ φ, HFn K φ → ∀ x ∈ W, hk K ρ φ x ∈ W) :
    W = ⊥ ∨ W = P ⊓ subgroupFixedVectors K ρ := by
  by_cases h0 : W = ⊥
  · exact Or.inl h0
  refine Or.inr (le_antisymm hW ?_)
  have hle : orb ρ W ≤ P := orb_le hP.2.1 (hW.trans inf_le_left)
  have hne : orb ρ W ≠ ⊥ := fun h => h0 (le_bot_iff.1 (h ▸ le_orb W))
  have he := (hP.2.2 _ hle (orb_st W)).resolve_left hne
  have hk' := key hKo hKc (hW.trans inf_le_right) hst
  rwa [he] at hk'

theorem goursat {P P' : Submodule ℂ V} (hP : Irr ρ P) (hP' : Irr ρ P') {Q : Submodule ℂ (V × V)}
    (hQ : IsStableSubmodule₁₂ (pr2 ρ) Q) (hle : ∀ z ∈ Q, z.1 ∈ P ∧ z.2 ∈ P') (h1 : ∃ z ∈ Q, z.1 ≠ 0)
    (h2 : ∃ z ∈ Q, z.2 ≠ 0) (h3 : ∀ f : V, (f, (0 : V)) ∈ Q → f = 0)
    (h4 : ∀ f : V, ((0 : V), f) ∈ Q → f = 0) :
    ∃ Φ : P ≃ₗ[ℂ] P', ∀ g (f f' : P), (f' : V) = ρ g f → (Φ f' : V) = ρ g (Φ f) := by
  have hA : Q.map (LinearMap.fst ℂ V V) = P := by
    refine (hP.2.2 _ ?_ ?_).resolve_left ?_
    · rintro _ ⟨z, hz, rfl⟩; exact (hle z hz).1
    · rintro g _ ⟨z, hz, rfl⟩; exact ⟨_, hQ g z hz, rfl⟩
    · obtain ⟨z, hz, h⟩ := h1
      intro hb
      have : z.1 ∈ Q.map (LinearMap.fst ℂ V V) := ⟨z, hz, rfl⟩
      rw [hb] at this
      exact h ((Submodule.mem_bot ℂ).1 this)
  have hB : Q.map (LinearMap.snd ℂ V V) = P' := by
    refine (hP'.2.2 _ ?_ ?_).resolve_left ?_
    · rintro _ ⟨z, hz, rfl⟩; exact (hle z hz).2
    · rintro g _ ⟨z, hz, rfl⟩; exact ⟨_, hQ g z hz, rfl⟩
    · obtain ⟨z, hz, h⟩ := h2
      intro hb
      have : z.2 ∈ Q.map (LinearMap.snd ℂ V V) := ⟨z, hz, rfl⟩
      rw [hb] at this
      exact h ((Submodule.mem_bot ℂ).1 this)
  let p₁ : Q →ₗ[ℂ] P := LinearMap.codRestrict P ((LinearMap.fst ℂ V V).comp Q.subtype)
    fun z => (hle z z.2).1
  let p₂ : Q →ₗ[ℂ] P' := LinearMap.codRestrict P' ((LinearMap.snd ℂ V V).comp Q.subtype)
    fun z => (hle z z.2).2
  have i₁ : Function.Injective p₁ := by
    refine (injective_iff_map_eq_zero p₁).2 fun z hz => ?_
    have e1 : (z : V × V).1 = 0 := congrArg Subtype.val hz
    have hm : ((0 : V), (z : V × V).2) ∈ Q := by
      have := z.2
      rwa [← e1]
    exact Subtype.ext (Prod.ext e1 (h4 _ hm))
  have i₂ : Function.Injective p₂ := by
    refine (injective_iff_map_eq_zero p₂).2 fun z hz => ?_
    have e1 : (z : V × V).2 = 0 := congrArg Subtype.val hz
    have hm : ((z : V × V).1, (0 : V)) ∈ Q := by
      have := z.2
      rwa [← e1]
    exact Subtype.ext (Prod.ext (h3 _ hm) e1)
  have s₁ : Function.Surjective p₁ := by
    rintro ⟨f, hf⟩
    rw [← hA] at hf
    obtain ⟨z, hz, rfl⟩ := hf
    exact ⟨⟨z, hz⟩, rfl⟩
  have s₂ : Function.Surjective p₂ := by
    rintro ⟨f, hf⟩
    rw [← hB] at hf
    obtain ⟨z, hz, rfl⟩ := hf
    exact ⟨⟨z, hz⟩, rfl⟩
  let e₁ := LinearEquiv.ofBijective p₁ ⟨i₁, s₁⟩
  let e₂ := LinearEquiv.ofBijective p₂ ⟨i₂, s₂⟩
  refine ⟨e₁.symm.trans e₂, fun g f f' h => ?_⟩
  obtain ⟨z, rfl⟩ := e₁.surjective f
  have hz' : pr2 ρ g (z : V × V) ∈ Q := hQ g _ z.2
  have e : e₁.symm f' = ⟨_, hz'⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext h
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, e]
  rfl

end HS
end UnitarySimilitudeShimura
