import Mathlib

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
open Module
noncomputable section

section
variable {K : Type} [Field K]

def finLinearCombination {X : Type} [AddCommGroup X] [Module K X] {k : ℕ} (v : Fin k → X) : (Fin k → K) →ₗ[K] X where
  toFun a := ∑ s, a s • v s
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' m a := by simp [Finset.smul_sum, smul_smul]

theorem finLinearCombination_apply {X : Type} [AddCommGroup X] [Module K X] {k : ℕ} (v : Fin k → X) (a : Fin k → K) :
    finLinearCombination v a = ∑ s, a s • v s := rfl

theorem finrank_range_comp_add_le_of_comp_eq_zero {A B C Y : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [FiniteDimensional K B] [AddCommGroup C] [Module K C] [AddCommGroup Y] [Module K Y]
    (f : A →ₗ[K] B) (D : B →ₗ[K] C) (h : Y →ₗ[K] A) (hz : ∀ y, D (f (h y)) = 0) :
    finrank K (LinearMap.range (D ∘ₗ f)) + finrank K (LinearMap.range (f ∘ₗ h)) ≤
      finrank K (LinearMap.range f) := by
  have e1 := LinearMap.finrank_range_add_finrank_ker (D.domRestrict (LinearMap.range f))
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp] at e1
  have hle : LinearMap.range (f ∘ₗ h) ≤ LinearMap.range f := by
    rintro _ ⟨y, rfl⟩
    exact ⟨h y, rfl⟩
  have e2 : finrank K ((LinearMap.range (f ∘ₗ h)).comap (LinearMap.range f).subtype) =
      finrank K (LinearMap.range (f ∘ₗ h)) :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
  have e3 : (LinearMap.range (f ∘ₗ h)).comap (LinearMap.range f).subtype ≤
      LinearMap.ker (D.domRestrict (LinearMap.range f)) := by
    rintro ⟨x, hx⟩ hx'
    obtain ⟨y, hy⟩ := hx'
    have hy' : f (h y) = x := hy
    show D x = 0
    rw [← hy']
    exact hz y
  have e4 := Submodule.finrank_mono e3
  omega

theorem le_finrank_add_one_of_ker_le {n : ℕ} (φ : (Fin n → K) →ₗ[K] K) (S : Submodule K (Fin n → K))
    (hS : LinearMap.ker φ ≤ S) : n ≤ finrank K S + 1 := by
  have e1 := LinearMap.finrank_range_add_finrank_ker φ
  have e2 : finrank K (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    simpa using this
  have e3 := Submodule.finrank_mono hS
  simp only [Module.finrank_fin_fun] at e1
  omega

theorem finrank_add_le_of_le_ker_of_surjective {A B : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [FiniteDimensional K A] (f : A →ₗ[K] B) (hf : Function.Surjective f) (S : Submodule K A)
    (hS : S ≤ LinearMap.ker f) : finrank K S + finrank K B ≤ finrank K A := by
  have e1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.2 hf, finrank_top] at e1
  have := Submodule.finrank_mono hS
  omega

theorem succ_le_finrank_range_add_of_ker_le_range {X : Type} [AddCommGroup X] [Module K X] {k R : ℕ} (M : (Fin k → K) →ₗ[K] X)
    (δ : (Fin R → K) →ₗ[K] (Fin k → K)) (hR : 0 < R) (h1 : δ (fun _ => 1) = 0)
    (hker : LinearMap.ker M ≤ LinearMap.range δ) : k + 1 ≤ finrank K (LinearMap.range M) + R := by
  have e1 := LinearMap.finrank_range_add_finrank_ker M
  have e2 := LinearMap.finrank_range_add_finrank_ker δ
  have e3 := Submodule.finrank_mono hker
  simp only [Module.finrank_fin_fun] at e1 e2
  have e4 : 1 ≤ finrank K (LinearMap.ker δ) := by
    by_contra hc
    have h0 : finrank K (LinearMap.ker δ) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at h0
    have hm : (fun _ => (1 : K)) ∈ LinearMap.ker δ := h1
    rw [h0, Submodule.mem_bot] at hm
    have := congrFun hm ⟨0, hR⟩
    simp at this
  omega

theorem finrank_range_finLinearCombination_le_of_nondegenerate {X : Type} [AddCommGroup X] [Module K X] [FiniteDimensional K X] {k : ℕ}
    (ω : X →ₗ[K] X →ₗ[K] K) (hnd : ∀ m, (∀ l, ω l m = 0) → m = 0) (la : Fin k → X) :
    finrank K (LinearMap.range (finLinearCombination (K := K) la)) ≤
      finrank K (LinearMap.range (LinearMap.pi fun s => ω.flip (la s))) := by
  set N : X →ₗ[K] (Fin k → K) := LinearMap.pi fun s => ω.flip (la s) with hN
  have hinj : Function.Injective ω.flip := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    exact hnd m fun l => by simpa using LinearMap.congr_fun hm l
  have hle : LinearMap.range (ω.flip ∘ₗ finLinearCombination (K := K) la) ≤ LinearMap.range N.dualMap := by
    rintro _ ⟨a, rfl⟩
    refine ⟨∑ s, a s • LinearMap.proj s, ?_⟩
    ext l
    simp [hN, finLinearCombination, map_sum, map_smul, LinearMap.dualMap_apply]
  have e1 : finrank K (LinearMap.range (ω.flip ∘ₗ finLinearCombination (K := K) la)) = finrank K (LinearMap.range (finLinearCombination (K := K) la)) := by
    rw [LinearMap.range_comp]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm
  have e2 := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range] at e2
  omega

theorem orthogonal_ker_spanned_of_finrank_le {X : Type} [AddCommGroup X] [Module K X] [FiniteDimensional K X] {k : ℕ}
    (ω : X →ₗ[K] X →ₗ[K] K) (hnd : ∀ m, (∀ l, ω l m = 0) → m = 0) (la : Fin k → X)
    (Ev : X →ₗ[K] (Fin k → K)) (hN : ∀ l, Ev l = 0 → ∀ s, ω l (la s) = 0)
    (hrk : finrank K (LinearMap.range Ev) ≤ finrank K (LinearMap.range (finLinearCombination (K := K) la)))
    (m : X) (hm : ∀ l, Ev l = 0 → ω l m = 0) : ∃ b : Fin k → K, m = ∑ s, b s • la s := by
  classical
  set N : X →ₗ[K] (Fin k → K) := LinearMap.pi fun s => ω.flip (la s) with hNd
  have hd : finrank K (LinearMap.range (finLinearCombination (K := K) la)) ≤ finrank K (LinearMap.range N) :=
    finrank_range_finLinearCombination_le_of_nondegenerate ω hnd la
  have hNl : ∀ l s, N l s = ω l (la s) := fun l s => rfl
  have hle : LinearMap.ker Ev ≤ LinearMap.ker N := by
    intro l hl
    have hl' : Ev l = 0 := hl
    show N l = 0
    funext s
    rw [hNl]
    exact hN l hl' s
  have e1 := LinearMap.finrank_range_add_finrank_ker Ev
  have e2 := LinearMap.finrank_range_add_finrank_ker N
  have heq : LinearMap.ker Ev = LinearMap.ker N :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hφ : ω.flip m ∈ (LinearMap.ker N).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro l hl
    rw [← heq] at hl
    simpa using hm l hl
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  refine ⟨fun s => ψ (fun j => if s = j then 1 else 0), ?_⟩
  have key : ∀ l, ω l (m - ∑ s, ψ (fun j => if s = j then 1 else 0) • la s) = 0 := by
    intro l
    have e3 : ω l m = ψ (N l) := by
      have h4 := LinearMap.congr_fun hψ l
      rw [LinearMap.dualMap_apply, LinearMap.flip_apply] at h4
      exact h4.symm
    rw [map_sub, map_sum, e3, LinearMap.pi_apply_eq_sum_univ ψ (N l)]
    simp only [map_smul, hNl, smul_eq_mul]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun s _ => by ring
  exact sub_eq_zero.1 (hnd _ key)
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount
