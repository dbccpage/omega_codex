import Mathlib

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.RegularSingularSolutions
noncomputable section
open Module

variable {K M V : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup V] [Module K V]

def del_F (g : ℕ → M →ₗ[K] V) (j : ℕ) : Submodule K M := ⨅ k ∈ Finset.range j, LinearMap.ker (g k)

theorem mem_vanishingFiltration_iff (g : ℕ → M →ₗ[K] V) (j : ℕ) (x : M) : x ∈ del_F g j ↔ ∀ k < j, g k x = 0 := by
  simp [del_F, Submodule.mem_iInf]

theorem del_F_zero (g : ℕ → M →ₗ[K] V) : del_F g 0 = ⊤ := by
  ext x; simp [mem_vanishingFiltration_iff]

theorem del_F_succ (g : ℕ → M →ₗ[K] V) (j : ℕ) :
    del_F g (j + 1) = del_F g j ⊓ LinearMap.ker (g j) := by
  ext x
  simp only [Submodule.mem_inf, mem_vanishingFiltration_iff, LinearMap.mem_ker]
  constructor
  · intro h; exact ⟨fun k hk => h k (by omega), h j (by omega)⟩
  · rintro ⟨h1, h2⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact h1 k hk
    · exact h2

theorem del_F_anti (g : ℕ → M →ₗ[K] V) {n m : ℕ} (h : n ≤ m) : del_F g m ≤ del_F g n := by
  intro x hx
  rw [mem_vanishingFiltration_iff] at hx ⊢
  exact fun k hk => hx k (by omega)

def del_im (g : ℕ → M →ₗ[K] V) (j : ℕ) : Submodule K V := (del_F g j).map (g j)

variable [FiniteDimensional K M] [FiniteDimensional K V]

theorem del_step (g : ℕ → M →ₗ[K] V) (j : ℕ) :
    finrank K (del_F g j) ≤ finrank K (del_im g j) + finrank K (del_F g (j + 1)) := by
  have h := LinearMap.finrank_range_add_finrank_ker ((g j).domRestrict (del_F g j))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h2 : finrank K (del_F g (j + 1)) =
      finrank K ((LinearMap.ker (g j)).comap (del_F g j).subtype) := by
    rw [del_F_succ, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  rw [h2, del_im]
  omega

theorem del_sup_step (g : ℕ → M →ₗ[K] V) (hind : iSupIndep (del_im g)) (j : ℕ) :
    finrank K ↥(⨆ k ∈ Finset.range (j + 1), del_im g k) =
      finrank K ↥(⨆ k ∈ Finset.range j, del_im g k) + finrank K (del_im g j) := by
  have hdis : Disjoint (del_im g j) (⨆ k ∈ Finset.range j, del_im g k) := by
    refine (iSupIndep_def.1 hind j).mono_right ?_
    exact iSup₂_le fun k hk => le_iSup₂_of_le k (Finset.mem_range.1 hk).ne le_rfl
  have h := Submodule.finrank_sup_add_finrank_inf_eq (del_im g j) (⨆ k ∈ Finset.range j, del_im g k)
  rw [disjoint_iff.1 hdis, finrank_bot, add_zero] at h
  rw [Finset.range_add_one, Finset.iSup_insert, h, add_comm]

theorem del_chain (g : ℕ → M →ₗ[K] V) (hind : iSupIndep (del_im g)) (j : ℕ) :
    finrank K M ≤ finrank K (del_F g j) + finrank K ↥(⨆ k ∈ Finset.range j, del_im g k) := by
  induction j with
  | zero => rw [del_F_zero, finrank_top]; exact Nat.le_add_right _ _
  | succ j ih =>
    have h1 := del_step g j
    have h2 := del_sup_step g hind j
    omega

theorem del_ends (g : ℕ → M →ₗ[K] V) (hsep : ∀ x, (∀ k, g k x = 0) → x = 0) :
    ∃ J, del_F g J = ⊥ := by
  suffices H : ∀ d n, finrank K (del_F g n) ≤ d → ∃ J, del_F g J = ⊥ from H _ 0 le_rfl
  intro d
  induction d with
  | zero => intro n hn; exact ⟨n, Submodule.finrank_eq_zero.1 (by omega)⟩
  | succ d ih =>
    intro n hn
    by_cases hb : del_F g n = ⊥
    · exact ⟨n, hb⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hb
    have hex : ∃ k, g k x ≠ 0 := by
      by_contra hc; push Not at hc; exact hx0 (hsep x hc)
    obtain ⟨k, hk⟩ := hex
    have hnk : n ≤ k := by
      by_contra hlt; exact hk ((mem_vanishingFiltration_iff g n x).1 hx k (by omega))
    have hlt : del_F g (k + 1) < del_F g n := by
      refine lt_of_le_of_ne (del_F_anti g (by omega)) ?_
      intro heq
      rw [← heq, mem_vanishingFiltration_iff] at hx
      exact hk (hx k (by omega))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    exact ih (k + 1) (by omega)

theorem del_fil (g : ℕ → M →ₗ[K] V) (hsep : ∀ x, (∀ k, g k x = 0) → x = 0)
    (hind : iSupIndep (del_im g)) :
    ∃ J, finrank K M ≤ finrank K ↥(⨆ k ∈ Finset.range J, del_im g k) := by
  obtain ⟨J, hJ⟩ := del_ends g hsep
  refine ⟨J, ?_⟩
  have := del_chain g hind J
  rw [hJ, finrank_bot, zero_add] at this
  exact this

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.RegularSingularSolutions
