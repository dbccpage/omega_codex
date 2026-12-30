import Mathlib

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem finrank_range_comp_add_le (T S : V →ₗ[K] V) (D : Submodule K V) (h1 : D ≤ range S)
    (h2 : D ≤ ker T) :
    finrank K (range (T ∘ₗ S)) + finrank K D ≤ finrank K (range S) := by
  have hr : range (T ∘ₗ (range S).subtype) = range (T ∘ₗ S) := by
    rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  have hk : Submodule.comap (range S).subtype D ≤ ker (T ∘ₗ (range S).subtype) := by
    intro v hv
    rw [Submodule.mem_comap] at hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    exact h2 hv
  have h3 := LinearMap.finrank_range_add_finrank_ker (T ∘ₗ (range S).subtype)
  rw [hr] at h3
  have h4 := Submodule.finrank_mono hk
  rw [LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe h1)] at h4
  omega

theorem nilp_rank (T : V →ₗ[K] V) (m : ℕ) (hm : 0 < m) (hT : T ^ m = 0) :
    m * finrank K (range (T ^ (m - 1))) ≤ finrank K V := by
  have key : ∀ j, j < m → (j + 1) * finrank K (range (T ^ (m - 1))) ≤
      finrank K (range (T ^ (m - 1 - j))) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have e1 : m - 1 - j = (m - 1 - (j + 1)) + 1 := by omega
      rw [e1] at ih'
      have hD1 : range (T ^ (m - 1)) ≤ range (T ^ (m - 1 - (j + 1))) := by
        have e2 : T ^ (m - 1) = T ^ (m - 1 - (j + 1)) * T ^ (j + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [e2, Module.End.mul_eq_comp]
        exact LinearMap.range_comp_le_range (T ^ (j + 1)) (T ^ (m - 1 - (j + 1)))
      have hD2 : range (T ^ (m - 1)) ≤ ker T := by
        rintro v ⟨w, rfl⟩
        rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hm, hT,
          LinearMap.zero_apply]
      have h := finrank_range_comp_add_le T (T ^ (m - 1 - (j + 1))) _ hD1 hD2
      rw [← Module.End.mul_eq_comp, ← pow_succ'] at h
      nlinarith
  have h := key (m - 1) (by omega)
  rw [Nat.sub_add_cancel hm, Nat.sub_self, pow_zero] at h
  exact h.trans (Submodule.finrank_le _)

end AbsoluteGrothendieck.DualityKoszulLatticeNorm
