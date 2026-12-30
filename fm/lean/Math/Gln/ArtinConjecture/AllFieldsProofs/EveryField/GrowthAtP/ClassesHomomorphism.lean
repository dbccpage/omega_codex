import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.InitialPoints
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP.ClsHom
open ArtinSoluble

variable {p : ℕ} [Fact p.Prime] {T : Subgroup (𝔾 p)} {γ : 𝔾 p → ℤ_[p]}

theorem map_one_eq (add : ∀ g ∈ T, ∀ h ∈ T, γ (g * h) = γ g + γ h) : γ 1 = 0 := by
  have e := add 1 T.one_mem 1 T.one_mem
  rw [mul_one] at e
  have e' : γ 1 + γ 1 = γ 1 + 0 := by rw [add_zero]; exact e.symm
  exact add_left_cancel e'

theorem map_pow_eq (add : ∀ g ∈ T, ∀ h ∈ T, γ (g * h) = γ g + γ h) {g : 𝔾 p} (hg : g ∈ T) :
    ∀ n : ℕ, γ (g ^ n) = n * γ g
  | 0 => by rw [pow_zero, map_one_eq add, Nat.cast_zero, zero_mul]
  | n + 1 => by
    rw [pow_succ, add _ (pow_mem hg n) _ hg, map_pow_eq add hg n, Nat.cast_succ]; ring

theorem eq_zero_of_open (add : ∀ g ∈ T, ∀ h ∈ T, γ (g * h) = γ g + γ h) (U : LimitField p)
    (h : ∀ x ∈ T, x ∈ U → γ x = 0) : ∀ x ∈ T, γ x = 0 := by
  intro x hx
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := U.toSubgroup)
    Subgroup.index_ne_zero_of_finite x
  have e := h _ (pow_mem hx n) hn
  rw [map_pow_eq add hx] at e
  exact (mul_eq_zero.1 e).resolve_left (by exact_mod_cast n0.ne')

theorem bad_subsingleton (add : ∀ g ∈ T, ∀ h ∈ T, γ (g * h) = γ g + γ h) {x y : 𝔾 p} (hx : x ∈ T)
    (hy : y ∈ T) (h : γ x ≠ 0 ∨ γ y ≠ 0) : {n : ℕ | γ (x * y ^ n) = 0}.Subsingleton := by
  intro a ha b hb
  simp only [Set.mem_ofPred_eq, add _ hx _ (pow_mem hy _), map_pow_eq add hy] at ha hb
  by_cases hy0 : γ y = 0
  · rw [hy0, mul_zero, add_zero] at ha
    exact absurd ha (h.resolve_right (not_not.2 hy0))
  · have e : (a : ℤ_[p]) * γ y = b * γ y := by linear_combination ha - hb
    exact_mod_cast mul_right_cancel₀ hy0 e

theorem exists_small (add : ∀ g ∈ T, ∀ h ∈ T, γ (g * h) = γ g + γ h) (cont : ContinuousOn γ T)
    {g₀ : 𝔾 p} (hg : g₀ ∈ T) (h0 : γ g₀ ≠ 0) : ∃ U : LimitField p, ∀ x ∈ T, x ∈ U → γ (g₀ * x) ≠ 0 := by
  have c1 : ContinuousWithinAt γ T 1 := cont 1 T.one_mem
  have hb : Metric.ball (0 : ℤ_[p]) ‖γ g₀‖ ∈ nhds (γ 1) := by
    rw [map_one_eq add]; exact Metric.ball_mem_nhds _ (norm_pos_iff.2 h0)
  obtain ⟨O, hO, h1, hsub⟩ := mem_nhdsWithin.1 (c1 hb)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  refine ⟨N.toOpenSubgroup, fun x hx hxN => ?_⟩
  have hxb : γ x ∈ Metric.ball (0 : ℤ_[p]) ‖γ g₀‖ := hsub ⟨hN hxN, hx⟩
  rw [add _ hg _ hx]
  intro e
  have e' : γ x = -γ g₀ := by linear_combination e
  rw [Metric.mem_ball, dist_zero_right, e', norm_neg] at hxb
  exact lt_irrefl _ hxb

end ArtinAllFieldsProofs.GrowthAtP.ClsHom
