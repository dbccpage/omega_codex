import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open HE

variable {K : Type} [Field K]

theorem frobenius_pow_apply_mem_iff {p : ℕ} {g : GK K} {u : ValuationSubring (Cl K)} {n : ℕ} (h : Fr p g u n) (k : ℕ) :
    ∀ a : Cl K, (g ^ k) a ∈ u ↔ a ∈ u := by
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [pow_succ', AlgEquiv.mul_apply, h.2.1, ih]

theorem isFrobenius_pow {p : ℕ} {g : GK K} {u : ValuationSubring (Cl K)} {n : ℕ} (h : Fr p g u n) (k : ℕ) (hk : 1 ≤ k) :
    Fr p (g ^ k) u (n * k) := by
  refine ⟨Nat.mul_pos h.1 hk, frobenius_pow_apply_mem_iff h k, ?_⟩
  have hsub : ∀ x y : Cl K, x ∈ u → y ∈ u → u.valuation (x - y) < 1 → u.valuation (g x - g y) < 1 := by
    intro x y hx hy hxy
    rw [← map_sub]
    have hm : x - y ∈ u := u.sub_mem hx hy
    have hg : g (x - y) ∈ u := (h.2.1 _).2 hm
    by_contra hc
    push_neg at hc
    have hunit : u.valuation (g (x - y)) = 1 := le_antisymm ((u.valuation_le_one_iff _).2 hg) hc
    have hne : g (x - y) ≠ 0 := by intro h0; rw [h0, map_zero] at hunit; exact zero_ne_one hunit
    have hinv : (g (x - y))⁻¹ ∈ u := (u.valuation_le_one_iff _).1 (by rw [map_inv₀, hunit, inv_one])
    have hinv' : g⁻¹ ((g (x - y))⁻¹) ∈ u := by
      have := (h.2.1 (g⁻¹ ((g (x - y))⁻¹))).1
      apply this
      simpa [AlgEquiv.aut_inv] using hinv
    have e : g⁻¹ ((g (x - y))⁻¹) = (x - y)⁻¹ := by
      rw [map_inv₀]; simp [AlgEquiv.aut_inv]
    rw [e] at hinv'
    have : u.valuation (x - y) = 1 := by
      have h1 := (u.valuation_le_one_iff _).2 hinv'
      rw [map_inv₀] at h1
      have hne' : x - y ≠ 0 := by intro h0; rw [h0, map_zero] at hne; exact hne rfl
      have hpos : 0 < u.valuation (x - y) := by
        rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hne'
      exact le_antisymm ((u.valuation_le_one_iff _).2 hm) (by
        by_contra hlt; push_neg at hlt
        exact absurd h1 (not_le.2 (one_lt_inv₀ hpos |>.2 hlt)))
    exact absurd hxy (by rw [this]; exact lt_irrefl 1)
  induction k with
  | zero => omega
  | succ k ih =>
    intro a ha
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using h.2.2 a ha
    have ih' := ih hk0 a ha
    have hga : (g ^ k) a ∈ u := (frobenius_pow_apply_mem_iff h k a).2 ha
    have hpa : a ^ p ^ (n * k) ∈ u := u.pow_mem ha _
    have s1 := hsub _ _ hga hpa ih'
    have s2 := h.2.2 (a ^ p ^ (n * k)) hpa
    rw [pow_succ', AlgEquiv.mul_apply]
    have e : (a ^ p ^ (n * k)) ^ p ^ n = a ^ p ^ (n * (k + 1)) := by
      rw [← pow_mul, ← pow_add, Nat.mul_succ]
    rw [e] at s2
    have : g ((g ^ k) a) - a ^ p ^ (n * (k + 1)) =
        (g ((g ^ k) a) - g (a ^ p ^ (n * k))) + (g (a ^ p ^ (n * k)) - a ^ p ^ (n * (k + 1))) := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt s1 s2)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
