import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.TorsionPointZeros.DividedDifference

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
open Finset

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [DecidableEq K]

def dividedDifferencePowValue (ρ : ℝ) (c j : ℕ) (v : K) : Prop :=
  (j + 1 < c → v = 0) ∧ (j + 1 = c → v = 1) ∧ (c < j + 1 → ‖v‖ ≤ ρ)

theorem svP_le {ρ : ℝ} (hρ : ρ ≤ 1) {c j : ℕ} {v : K} (h : dividedDifferencePowValue ρ c j v) : ‖v‖ ≤ 1 := by
  rcases lt_trichotomy (j + 1) c with h1 | h1 | h1
  · rw [h.1 h1, norm_zero]; exact zero_le_one
  · rw [h.2.1 h1, norm_one]
  · exact (h.2.2 h1).trans hρ

theorem dividedDifference_pow_zero_one_or_small (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (s : Finset K) (hs : s.Nonempty)
    (hn : ∀ x ∈ s, ‖x‖ ≤ ρ) (j : ℕ) : dividedDifferencePowValue ρ s.card j (dividedDifference₂ s (fun x : K => x ^ j)) := by
  induction s using Finset.induction_on generalizing j with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    have hna : ‖a‖ ≤ ρ := hn a (mem_insert_self _ _)
    rcases s.eq_empty_or_nonempty with h0 | hne
    · subst h0
      rw [insert_empty, dividedDifference_singleton, card_singleton]
      refine ⟨fun h => by omega, fun h => by rw [(by omega : j = 0), pow_zero], fun h => ?_⟩
      rw [norm_pow]
      calc ‖a‖ ^ j ≤ ρ ^ j := pow_le_pow_left₀ (norm_nonneg _) hna j
        _ ≤ ρ := pow_le_of_le_one hρ0 hρ (by omega)
    · have ih' := fun j : ℕ => ih hne (fun x hx => hn x (mem_insert_of_mem hx)) j
      rw [card_insert_of_notMem ha]
      have hc : 1 ≤ s.card := hne.card_pos
      induction j with
      | zero =>
        obtain ⟨b, hb⟩ := hne
        have h0 : dividedDifference₂ (insert a s) (fun x : K => x ^ 0) = 0 := by
          simp only [pow_zero]
          have hs' : s = insert b (s.erase b) := (insert_erase hb).symm
          rw [hs']
          exact lam_one_aux _ a b (fun h => ha (h ▸ hb)) (fun h => ha (mem_of_mem_erase h))
            (notMem_erase b s)
        rw [h0]; exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega⟩
      | succ j ihj =>
        rw [lam_pow_succ s a ha j]
        have A := ih' j
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · rw [A.1 (by omega), ihj.1 (by omega), mul_zero, add_zero]
        · rw [A.2.1 (by omega), ihj.1 (by omega), mul_zero, add_zero]
        · have hB := svP_le hρ ihj
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (A.2.2 (by omega)) ?_)
          rw [norm_mul]
          calc ‖a‖ * ‖dividedDifference₂ (insert a s) (fun x : K => x ^ j)‖ ≤ ρ * 1 :=
                mul_le_mul hna hB (norm_nonneg _) hρ0
            _ = ρ := mul_one ρ

end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
